import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s38942 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 8560090981101837107236) (lf 57349)) (node (lf 88255274414894044227608610) (lf 6715371526736136437776) (lf 8117504250012521594950) (lf 88255274414894044227608610)) (node (lf 614467) (lf 1080977167783559246) (lf 614467) (lf 614467)) (node (lf 132506789388457) (lf 801730896981164040) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5033271307) (lf 3342697) (lf 1044926379994873894) (lf 5033271307)) (node (lf 102815948431499) (lf 94566053412888) (lf 102815948431499) (lf 102815948431499)) (node (lf 7315431437) (lf 1004392886789505044) (lf 7315431437) (lf 7315431437)) (node (lf 7986896979) (lf 990902974870536200) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 107212852920344) (lf 945853783786094642) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 9297996768450533867548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2007189) (lf 1099000916034355242) (lf 2007189) (lf 2007189)) (node (lf 2072701) (lf 909804095509331980) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069845) (lf 107214464008244) (lf 990893080339775544) (lf 51129237069845)) (node (lf 3825655849) (lf 819749696624312364) (lf 3825655849) (lf 3825655849)) (node (lf 106994141370981130044981282) (lf 1004417079669555274) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 8560090972305744085012) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204359) (lf 3342663) (lf 1044925280483246116) (lf 1204359)) (node (lf 8412526040113556504708) (lf 774698308798349328) (lf 1098989367538319434) (lf 8412526040113556504708)) (node (lf 12027736546106338197510) (lf 1135039055815180400) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389501035) (lf 936839987327189000) (lf 8389501035) (lf 8389501035))) (node (node (lf 3020038157) (lf 3252619) (lf 8117504232420335550502) (lf 3020038157)) (node (lf 3020201997) (lf 102262634922008) (lf 3020201997) (lf 3020201997)) (node (lf 114912858300559) (lf 1004423673115541524) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 134148204101640) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83417800140907063963435012) (lf 138551552344088) (lf 891810590002561074) (lf 83417800140907063963435012)) (node (lf 64325524332597) (lf 7600833269868454576168) (lf 64325524332597) (lf 64325524332597)) (node (lf 104575551798932480008470554) (lf 1004411580903374904) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245789) (lf 891789699281633292) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572181645) (lf 981891933633462330) (lf 1098987168514752572) (lf 121506572181645)) (node (lf 101717040857256) (lf 1135001672419557420) (lf 101717040857256) (lf 101717040857256)) (node (lf 1876069) (lf 114356457824336) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 945837291111677972) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3293523) (lf 8560199067492894195748) (lf 4630814725)) (node (lf 22542605918217) (lf 1134986279256768528) (lf 1099005860212736104) (lf 22542605918217)) (node (lf 6107553867) (lf 122608834625544) (lf 6107553867) (lf 6107553867)) (node (lf 16175194319) (lf 909824986230177800) (lf 16175194319) (lf 16175194319))) (node (node (lf 774704907479523460) (lf 3383707) (lf 909820588183748650) (lf 774704907479523460)) (node (lf 16040419471) (lf 1135039055815114776) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192721) (lf 936838888822538276) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147507) (lf 7231862344203410636812) (lf 8121147507) (lf 8121147507))) (node (node (lf 3691192343) (lf 774711499381112872) (lf 1098976173398786098) (lf 3691192343)) (node (lf 134702591025301) (lf 9297978760649094119464) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389369947) (lf 127550328922172) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 9003056020057410568204) (lf 2105595) (lf 2105595))) (node (node (lf 1319055) (lf 13087014998) (lf 127550597431356) (lf 1319055)) (node (lf 102816351084699) (lf 8855274923874838855732) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369543845) (lf 127550597431391) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 8117477200926966628372) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 8560054953404329705510) (lf 11208351879)) (node (lf 101716168335525) (lf 1134992876326060056) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315529803) (lf 1004403881369075724) (lf 7315529803) (lf 7315529803)) (node (lf 8657969261) (lf 108856349261832) (lf 8657969261) (lf 8657969261))) (node (node (lf 1140957193) (lf 774708755769425936) (lf 936842188229836842) (lf 1140957193)) (node (lf 1466419) (lf 774704904257503260) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 891803992060379174) (lf 16309182611) (lf 16309182611)) (node (lf 2056315) (lf 9002776796880513089548) (lf 2056315) (lf 2056315))) (node (node (lf 6107127827) (lf 878304193461829676) (lf 7453376419664914595896) (lf 6107127827)) (node (lf 101717107957911) (lf 1134999473396383784) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 107759388057668) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 7231889370199221420052) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830169) (lf 774698303697911824) (lf 7748569367438147846212) (lf 6509830169)) (node (lf 68723570860061) (lf 837769592020877366) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 945832893064773640) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 7231871364596804927524) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548869) (lf 3522881) (lf 7231952429390097743908) (lf 548869)) (node (lf 99517413531813) (lf 756683908678221840) (lf 990900776921169990) (lf 99517413531813)) (node (lf 1663171) (lf 119853210615894) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 909817289648668680) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3260781) (lf 7453367402570055188518) (lf 9597722763)) (node (lf 15772115115) (lf 98962489376792) (lf 15772115115) (lf 15772115115)) (node (lf 12249124504285802479628) (lf 1004403881905946644) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16577896691) (lf 945870276460675080) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 107214463729688) (lf 1098976173398392882) (lf 12013723795)) (node (lf 33538930286643) (lf 1080949679992782876) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269451923604) (lf 1004410480989077554) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 68727731888189) (lf 76973062193164) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 51129237020685) (lf 98966986227764) (lf 1098979471933669432) (lf 51129237020685)) (node (lf 66524279136281) (lf 7600896322462261133356) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 1044946171204460618) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 7231952420594004721684) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3359055) (lf 7453367401470543560740) (lf 1597587)) (node (lf 12282306727) (lf 810727104206766096) (lf 8560280156475442823248) (lf 12282306727)) (node (lf 1035941177349128326) (lf 90166329114632) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8389501029) (lf 91266713174024) (lf 8389501029) (lf 8389501029))) (node (node (lf 86321394720907) (lf 3449251) (lf 8560280133385698639910) (lf 86321394720907)) (node (lf 7315234829) (lf 113257751363608) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092566125265038) (lf 1098959680724262932) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724918087124272316468) (lf 7231790286609372577804) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836931262867980292) (lf 878300893853155356) (lf 7748569357542543196210) (lf 10182836931262867980292)) (node (lf 33538661720085) (lf 8855211866882985787432) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139083) (lf 122607895412792) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975708) (lf 8560199054298754662412) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084556) (lf 107214866939962) (lf 111057922768956) (lf 990879889489084556)) (node (lf 12416614568) (lf 94566053838892) (lf 12416614568) (lf 12416614568)) (node (lf 7047258149) (lf 1004423677276291154) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 1098959680723976212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 8117504231320823922724) (lf 11074183301)) (node (lf 31338833174537) (lf 1080943083460100112) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979639883) (lf 122609640030216) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 1044932977064558600) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723143) (lf 3539327) (lf 93465736609834) (lf 5301723143)) (node (lf 15973269646) (lf 6715371533333206204444) (lf 15973269646) (lf 15973269646)) (node (lf 132505178595473) (lf 1004423674189283364) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986667575) (lf 8560027917512914272268) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 981891932425502760) (lf 990893079265771576) (lf 12282159239)) (node (lf 1098979476296319124) (lf 837761897721184296) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510321693) (lf 891820484734795844) (lf 6510321693) (lf 6510321693)) (node (lf 2056439) (lf 738671706776043540) (lf 2056439) (lf 2056439))) (node (node (lf 1826971) (lf 119859854442586) (lf 7674737355146901635140) (lf 1826971)) (node (lf 102816283967642) (lf 8855364995867386429492) (lf 102816283967642) (lf 102816283967642)) (node (lf 7986815079) (lf 134155384815724) (lf 7986815079) (lf 7986815079)) (node (lf 3260711) (lf 8117504222524730900500) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 801732000385220646) (lf 13356032135)) (node (lf 101166412513444) (lf 837761893560287256) (lf 101166412513444) (lf 101166412513444)) (node (lf 5033730061) (lf 1004410478438940684) (lf 5033730061) (lf 5033730061)) (node (lf 111225898279995991999184976) (lf 120952453562376) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114908697059469) (lf 878300893047848976) (lf 1044928579286925354) (lf 114908697059469)) (node (lf 102816619602099) (lf 6862999529118679597084) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007251) (lf 1004417077253636134) (lf 2007251) (lf 2007251)) (node (lf 8255266907) (lf 8560090967907697573900) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537361555) (lf 981891932693938220) (lf 7674755362948341383224) (lf 10537361555)) (node (lf 100617327796375) (lf 6715425585324827770924) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695248) (lf 1004413780866187334) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1056881) (lf 7748398204264028389396) (lf 1056881) (lf 1056881))) (node (node (lf 10805813393) (lf 79171279847440) (lf 9002947964452679057476) (lf 10805813393)) (node (lf 4094009373) (lf 1080963973643943990) (lf 4094009373) (lf 4094009373)) (node (lf 62129454243881) (lf 1098955282677071880) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359031) (lf 8560036937906308562980) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 8560118002699601379364) (lf 548875)) (node (lf 125906229469349) (lf 6641602564839673528336) (lf 8560226109981379395658) (lf 125906229469349)) (node (lf 1876165) (lf 131949449314390) (lf 1876165) (lf 1876165)) (node (lf 8255266891) (lf 90167201529864) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476787339) (lf 3457393) (lf 9002893904764476096550) (lf 11476787339)) (node (lf 3020251173) (lf 837769590141796376) (lf 3020251173) (lf 3020251173)) (node (lf 44535523106831) (lf 891794096455729172) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880243) (lf 1098992666072973320) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 10939449368) (lf 7748515314347014651954) (lf 14161436819)) (node (lf 33538661834789) (lf 85769960816668) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248573974) (lf 1004423675128807474) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366077) (lf 7674728317161321299980) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127537679366701088780) (lf 107214598225974) (lf 990899676335603772) (lf 85837127537679366701088780)) (node (lf 31339638497305) (lf 9297996777246626889772) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892547) (lf 1098989367538212938) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 8117396136133673811988) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 882795694166409252) (lf 1409359877)) (node (lf 127004935774343) (lf 8855256889685120040976) (lf 9003056057440805912656) (lf 127004935774343)) (node (lf 15638077639) (lf 93464864047112) (lf 15638077639) (lf 15638077639)) (node (lf 7584211051) (lf 882798990016725000) (lf 7584211051) (lf 7584211051))) (node (node (lf 95117487743109) (lf 3219847) (lf 1098969576329019430) (lf 95117487743109)) (node (lf 95119232770189) (lf 119853210615832) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965263) (lf 1004400584444756004) (lf 7583965263) (lf 7583965263)) (node (lf 139104664576181) (lf 7748299120674179547148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925139) (lf 107212853395484) (lf 9002947954557074407474) (lf 12147925139)) (node (lf 93091568025198314593337364) (lf 6862999535715749363752) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191345281055680184474) (lf 108858027065404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 8560226075896518934540) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 113260637192270) (lf 1044949469739221052) (lf 778273)) (node (lf 67624059232307) (lf 1135001672419835948) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564549) (lf 1098993765584724050) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 8117450179329202356244) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3440987) (lf 945846088949710884) (lf 1105927)) (node (lf 7046766629) (lf 774704900767711256) (lf 7046766629) (lf 7046766629)) (node (lf 129207314800843) (lf 7248535560) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 882806686598234120) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892722831) (lf 107214463729699) (lf 7748515309948968140842) (lf 13892722831)) (node (lf 368657) (lf 756690505747988508) (lf 368657) (lf 368657)) (node (lf 63228026216531) (lf 1098968476817285156) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440393833) (lf 7231871351402665394188) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31337759285257) (lf 92369916461096) (lf 7305793459875714990136) (lf 31337759285257)) (node (lf 1499191) (lf 92365419888680) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 936856481008582724) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 8117306064141126238228) (lf 2023647) (lf 2023647))) (node (node (lf 999887088542466190) (lf 131954482479200) (lf 891820485607211076) (lf 999887088542466190)) (node (lf 1126002723126591642) (lf 981883682867068980) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7986798663) (lf 765688905285599240) (lf 7986798663) (lf 7986798663)) (node (lf 3195179) (lf 8117513229723985657876) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271621) (lf 3260771) (lf 7674674288259443916838) (lf 13745036271621)) (node (lf 127555698237604) (lf 1134999473395925016) (lf 127555698237604) (lf 127555698237604)) (node (lf 6241787973) (lf 990868890211549196) (lf 6241787973) (lf 6241787973)) (node (lf 140753663541456) (lf 891820483057057800) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 114358941237388) (lf 927848735286345744) (lf 7453313365971596410930) (lf 114358941237388)) (node (lf 133603213615283) (lf 9297969746852769595420) (lf 133603213615283) (lf 133603213615283)) (node (lf 14832787605) (lf 1044926379995160614) (lf 14832787605) (lf 14832787605)) (node (lf 16980599003) (lf 7231952416195958210572) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 1080958479508570156) (lf 9002920936257845018680) (lf 12550627475)) (node (lf 1107986675685277862) (lf 8043591158634331406380) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12987084341976450596896) (lf 1004418178912763974) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162371) (lf 9002776801278559600660) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 6198808649475800924176) (lf 990899677409542212) (lf 352291)) (node (lf 68723570745373) (lf 1135007169977974838) (lf 68723570745373) (lf 68723570745373)) (node (lf 108807751488355205487820840) (lf 81367887151112) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359035) (lf 8560054952304818077732) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 891802890870947876) (lf 1138821)) (node (lf 6641602578041397330052) (lf 774698306516647952) (lf 8560280153176907939914) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 9298239996915272777818) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 91263491948552) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3228021) (lf 9002902911963730853926) (lf 13624500363)) (node (lf 33538124898317) (lf 927843783054671896) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 1004417076045676564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 120953527566344) (lf 2007157) (lf 2007157))) (node (node (lf 29138736029715) (lf 13087014936) (lf 9002893911361545863218) (lf 29138736029715)) (node (lf 64324987412517) (lf 1134992876326813724) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398278171) (lf 122607895019576) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419772) (lf 882782500026875916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86322065875085) (lf 107214598504502) (lf 945864778902454332) (lf 86322065875085)) (node (lf 8120639513) (lf 9298086849239174463532) (lf 8120639513) (lf 8120639513)) (node (lf 1925283) (lf 990906273606893648) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 882786895388966932) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 8117459195324550135844) (lf 2483134469)) (node (lf 127005875298439) (lf 927820694518611984) (lf 1098993765584830546) (lf 127005875298439)) (node (lf 1908933) (lf 14965768200) (lf 1908933) (lf 1908933)) (node (lf 7449927759) (lf 1098971775351734280) (lf 7449927759) (lf 7449927759))) (node (node (lf 702640716170477700) (lf 3473789) (lf 7231952432688632627242) (lf 702640716170477700)) (node (lf 11611226252) (lf 131948912312344) (lf 11611226252) (lf 11611226252)) (node (lf 62127843434513) (lf 1004410480049553444) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549813) (lf 9002677717688710758412) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925125) (lf 107212853674012) (lf 990889781804892210) (lf 12147925125)) (node (lf 99517816152213) (lf 9297969753449839362088) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 115455096930364) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 8560280119092047478796) (lf 1007727) (lf 1007727))) (node (node (lf 778263) (lf 113262784872526) (lf 115455969345596) (lf 778263)) (node (lf 11585104750433446281258) (lf 8855256909476329340980) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15638241477) (lf 120953527591004) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 7674737328758622568468) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3244381) (lf 1044925280752042020) (lf 4764803079)) (node (lf 3825541129) (lf 981870486713761816) (lf 3825541129) (lf 3825541129)) (node (lf 1053962173196812426) (lf 1004384090159480844) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211025) (lf 1044936275599491080) (lf 7584211025) (lf 7584211025))) (node (node (lf 13892706439) (lf 13087014947) (lf 9002893906963499352106) (lf 13892706439)) (node (lf 925737) (lf 6641602571436743295004) (lf 925737) (lf 925737)) (node (lf 12470512451469747699730) (lf 1004403883113906214) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872528070710259515448) (lf 6789167508031340363788) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378259) (lf 810742495423397932) (lf 8117450199120411656248) (lf 1946378259)) (node (lf 11437512781245968695318) (lf 981877085797302312) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138553297944732) (lf 990899676537126980) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067577) (lf 747678906030800916) (lf 8658067577) (lf 8658067577))) (node (node (lf 270365) (lf 1135039060579942512) (lf 8117477227315245695044) (lf 270365)) (node (lf 8389107771) (lf 1135006070466150452) (lf 8389107771) (lf 8389107771)) (node (lf 15638257863) (lf 882782497342062600) (lf 15638257863) (lf 15638257863)) (node (lf 3211569) (lf 9003056024455457079316) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061028098951421958) (lf 3211625) (lf 882796790993616934) (lf 9740061028098951421958)) (node (lf 90068884532266470469812234) (lf 927836086473162776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241787917) (lf 76973062479884) (lf 6241787917) (lf 6241787917)) (node (lf 7986913395) (lf 1044942872669356040) (lf 7986913395) (lf 7986913395))) (node (node (lf 1812111379) (lf 1080953530431176720) (lf 9002839868166017318962) (lf 1812111379)) (node (lf 133602945163411) (lf 7600896313666168111132) (lf 133602945163411) (lf 133602945163411)) (node (lf 2007261) (lf 122606955495466) (lf 2007261) (lf 2007261)) (node (lf 16846250203) (lf 8117396131735627300876) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 107213927415852) (lf 936849884811231288) (lf 14698373275)) (node (lf 1515577) (lf 9297969755648862617644) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 108858899685446) (lf 942183) (lf 942183)) (node (lf 3252619) (lf 7453286327881157722132) (lf 3252619) (lf 3252619))) (node (node (lf 1400995) (lf 8855139796094808195088) (lf 1098986069003436100) (lf 1400995)) (node (lf 1441222253529727008) (lf 9298239979323086733370) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16175145191) (lf 1044916484389896200) (lf 16175145191) (lf 16175145191)) (node (lf 3522875) (lf 7231925407792333471780) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 801730900873592868) (lf 90117)) (node (lf 88255274378863047984037892) (lf 6862945479326081286160) (lf 8560226107782356140102) (lf 88255274378863047984037892)) (node (lf 680003) (lf 113257751511118) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 828752495148040200) (lf 15638241449) (lf 15638241449))) (node (node (lf 2885804043) (lf 3178861) (lf 91266713354278) (lf 2885804043)) (node (lf 129205167038635) (lf 1135001672419213336) (lf 129205167038635) (lf 129205167038635)) (node (lf 7315628045) (lf 747678908379611156) (lf 7315628045) (lf 7315628045)) (node (lf 8255332435) (lf 1044946171204288520) (lf 8255332435) (lf 8255332435))) (node (node (lf 10403094675) (lf 107213658325016) (lf 990889780730888242) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 927827291588378652) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443482309) (lf 1004403883919212594) (lf 16443482309) (lf 16443482309)) (node (lf 68727732084845) (lf 936825693676208140) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537319477269) (lf 981891933230809140) (lf 9003002001051137835064) (lf 33537319477269)) (node (lf 3825655833) (lf 8855256905078282829868) (lf 3825655833) (lf 3825655833)) (node (lf 1892581) (lf 1004418179181199434) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 801722104780570644) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3375437) (lf 90167201726500) (lf 1335431)) (node (lf 1368103) (lf 9297933711458680799248) (lf 8117513262709334491216) (lf 1368103)) (node (lf 12027736550504384708614) (lf 122604941836296) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194661) (lf 945847186716147720) (lf 7584194661) (lf 7584194661))) (node (node (lf 1946263557) (lf 3375481) (lf 8560226090190170095654) (lf 1946263557)) (node (lf 7315234853) (lf 1135009369000722456) (lf 7315234853) (lf 7315234853)) (node (lf 8781650092566125297862) (lf 1044916484390510612) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724936103172250681444) (lf 6272559594774731063308) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182728842672787832836) (lf 756690501989851164) (lf 9002902918560800620594) (lf 10182728842672787832836)) (node (lf 31339638464533) (lf 774711500656181288) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961242) (lf 936849883938816056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 9002902897670079692812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 720662262378037388) (lf 107214866743354) (lf 936859778536783932) (lf 720662262378037388)) (node (lf 12416630964) (lf 981879283209945132) (lf 12416630964) (lf 12416630964)) (node (lf 7315726437) (lf 122609506025552) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 990873288056471572) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 909817291930681380) (lf 10000375941)) (node (lf 3825541159) (lf 1080943082923098128) (lf 3825541159) (lf 3825541159)) (node (lf 7181295691) (lf 122609103093768) (lf 7181295691) (lf 7181295691)) (node (lf 1974511) (lf 936846584397053960) (lf 1974511) (lf 1974511))) (node (node (lf 1171471) (lf 3408255) (lf 936842186350624810) (lf 1171471)) (node (lf 11409866894) (lf 138546787581976) (lf 11409866894) (lf 11409866894)) (node (lf 12396716473473078771728) (lf 1004417077119418404) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147495) (lf 7453223273088327909388) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838675991) (lf 878296496611885096) (lf 882806686598266936) (lf 5838675991)) (node (lf 134702322458773) (lf 837761895439482920) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241869853) (lf 7248535612) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 1098955282677858316) (lf 2105591) (lf 2105591))) (node (node (lf 1826977) (lf 131954482479190) (lf 1099005860212703292) (lf 1826977)) (node (lf 138001260109995) (lf 837768494790950964) (lf 138001260109995) (lf 138001260109995)) (node (lf 1099005867796758692) (lf 127558314983528) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162407) (lf 8560199058696801173524) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 765703203366191142) (lf 13355835527)) (node (lf 128104447402149) (lf 774711497837576216) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436432397) (lf 76972189777932) (lf 5436432397) (lf 5436432397)) (node (lf 7584194641) (lf 111055640952840) (lf 7584194641) (lf 7584194641))) (node (node (lf 44531361882121) (lf 774698305241579536) (lf 9002947950159027896362) (lf 44531361882121)) (node (lf 32439284441139) (lf 8855211860285916020764) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970752647314) (lf 1004411579695415334) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615707) (lf 801717703512834060) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959644171) (lf 927836092177694764) (lf 7674737348549831868472) (lf 3959644171)) (node (lf 135802102669491) (lf 1080956277599633448) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 122608700719172) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 7305676346494193844244) (lf 8658034785) (lf 8658034785))) (node (node (lf 270353) (lf 810727101253746704) (lf 8117504248913009967172) (lf 270353)) (node (lf 4094074925) (lf 8855274924974350483510) (lf 4094074925) (lf 4094074925)) (node (lf 9076870068535266164902) (lf 990868890009567240) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309875) (lf 7453232293481722200100) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 90119) (lf 3547567) (lf 7453313358275015016484) (lf 90119)) (node (lf 95119098552453) (lf 8855193839290336739344) (lf 9003002008747719229510) (lf 95119098552453)) (node (lf 1728707) (lf 131948912312406) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 936838887815544840) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 3309933) (lf 7674728331454972461094) (lf 10403029131)) (node (lf 15771984011) (lf 1080962874132037656) (lf 15771984011) (lf 15771984011)) (node (lf 12249124504285802430476) (lf 122605479100436) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16846332147) (lf 990906273405468680) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 107214597963800) (lf 7305793456577180106802) (lf 14161207443)) (node (lf 31339638579237) (lf 981870487116922908) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 1004411580500721714) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889558125) (lf 1098955282677465100) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51131384569877) (lf 107214464286772) (lf 891820483057057852) (lf 51131384569877)) (node (lf 3825639465) (lf 837764095133827116) (lf 3825639465) (lf 3825639465)) (node (lf 1876131) (lf 1044957722653294666) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 7305739396888977145876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 7674728330355460833316) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 8855247882485865283600) (lf 990906274479308880) (lf 11342766215)) (node (lf 14027382981) (lf 122606552645640) (lf 14027382981) (lf 14027382981)) (node (lf 8389500973) (lf 1098969576328445960) (lf 8389500973) (lf 8389500973))) (node (node (lf 95117487743115) (lf 3506553) (lf 990883184735125542) (lf 95117487743115)) (node (lf 59927477723173) (lf 6443155480) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 1099000914557960212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798452) (lf 7305577262904345001996) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182836931263069331460) (lf 878301993364799516) (lf 8117504239017405317170) (lf 10182836931263069331460)) (node (lf 64325524299813) (lf 774711502937882664) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733373595) (lf 1099000916973879352) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754468946140) (lf 909804097791148044) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 990878240020267148) (lf 1135014320964337722) (lf 1098989367538040892) (lf 990878240020267148)) (node (lf 1531963) (lf 1135001672419639340) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 1044950569250971730) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 7305793440084505690132) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3539287) (lf 8560226089090658467876) (lf 13221666949)) (node (lf 57727112241161) (lf 9298239956233342550032) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081278475) (lf 120952655151112) (lf 50033081278475) (lf 50033081278475)) (node (lf 1958119) (lf 97863783038984) (lf 1958119) (lf 1958119))) (node (node (lf 9731956875) (lf 107212047671312) (lf 7305793452179133595690) (lf 9731956875)) (node (lf 130853293572238) (lf 6862945485923151052828) (lf 130853293572238) (lf 130853293572238)) (node (lf 16174948497) (lf 1044925280483532836) (lf 16174948497) (lf 16174948497)) (node (lf 16577880247) (lf 738667311950757900) (lf 16577880247) (lf 16577880247))) (node (node (lf 100065692762246) (lf 92369916264488) (lf 1044936275599523896) (lf 100065692762246)) (node (lf 9002839869819446395028) (lf 9297996775047603634216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057693) (lf 1004411581708681284) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 7231862348601457147924) (lf 2056431) (lf 2056431))) (node (node (lf 1237135) (lf 119859854639194) (lf 7748524331441874059332) (lf 1237135)) (node (lf 137451504287914) (lf 927840487338524724) (lf 137451504287914) (lf 137451504287914)) (node (lf 7047274567) (lf 666609712007053320) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 8560226080294565445652) (lf 3309863) (lf 3309863)))) (node (node (node (lf 891803995751956615) (lf 3539297) (lf 9002812839971183280166) (lf 891803995751956615)) (node (lf 1044936279962468516) (lf 92365419511832) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7315628107) (lf 1004411577950584844) (lf 7315628107) (lf 7315628107)) (node (lf 141303419314385) (lf 127550328635400) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114909770817677) (lf 878304191582781456) (lf 1098971775352274986) (lf 114909770817677)) (node (lf 100617462112403) (lf 810733701276532764) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728661) (lf 945847187588923430) (lf 1728661) (lf 1728661)) (node (lf 8255135803) (lf 801717706734059532) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 94568939520044) (lf 8117477220718175928376) (lf 10537361547)) (node (lf 135801968418983) (lf 6862999537914772619308) (lf 135801968418983) (lf 135801968418983)) (node (lf 12986944728738600452128) (lf 936857580520210502) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1056865) (lf 8117333085738890510356) (lf 1056865) (lf 1056865))) (node (node (lf 10805805200) (lf 1080943082922508304) (lf 8560235113882099269700) (lf 10805805200)) (node (lf 8389107757) (lf 1080963973644025910) (lf 8389107757) (lf 8389107757)) (node (lf 66527500754985) (lf 738671705165299720) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424567) (lf 747687705345048612) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 828752498637864996) (lf 286739)) (node (lf 125905424130181) (lf 6715389541134645952528) (lf 936859780415881290) (lf 125905424130181)) (node (lf 1613957) (lf 1080983764853325914) (lf 1613957) (lf 1613957)) (node (lf 7181262891) (lf 1098968476816801800) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3482023) (lf 7453376409769309945894) (lf 13624270987)) (node (lf 4094009387) (lf 100062001020952) (lf 4094009387) (lf 4094009387)) (node (lf 61028197556295) (lf 1004411578487455764) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 1044950569250865160) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 13086933016) (lf 8117450195821876772914) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 1134992876326617116) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 122607492759602) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 7748515293456293724172) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 107214598307894) (lf 1044942872669356092) (lf 85837127663781805736280084)) (node (lf 66524279119897) (lf 927836087681400876) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892515) (lf 1099000918181838922) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 8560117993903508357140) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 9002893903664964468772) (lf 2483101701)) (node (lf 12282290311) (lf 819734305072136208) (lf 1098992666073202768) (lf 12282290311)) (node (lf 1908935) (lf 122607492284424) (lf 1908935) (lf 1908935)) (node (lf 7584211047) (lf 936842186350477320) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293082253) (lf 3375485) (lf 7231925411090868355114) (lf 95118293082253)) (node (lf 95119165653132) (lf 1080983764853276696) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436465169) (lf 1004403882979688484) (lf 5436465169) (lf 5436465169)) (node (lf 16443662517) (lf 8117234002149041668108) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626117) (lf 981891931620196380) (lf 8560235103986494619698) (lf 99516339626117)) (node (lf 101716973740197) (lf 810740298346299432) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675162) (lf 122608834625596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 936825695555420172) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 113262784675918) (lf 114356457701436) (lf 221207)) (node (lf 67624059232299) (lf 6863008549512073887796) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852564517) (lf 1099000918718709842) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 8560172037099036901396) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 8560280132286187012132) (lf 1006706695)) (node (lf 31338833158153) (lf 810733698323546136) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173398212802) (lf 14966161416) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211053) (lf 909828284765110280) (lf 7584211053) (lf 7584211053))) (node (node (lf 1171595) (lf 107214597963811) (lf 8117450191423830261802) (lf 1171595)) (node (lf 925741) (lf 8855193845887406506012) (lf 925741) (lf 925741)) (node (lf 50033618214931) (lf 1099000915631702052) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926621122665) (lf 8560036924712169029644) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428900450345598996) (lf 107213658980392) (lf 7453367412465659838520) (lf 10330428900450345598996)) (node (lf 30239992635415) (lf 1080956277062549544) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 1004417079266902084) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 8560027921910960783380) (lf 1958111) (lf 1958111))) (node (node (lf 1318945) (lf 13087211616) (lf 9002902928456405270596) (lf 1318945)) (node (lf 4094124085) (lf 9298140896832749518900) (lf 4094124085) (lf 4094124085)) (node (lf 6912794663) (lf 801717702841434120) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 990873289130475540) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 8560118003799113007142) (lf 22541666230281)) (node (lf 1400875) (lf 810742494416699416) (lf 1400875) (lf 1400875)) (node (lf 7315529797) (lf 1004423672578670604) (lf 7315529797) (lf 7315529797)) (node (lf 1153054011731804368) (lf 909834881834975240) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155233932) (lf 107212048089104) (lf 7674674294856513683506) (lf 936836693155233932)) (node (lf 133602810945683) (lf 8855256896282189807644) (lf 133602810945683) (lf 133602810945683)) (node (lf 16443400389) (lf 1044957720237375526) (lf 16443400389) (lf 16443400389)) (node (lf 16980598971) (lf 7305739392490930634764) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 1080958476085649452) (lf 7748569360841078079544) (lf 14698111123)) (node (lf 1107986675685277846) (lf 810742497369554988) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 843877) (lf 990900776048754758) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 6789203541226405904404) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 6346382602065745772560) (lf 9003002007648207601732) (lf 417827)) (node (lf 95509714816837451367415836) (lf 9298140900131284402234) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13282160193960349040680) (lf 882786895388639240) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391803) (lf 765702103854563364) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 909817289648865316) (lf 1204357)) (node (lf 8412526040113757855906) (lf 8043555114444149587984) (lf 990902975944425546) (lf 8412526040113757855906)) (node (lf 47834057990151) (lf 131949449314400) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 882796790993436680) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3277173) (lf 7674755353052736733222) (lf 1155085)) (node (lf 59927477723179) (lf 981886979388424216) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929432590) (lf 945837291984273428) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867123) (lf 1098999263142838280) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944596496389) (lf 131952334995480) (lf 7453376416366379712562) (lf 15944596496389)) (node (lf 64324987412501) (lf 6641602578033813061672) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694859) (lf 882806688410271800) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 9002893890470824935436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230797) (lf 1135014320695902262) (lf 990900775847247932) (lf 121506572230797)) (node (lf 66524279021593) (lf 94564443144236) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990851) (lf 1004423677142073424) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 891794094777925652) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3195219) (lf 891802893421166628) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 8855364976076177129488) (lf 1044956067077619804) (lf 8486322021408760414342)) (node (lf 1908945) (lf 107758515421192) (lf 1908945) (lf 1908945)) (node (lf 13503521126143666995278) (lf 828760191729549320) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 774698310208405636) (lf 3506557) (lf 8560118005998136262698) (lf 774698310208405636)) (node (lf 11611177100) (lf 8053850136) (lf 11611177100) (lf 11611177100)) (node (lf 7584096337) (lf 891802892548751396) (lf 7584096337) (lf 7584096337)) (node (lf 16443547829) (lf 6272631652368769122316) (lf 16443547829) (lf 16443547829))) (node (node (lf 810733704834072708) (lf 1135014318951071772) (lf 9003001997752602951730) (lf 810733704834072708)) (node (lf 134702322573477) (lf 6863008542915004121128) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321755) (lf 122609640030268) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 990868891083964428) (lf 974959) (lf 974959))) (node (node (lf 10551960966120767406094) (lf 1135020368882270286) (lf 1044956066809086012) (lf 10551960966120767406094)) (node (lf 11585104750433446281242) (lf 819754096281436212) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15638241445) (lf 122610311331932) (lf 15638241445) (lf 15638241445)) (node (lf 3227941) (lf 891794097328144404) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3342685) (lf 9003056033251550101540) (lf 2617368583)) (node (lf 7046897705) (lf 85768349646872) (lf 7046897705) (lf 7046897705)) (node (lf 8634058124478159274122) (lf 1004392886252634124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 101162317971464) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1695887) (lf 138551552344099) (lf 8117459198623085019178) (lf 1695887)) (node (lf 7583637521) (lf 6715389547731715719196) (lf 7583637521) (lf 7583637521)) (node (lf 12470512453668770955282) (lf 122606687060006) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872496543863466164280) (lf 765688906493804556) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1946378251) (lf 819749693805658147) (lf 8560172056890246201400) (lf 1946378251)) (node (lf 11437512781245968597014) (lf 9298140890235679752232) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1826911) (lf 1004423676336767044) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 747678909252026388) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830173) (lf 138551552344184) (lf 8560199085085080240196) (lf 6509830173)) (node (lf 33539064504349) (lf 1080962874669400116) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257831) (lf 891789696731021320) (lf 15638257831) (lf 15638257831)) (node (lf 3244337) (lf 1098959680724369428) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061028098951421956) (lf 3228009) (lf 909818389160493094) (lf 9740061028098951421956)) (node (lf 12550774955) (lf 94563771711512) (lf 12550774955) (lf 12550774955)) (node (lf 7315529741) (lf 122604942622732) (lf 7315529741) (lf 7315529741)) (node (lf 8255348851) (lf 107759387836424) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422724115) (lf 1080971122617221136) (lf 882803388063383602) (lf 3422724115)) (node (lf 133603213598867) (lf 837755299040804892) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810581) (lf 1004411579963850794) (lf 1810581) (lf 1810581)) (node (lf 16846250171) (lf 8560117989505461846028) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 1135001672419401772) (lf 9002947957855609290808) (lf 8043618171440365453450)) (node (lf 3825655861) (lf 6863008545114027376684) (lf 3825655861) (lf 3825655861)) (node (lf 843843) (lf 122608834936902) (lf 843843) (lf 843843)) (node (lf 3260675) (lf 7674647256766074994708) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 9297861653864642740240) (lf 7674755370644922777670) (lf 1466531)) (node (lf 1597507) (lf 1135009369001230394) (lf 1597507) (lf 1597507)) (node (lf 132506789404841) (lf 81371108376584) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178813) (lf 7305712384087305895972) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 9002812838871671652388) (lf 155653)) (node (lf 88255274414891845003001860) (lf 7600815242275805528080) (lf 936857581392625734) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 1080977168320561230) (lf 1614019) (lf 1614019)) (node (lf 16175145129) (lf 90163980304392) (lf 16175145129) (lf 16175145129))) (node (node (lf 5033287691) (lf 3195245) (lf 1098969576328626214) (lf 5033287691)) (node (lf 129204227498123) (lf 819754091852234776) (lf 129204227498123) (lf 129204227498123)) (node (lf 12249124504285802479684) (lf 1004393986301149204) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8255332403) (lf 111057922768904) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013707411) (lf 94568939094040) (lf 1044932977064640562) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 8855364982673246896156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832672917) (lf 97862910705714) (lf 14832672917) (lf 14832672917)) (node (lf 68727732084797) (lf 990868890009960460) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51129505521685) (lf 107214464090164) (lf 1044936275868319800) (lf 51129505521685)) (node (lf 8120639543) (lf 819749698234925100) (lf 8120639543) (lf 8120639543)) (node (lf 1925349) (lf 990902975072010314) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 9002812830075578630164) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3391821) (lf 1098968476816998436) (lf 1204363)) (node (lf 10847144904496058220550) (lf 6715425569931664982032) (lf 945870278205522000) (lf 10847144904496058220550)) (node (lf 15503843527) (lf 81370235961352) (lf 15503843527) (lf 15503843527)) (node (lf 8389533805) (lf 990883183660941320) (lf 8389533805) (lf 8389533805))) (node (node (lf 3020136461) (lf 3408249) (lf 936839989206581286) (lf 3020136461)) (node (lf 4094009357) (lf 113256140750872) (lf 4094009357) (lf 4094009357)) (node (lf 8191291231262545068174) (lf 81371108990996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 112434676557187077582389300) (lf 6567707499954620760076) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182836931263069331474) (lf 756690503801831452) (lf 909824988512075826) (lf 10182836931263069331474)) (node (lf 64325255864357) (lf 8043555127638289121320) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357895706) (lf 1004418177973239864) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975708) (lf 7674755338759085572108) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8117288054694580748428) (lf 1080966176089964602) (lf 990902974870536252) (lf 8117288054694580748428)) (node (lf 101717040857256) (lf 8855419034664868462636) (lf 101717040857256) (lf 101717040857256)) (node (lf 7852597349) (lf 1098992666073096272) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 1044916484390223892) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 9002920925262728740900) (lf 11074117765)) (node (lf 2751782921) (lf 79172891050000) (lf 2751782921) (lf 2751782921)) (node (lf 5302214667) (lf 114355585286152) (lf 5302214667) (lf 5302214667)) (node (lf 16040943823) (lf 945853783786012680) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3441023) (lf 990885382684377130) (lf 5301739535)) (node (lf 15973302438) (lf 6346436651858344083484) (lf 15973302438) (lf 15973302438)) (node (lf 16174948559) (lf 1004418176631062564) (lf 16174948559) (lf 16174948559)) (node (lf 8121147479) (lf 7674584201973245181964) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 878304193193394216) (lf 909828284765143096) (lf 5838921751)) (node (lf 828761849185206420) (lf 837761896110571560) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725718605853) (lf 14966161468) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 6567779561946705330196) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 13087211606) (lf 134148204101692) (lf 1269911)) (node (lf 138001260109979) (lf 9297996781644673400884) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892455) (lf 1099005860212703327) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 909808495837659156) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 7231925408891845099558) (lf 11208417415)) (node (lf 128105521160359) (lf 810740295393411096) (lf 128105521160359) (lf 128105521160359)) (node (lf 6241738821) (lf 122604942229516) (lf 6241738821) (lf 6241738821)) (node (lf 8657969257) (lf 114354578489352) (lf 8657969257) (lf 8657969257))) (node (node (lf 5435957257) (lf 878296495001272336) (lf 945849387484594218) (lf 5435957257)) (node (lf 92487031301390908245950482) (lf 774704905868115996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810643) (lf 1004413778718703654) (lf 1810643) (lf 1810643)) (node (lf 8389615675) (lf 7231925394598193938444) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107127819) (lf 927848737165393964) (lf 8117459206319666413624) (lf 6107127819)) (node (lf 101717107859607) (lf 9298239969427482083368) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827035) (lf 1098986069003329604) (lf 1827035) (lf 1827035)) (node (lf 1056889) (lf 7453250299084138692628) (lf 1056889) (lf 1056889))) (node (node (lf 6509830161) (lf 819734300642705424) (lf 8560226106682844512324) (lf 6509830161)) (node (lf 4094074909) (lf 9297996782744185028662) (lf 4094074909) (lf 4094074909)) (node (lf 1908841) (lf 1044912086343319560) (lf 1908841) (lf 1908841)) (node (lf 3326259) (lf 7674593222366639472676) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 7674674287159932289060) (lf 155655)) (node (lf 125905692598437) (lf 756683910288834576) (lf 1044943972449714246) (lf 125905692598437)) (node (lf 1613893) (lf 8053850198) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 990882084149297160) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3211631) (lf 8560172046994641551398) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 98964099989528) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 882786897200971796) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 1044949469739221000) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 107214866432024) (lf 7453367409167124955186) (lf 12013756563)) (node (lf 31339638579221) (lf 9298140883638609985564) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 1004413779524010034) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926889558077) (lf 7305793435686459179020) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51131384569869) (lf 1135014320561684532) (lf 909834881834975292) (lf 51131384569869)) (node (lf 3825639449) (lf 8855274919476792344620) (lf 3825639449) (lf 3825639449)) (node (lf 1925351) (lf 111057922941002) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 7453313349478921994260) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3490127) (lf 8117450188125295378468) (lf 1089541)) (node (lf 15503532199) (lf 810727105817378832) (lf 9003002014245277368400) (lf 15503532199)) (node (lf 1630405) (lf 91265840758792) (lf 1630405) (lf 1630405)) (node (lf 110016824881924623630630956) (lf 828755793682972680) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95118293049483) (lf 3539321) (lf 1044926380263669798) (lf 95118293049483)) (node (lf 59926403915789) (lf 131948912230424) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 1004393987374891044) (lf 1712209) (lf 1712209)) (node (lf 13724936103172250566708) (lf 7453151215494289850380) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 99516339626131) (lf 878304192388087836) (lf 8560226096787239862322) (lf 99516339626131)) (node (lf 64325524299797) (lf 9297933724652820332584) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410684874907) (lf 107758515421244) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105000128732) (lf 9002920912068589207564) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 990879889489035404) (lf 113262784593998) (lf 945870276460675132) (lf 990879889489035404)) (node (lf 33539064487979) (lf 1080958476622889004) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 115455969452114) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 7453367392674450538516) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 936838889694953508) (lf 13221798021)) (node (lf 3825541157) (lf 1134986279257047056) (lf 3825541157) (lf 3825541157)) (node (lf 58829174300683) (lf 122610311200776) (lf 58829174300683) (lf 58829174300683)) (node (lf 1958095) (lf 1098976173398310920) (lf 1958095) (lf 1958095))) (node (node (lf 9731956871) (lf 13086515224) (lf 7453367404769078444074) (lf 9731956871)) (node (lf 368681) (lf 756690505076899868) (lf 368681) (lf 368681)) (node (lf 131955422773392) (lf 90167202013220) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577781943) (lf 9002749775282748817420) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 107213658783784) (lf 101162318004280) (lf 13745439023113)) (node (lf 1098977826827436180) (lf 927833888658145320) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389369885) (lf 909834883244310596) (lf 8389369885) (lf 8389369885)) (node (lf 2056415) (lf 7453223277486374420500) (lf 2056415) (lf 2056415))) (node (node (lf 1826967) (lf 1135026965952036954) (lf 8117459212916736180292) (lf 1826967)) (node (lf 137451504287898) (lf 1080962874132316212) (lf 137451504287898) (lf 137451504287898)) (node (lf 7047274535) (lf 738667307118723080) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 936830093601931284) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 828753594928267302) (lf 13745036271623)) (node (lf 127554691580068) (lf 1080956277062172696) (lf 127554691580068) (lf 127554691580068)) (node (lf 6241738765) (lf 1004417075508805644) (lf 6241738765) (lf 6241738765)) (node (lf 140753663541480) (lf 7248248840) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970662170764) (lf 927820693310300176) (lf 828760191998033970) (lf 87970662170764)) (node (lf 133602945179827) (lf 8855247889082935050268) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832787653) (lf 1004418176765280294) (lf 14832787653) (lf 14832787653)) (node (lf 16980599027) (lf 9002812825677532119052) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 107213927219244) (lf 8560199078488010473528) (lf 12550643867)) (node (lf 135801968320663) (lf 7600869300864496861228) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 1004417079401119814) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050865) (lf 8560054943508725055508) (lf 17249050865) (lf 17249050865))) (node (node (lf 303139) (lf 79172890460176) (lf 9002956971651933814852) (lf 303139)) (node (lf 8389107741) (lf 100063611977782) (lf 8389107741) (lf 8389107741)) (node (lf 66528037642341) (lf 801722100888010760) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506487) (lf 9002758795676143108132) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 9002839860469435924516) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 6862963493724590800912) (lf 9002947967751213940810) (lf 99517413499013)) (node (lf 15369543813) (lf 1135026961187078234) (lf 15369543813) (lf 15369543813)) (node (lf 16040943819) (lf 765703198936973320) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3178869) (lf 7674737338654227218470) (lf 11476885643)) (node (lf 3020251149) (lf 1080963973643681816) (lf 3020251149) (lf 3020251149)) (node (lf 43435743043599) (lf 1004413777510744084) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 1098993765584617480) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 119859854393368) (lf 8560172053591711318066) (lf 1220629)) (node (lf 64325524299827) (lf 1080949680529866780) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 1099000916571226162) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 8117450174931155845132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 1080963977066709046) (lf 107759387836476) (lf 85837127663781805736280076)) (node (lf 3825541145) (lf 8855364991469339918380) (lf 3825541145) (lf 3825541145)) (node (lf 1990891) (lf 945870277333106768) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 828743702544842772) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 7453376408669798318116) (lf 4630585349)) (node (lf 15503646887) (lf 8855274904083629555728) (lf 8560280157574954451026) (lf 15503646887)) (node (lf 1712325) (lf 122607894986760) (lf 1712325) (lf 1712325)) (node (lf 7584211023) (lf 990885382684229640) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049477) (lf 3391869) (lf 801734199408476202) (lf 95118293049477)) (node (lf 11611226276) (lf 119854821228568) (lf 11611226276) (lf 11611226276)) (node (lf 62128917192783) (lf 122606552842276) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549861) (lf 8559955859918876213260) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312389) (lf 107212853477404) (lf 945853785531105330) (lf 10537312389)) (node (lf 101716973740181) (lf 8855247895680004816936) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029609626) (lf 122609103093820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 9002947933666353479692) (lf 1056863) (lf 1056863))) (node (node (lf 221199) (lf 1080977171206242382) (lf 1098992666072973372) (lf 221199)) (node (lf 67623924949035) (lf 819754093999734836) (lf 67623924949035) (lf 67623924949035)) (node (lf 6778560549) (lf 1044956066809110620) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 882786898073387028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 990882085223497764) (lf 1543577607)) (node (lf 57728185999397) (lf 819740897712504856) (lf 57728185999397) (lf 57728185999397)) (node (lf 981897982089117834) (lf 134148203995144) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856913489) (lf 936849882931986440) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13892706443) (lf 13086933027) (lf 8560172049193664806954) (lf 13892706443)) (node (lf 7583670289) (lf 756690507358601244) (lf 7583670289) (lf 7583670289)) (node (lf 12470512453668972421186) (lf 1004396186532397094) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077753) (lf 747674511205515276) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345598984) (lf 1135014319756378152) (lf 7674728341350577111096) (lf 10330428900450345598984)) (node (lf 11437233557518980268054) (lf 981877084186689576) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 139103053766813) (lf 945863680263340100) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058960071049438) (lf 738671709997269012) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 2214830105) (lf 138551552344160) (lf 7674755369545411149892) (lf 2214830105)) (node (lf 4094124077) (lf 1080962874132398132) (lf 4094124077) (lf 4094124077)) (node (lf 16040927463) (lf 828739301008310280) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 9003001981259928535060) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061023700435124228) (lf 3342691) (lf 828753598149492774) (lf 9740061023700435124228)) (node (lf 10994736881380184383522) (lf 819749693805658136) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5436383245) (lf 1044912086343999500) (lf 5436383245) (lf 5436383245)) (node (lf 140753663492304) (lf 936856480001851400) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 114359947894926) (lf 89619862126608) (lf 8560118010396182773810) (lf 114359947894926)) (node (lf 102816619585683) (lf 819740902141902876) (lf 102816619585683) (lf 102816619585683)) (node (lf 14161584277) (lf 122606687453222) (lf 14161584277) (lf 14161584277)) (node (lf 16846315739) (lf 7453313345080875483148) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 1080971124496269356) (lf 8117504242315940200504) (lf 12550627467)) (node (lf 1107986675685179542) (lf 8855247897879028072492) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 942181) (lf 1004423676470984774) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 801722101559345172) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 6641530507245635469328) (lf 1044942872938086468) (lf 1351843)) (node (lf 499769) (lf 1080966172667281466) (lf 499769) (lf 499769)) (node (lf 13282196222757368004648) (lf 936830091722391560) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440955) (lf 6789203550022498926628) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 936838887815741476) (lf 1597573)) (node (lf 8412490009117514285188) (lf 774698307187736592) (lf 1044946171472969802) (lf 8412490009117514285188)) (node (lf 12027736550504854511682) (lf 1135039055815114848) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1126030764498567338) (lf 891803990382395400) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1946263563) (lf 3309941) (lf 8117477210822571278374) (lf 1946263563)) (node (lf 59926403964941) (lf 102261024309272) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858300615) (lf 1004418175557320724) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329415221) (lf 127550597431304) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004497941) (lf 131954482479128) (lf 7748524321546269409330) (lf 29139004497941)) (node (lf 33538930286629) (lf 6715389554328785485864) (lf 33538930286629) (lf 33538930286629)) (node (lf 67626072694811) (lf 1004410481391730744) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672121417788) (lf 7453376395475658784780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88521223348365) (lf 927848738104918074) (lf 1044943972181000252) (lf 88521223348365)) (node (lf 101717107974313) (lf 1080958476085805100) (lf 101717107974313) (lf 101717107974313)) (node (lf 1990819) (lf 1044949469739343952) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 909808493555843092) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3227987) (lf 7674755351953225105444) (lf 2483200005)) (node (lf 1384489) (lf 927820696129224720) (lf 9003056064037875679324) (lf 1384489)) (node (lf 127557309087940) (lf 122608700391432) (lf 127557309087940) (lf 127557309087940)) (node (lf 16175194347) (lf 97860561813512) (lf 16175194347) (lf 16175194347))) (node (node (lf 774704907479523466) (lf 3539325) (lf 828755797172748330) (lf 774704907479523466)) (node (lf 11476983951) (lf 138546787385368) (lf 11476983951) (lf 11476983951)) (node (lf 6510223377) (lf 1004411579561197604) (lf 6510223377) (lf 6510223377)) (node (lf 1135041812513980596) (lf 6789140486433576091660) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 774711497837576227) (lf 1044932977333436466) (lf 1237015)) (node (lf 101716973625493) (lf 8855256902879259574312) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057755) (lf 120952655151164) (lf 68725987057755) (lf 68725987057755)) (node (lf 974943) (lf 9003001976861882023948) (lf 974943) (lf 974943))) (node (node (lf 1319067) (lf 119859854393430) (lf 120953527566396) (lf 1319067)) (node (lf 11585104750433446215706) (lf 9297978767246163886132) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16443547845) (lf 1098999263142862940) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 9002902902068126203924) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 1098968476817391652) (lf 4764852231)) (node (lf 7046766601) (lf 1080949679992307736) (lf 7046766601) (lf 7046766601)) (node (lf 5436432453) (lf 1004393985764278284) (lf 5436432453) (lf 5436432453)) (node (lf 62129722695761) (lf 1098979471933243400) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1187857) (lf 107212047581200) (lf 8117504234619358806058) (lf 1187857)) (node (lf 925713) (lf 7600833263271384809500) (lf 925713) (lf 925713)) (node (lf 16309248211) (lf 882796792805621798) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259417144) (lf 7231889365801174908940) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959660571) (lf 819749694678155308) (lf 882806689282687032) (lf 3959660571)) (node (lf 11437512780695877238806) (lf 1080956277062631464) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794719) (lf 1044942872669577284) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 6567806583544469602324) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214797329) (lf 702640708586242064) (lf 909834884116725828) (lf 2214797329)) (node (lf 68723570860085) (lf 9298239976024551850036) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911015) (lf 909804095508938760) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 6789149506826970382372) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1138699) (lf 3260777) (lf 936839987327369254) (lf 1138699)) (node (lf 11611234443) (lf 94564442800152) (lf 11611234443) (lf 11611234443)) (node (lf 7315628101) (lf 1098955282677751820) (lf 7315628101) (lf 7315628101)) (node (lf 7852679251) (lf 1098986069003108360) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 107212048367632) (lf 891810587452342322) (lf 5570207763)) (node (lf 6863008549520194945170) (lf 8855274910680699322396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2007237) (lf 1004423674591936554) (lf 2007237) (lf 2007237)) (node (lf 16846119099) (lf 828739304498331660) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 1135014320024813612) (lf 8560235107285029503032) (lf 1286173)) (node (lf 31339772813337) (lf 7600878308063751618604) (lf 31339772813337) (lf 31339772813337)) (node (lf 843811) (lf 1098987168514957382) (lf 843811) (lf 843811)) (node (lf 3285391) (lf 7748434233061047418900) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 6346436645261274316816) (lf 8117477228414757322822) (lf 1351717)) (node (lf 565315) (lf 113256140816462) (lf 565315) (lf 565315)) (node (lf 15638257833) (lf 1098959680723648520) (lf 15638257833) (lf 15638257833)) (node (lf 3309885) (lf 7674647265562168016932) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 828752495416639524) (lf 286725)) (node (lf 88255274414894044026257412) (lf 756683908007133200) (lf 9002947965552190685254) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 9298239990318203011150) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461608) (lf 882795691481792520) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033517067) (lf 3244397) (lf 7305793449980110340134) (lf 5033517067)) (node (lf 12550758539) (lf 837768490630152216) (lf 12550758539) (lf 12550758539)) (node (lf 12249052440094292082700) (lf 1004400583371014164) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7718199347) (lf 1098989367538040840) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 107213926793240) (lf 97863783120946) (lf 14161191059)) (node (lf 1482805) (lf 85768350122012) (lf 1482805) (lf 1482805)) (node (lf 16443482261) (lf 122607492366386) (lf 16443482261) (lf 16443482261)) (node (lf 68727732019261) (lf 1044912086343712780) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537050976269) (lf 1080971125033140276) (lf 9003056044246666379320) (lf 33537050976269)) (node (lf 31339772715033) (lf 9297978762848117375020) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990885) (lf 1004423676739420234) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 828743699323617300) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3457357) (lf 7305793448880598712356) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 6862999522521609830416) (lf 9002956978249003581520) (lf 88859811120682653817520134)) (node (lf 13893165191) (lf 122605478772744) (lf 13893165191) (lf 13893165191)) (node (lf 7584194605) (lf 1044926379994693640) (lf 7584194605) (lf 7584194605))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 9002947947960004640806) (lf 80999653353768227677749252)) (node (lf 7315365933) (lf 1080977167783411736) (lf 7315365933) (lf 7315365933)) (node (lf 8781650092566125297806) (lf 122605479493652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936103172250681396) (lf 666609714691473420) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10182836929063844724740) (lf 878294296783290396) (lf 9002920932959310135346) (lf 10182836929063844724740)) (node (lf 64325255864341) (lf 774711501327269928) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 1004423675531460664) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754468946164) (lf 8117477196528920117260) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 990879889489084564) (lf 1080971125435793466) (lf 1044946171204288572) (lf 990879889489084564)) (node (lf 12416630952) (lf 1080958476085887020) (lf 12416630952) (lf 12416630952)) (node (lf 7047258181) (lf 1099000918584492112) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 81371108704276) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 7748569349845961801764) (lf 13221601413)) (node (lf 7046766631) (lf 1134986279256850448) (lf 7046766631) (lf 7046766631)) (node (lf 7181393995) (lf 115455096930312) (lf 7181393995) (lf 7181393995)) (node (lf 1958123) (lf 990889780730806280) (lf 1958123) (lf 1958123))) (node (node (lf 5301723147) (lf 3506559) (lf 1044928579018129450) (lf 5301723147)) (node (lf 15973302414) (lf 6641584557038233780252) (lf 15973302414) (lf 15973302414)) (node (lf 14027448465) (lf 990882084351082532) (lf 14027448465) (lf 14027448465)) (node (lf 8121147447) (lf 8117306059743079727116) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 107213658701864) (lf 936849882932019256) (lf 12282159251)) (node (lf 1098979476296319140) (lf 8855274917277769089064) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389402717) (lf 134155384815676) (lf 8389402717) (lf 8389402717)) (node (lf 2105567) (lf 6789140490831622602772) (lf 2105567) (lf 2105567))) (node (node (lf 1269903) (lf 138551552344150) (lf 7453376426261984362564) (lf 1269903)) (node (lf 138001260044443) (lf 927840485727911988) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449944167) (lf 134148204101727) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 9002920916466635718676) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 8560090982201348735014) (lf 13355901063)) (node (lf 128105521160357) (lf 819747494782369816) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315480645) (lf 882782499154460684) (lf 7315480645) (lf 7315480645)) (node (lf 7584161873) (lf 115454224334856) (lf 7584161873) (lf 7584161873))) (node (node (lf 82209907356971112272592904) (lf 810727101253836816) (lf 8560280135584721895466) (lf 82209907356971112272592904)) (node (lf 92487031319405306755432466) (lf 9297933718055750565916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728709) (lf 936839988334166054) (lf 1728709) (lf 1728709)) (node (lf 8255332443) (lf 7305712370893166362636) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107389979) (lf 107213927137324) (lf 891813888537444408) (lf 6107389979)) (node (lf 135802102669479) (lf 1134999473396580392) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 1099000917779185732) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 7674611227969055965204) (lf 8657969249) (lf 8657969249))) (node (node (lf 794657) (lf 837748699420622864) (lf 936856481880997956) (lf 794657)) (node (lf 8389107765) (lf 8855364996966898057270) (lf 8389107765) (lf 8389107765)) (node (lf 66528037642343) (lf 76973061799944) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424565) (lf 8117315080136474017828) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 8117396144929766834212) (lf 155659)) (node (lf 99517145063557) (lf 9297915697060171284496) (lf 8117504252211544850506) (lf 99517145063557)) (node (lf 1459221259480481796) (lf 138546787385430) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 1044925280483049480) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3285391) (lf 882796793678037030) (lf 13624254603)) (node (lf 1417261) (lf 1135006070465789976) (lf 1417261) (lf 1417261)) (node (lf 61028331806791) (lf 1004410478975811604) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662515) (lf 114356457701384) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 113262784528408) (lf 7674728338052042227762) (lf 14161240211)) (node (lf 64325255864371) (lf 1080949679992864796) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248672278) (lf 1004417078058942514) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366109) (lf 7453367388276404027404) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85835946946058649289785356) (lf 878304194132918326) (lf 936856480001851452) (lf 85835946946058649289785356)) (node (lf 8120639541) (lf 837764096744439852) (lf 8120639541) (lf 8120639541)) (node (lf 1990887) (lf 122609103372362) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 7674674278363839266836) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3539279) (lf 8560172045895129923620) (lf 872488965)) (node (lf 100616656707719) (lf 9297969740255699828752) (lf 1044949470007853136) (lf 100616656707719)) (node (lf 1712327) (lf 122606686879752) (lf 1712327) (lf 1712327)) (node (lf 1957999) (lf 93462515236872) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 3187075) (lf 9003056034351061729318) (lf 86321394720901)) (node (lf 59927477723149) (lf 8053768216) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510223439) (lf 1004396186398179364) (lf 6510223439) (lf 6510223439)) (node (lf 16980549875) (lf 7674512144379207122956) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312403) (lf 927848736091652124) (lf 936846586276347954) (lf 10537312403)) (node (lf 64324987297813) (lf 6715425583125804515368) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675210) (lf 122608700391484) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140754468896988) (lf 8117504218126684389388) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 270363) (lf 981897981551394894) (lf 990906273405468732) (lf 270363)) (node (lf 33539064487963) (lf 9298239971626505338924) (lf 33539064487963) (lf 33539064487963)) (node (lf 7315693605) (lf 122609640243282) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 7674728321559367811092) (lf 3408159) (lf 3408159)))) (node (node (node (lf 882795696851353733) (lf 3391835) (lf 9002947946860493013028) (lf 882795696851353733)) (node (lf 2751766537) (lf 756690501989793816) (lf 2751766537) (lf 2751766537)) (node (lf 58829979607051) (lf 127550328922120) (lf 58829979607051) (lf 58829979607051)) (node (lf 1974385) (lf 101159096745992) (lf 1974385) (lf 1974385))) (node (node (lf 1187983) (lf 107212852977692) (lf 7674728333653995716650) (lf 1187983)) (node (lf 3020234769) (lf 8043537106642709839900) (lf 3020234769) (lf 3020234769)) (node (lf 1728595) (lf 122606553235492) (lf 1728595) (lf 1728595)) (node (lf 135805928259766) (lf 747674507984289804) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143619751945) (lf 1080971124227833896) (lf 1098979471933276216) (lf 18143619751945)) (node (lf 1098979476296204436) (lf 8855364989270316662824) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12839492374438441861148) (lf 1004413780731969604) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023663) (lf 7674584206371291693076) (lf 2023663) (lf 2023663))) (node (node (lf 1826959) (lf 131952334995552) (lf 8560181070686570725444) (lf 1826959)) (node (lf 137451504222362) (lf 981883681256456244) (lf 137451504222362) (lf 137451504222362)) (node (lf 7449927751) (lf 747674506507681800) (lf 7449927751) (lf 7449927751)) (node (lf 3162411) (lf 9002947938064399990804) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666164743) (lf 3195235) (lf 7231952430489609371686) (lf 22541666164743)) (node (lf 127555698237606) (lf 92367030124568) (lf 127555698237606) (lf 127555698237606)) (node (lf 7315480589) (lf 1004418175020449804) (lf 7315480589) (lf 7315480589)) (node (lf 132507124957392) (lf 134148203708424) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 936836693155233932) (lf 927831143100301328) (lf 7231952437086679138354) (lf 936836693155233932)) (node (lf 102816485367955) (lf 810733702887145500) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443482323) (lf 1004423674323501094) (lf 16443482323) (lf 16443482323)) (node (lf 16980599019) (lf 828739301277106188) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 1080958476085461027) (lf 909828287046959160) (lf 14698127515)) (node (lf 828762948696850582) (lf 810742496698466348) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 106390194929471084095471648) (lf 945864779774967878) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249042672) (lf 765693307761541140) (lf 17249042672) (lf 17249042672))) (node (node (lf 319523) (lf 1134986279256260624) (lf 8560280149878373056580) (lf 319523)) (node (lf 68723570810909) (lf 1080963974181027894) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642281) (lf 828743699054886920) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 765702100633337892) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 882795691481989156) (lf 1106053)) (node (lf 125906229502117) (lf 7600833256674315042832) (lf 8560235117180634153034) (lf 125906229502117)) (node (lf 1630279) (lf 1080983765390327898) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 828753594659684360) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3195253) (lf 891803992932794406) (lf 13624369291)) (node (lf 7315234859) (lf 100063611633688) (lf 7315234859) (lf 7315234859)) (node (lf 100949364644900102929465414) (lf 936830092729516052) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224480056519836713138) (lf 1044956066809085960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496403) (lf 10939531288) (lf 882803390747803698) (lf 15944596496403)) (node (lf 29140480991253) (lf 9298239962830412316700) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626206978131) (lf 101161445589048) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658419804) (lf 8560172032700990390284) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736230924) (lf 1080971125167358006) (lf 1098986069003108412) (lf 85837127663781805736230924)) (node (lf 8120639529) (lf 927836089292013612) (lf 8120639529) (lf 8120639529)) (node (lf 1925315) (lf 1004418179583852624) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 9002839851673342902292) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 7748524313849688014884) (lf 1409392645)) (node (lf 15503515783) (lf 9297996761853464100880) (lf 1044950569519480914) (lf 15503515783)) (node (lf 15638077637) (lf 6375833608) (lf 15638077637) (lf 15638077637)) (node (lf 7449960527) (lf 93465736462344) (lf 7449960527) (lf 7449960527))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 828755793951522858) (lf 6346382602072256233604)) (node (lf 95119165653132) (lf 1135026961187029016) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750412305) (lf 882795693293994020) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664461493) (lf 666609717912698892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147990677) (lf 1080971123422527516) (lf 8560280139982768406578) (lf 12147990677)) (node (lf 134702591025331) (lf 810740299956912168) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956382669815962) (lf 114355585286204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 8560235083095773691916) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 1080977173353726030) (lf 1044950569250865212) (lf 188431)) (node (lf 11584825526706189451290) (lf 819754094670823476) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16443580645) (lf 1044957723861254236) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 9002893894868871446548) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3178845) (lf 9003001990056021557284) (lf 2617319431)) (node (lf 57727112224777) (lf 837755296490422296) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053955576127045770) (lf 134155384815624) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211049) (lf 990893079265738760) (lf 7584211049) (lf 7584211049))) (node (node (lf 1171591) (lf 119859854393379) (lf 882798992701292586) (lf 1171591)) (node (lf 335889) (lf 9297915703657241051164) (lf 335889) (lf 335889)) (node (lf 12470404365078690807826) (lf 1004400584578973734) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955258445950943288) (lf 9002758782482003574796) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 810742494416699427) (lf 7748515317645549535288) (lf 1269787)) (node (lf 11437512781245968695334) (lf 8855419032465845207080) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16980353181) (lf 1004418178778546244) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 9002749779680795328532) (lf 2105473) (lf 2105473))) (node (node (lf 2214830097) (lf 131954482544752) (lf 7748542345840383574084) (lf 2214830097)) (node (lf 4094124061) (lf 98964100350004) (lf 4094124061) (lf 4094124061)) (node (lf 16577798375) (lf 76969840574472) (lf 16577798375) (lf 16577798375)) (node (lf 3326251) (lf 1044916484659019796) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740061028098481635332) (lf 3178857) (lf 9002839861568947552294) (lf 9740061028098481635332)) (node (lf 10994736873683535806474) (lf 837764092583575576) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7315628113) (lf 1044957718492545036) (lf 7315628113) (lf 7315628113)) (node (lf 1990771) (lf 990899676335603720) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 107212048171024) (lf 828760195219259442) (lf 1204243)) (node (lf 133603213631667) (lf 9297978754052024352796) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810629) (lf 1099000915765919782) (lf 1810629) (lf 1810629)) (node (lf 16846315707) (lf 7674674273965792755724) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 94568939716652) (lf 8560226100085774745656) (lf 14698111115)) (node (lf 1107986125593821334) (lf 810742498980167724) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876647) (lf 1044943972181205062) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 7231925398996240449556) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 6862891436130552741904) (lf 9003056050843736145988) (lf 1368227)) (node (lf 1056829) (lf 1135009369001033786) (lf 1056829) (lf 1056829)) (node (lf 13282196226605860028456) (lf 990873288056143880) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506491) (lf 801730897652367396) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 990882084149493796) (lf 1138823)) (node (lf 8412526037914533249156) (lf 8855211853688846254096) (lf 9003056054142271029322) (lf 8412526037914533249156)) (node (lf 12027664488512300269574) (lf 138546787582048) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584194667) (lf 909818389160312840) (lf 7584194667) (lf 7584194667))) (node (node (lf 1946296333) (lf 3342709) (lf 909818391442309158) (lf 1946296333)) (node (lf 4094009381) (lf 1080966172666970136) (lf 4094009381) (lf 4094009381)) (node (lf 131405666967755) (lf 990873288258060308) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727597867109) (lf 1099005860212703240) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 29138736029701) (lf 13087211544) (lf 8117459203021131530290) (lf 29138736029701)) (node (lf 33538930286613) (lf 6862963506918730334248) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961290) (lf 891813887665029176) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792886373586534460) (lf 8117459182130410602508) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682637) (lf 107214866661434) (lf 108858899480636) (lf 121506840682637)) (node (lf 101717040857256) (lf 94566053756972) (lf 101717040857256) (lf 101717040857256)) (node (lf 8929278100447367282850) (lf 1044957723055947856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 936830091722719252) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 8117477209723059650596) (lf 4630683653)) (node (lf 2751782949) (lf 79171280355344) (lf 1098999263142969436) (lf 2751782949)) (node (lf 1663051) (lf 108858027065352) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 882803388063301640) (lf 16175194343) (lf 16175194343))) (node (node (lf 774704907278172292) (lf 3359103) (lf 882798990016872490) (lf 774704907278172292)) (node (lf 16040419495) (lf 131949449314328) (lf 16040419495) (lf 16040419495)) (node (lf 7583965201) (lf 1004413778584485924) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 738667308729532428) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 774711505823563816) (lf 9003056040948131495986) (lf 1677910035)) (node (lf 134702591025317) (lf 819747499211669544) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332555816989) (lf 122610311200828) (lf 53332555816989) (lf 53332555816989)) (node (lf 14093889000144529899614) (lf 1044912086612508684) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1319063) (lf 10939531350) (lf 1098999263142838332) (lf 1319063)) (node (lf 11585104749883086422042) (lf 837768493180338228) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16443547813) (lf 1099000919389798492) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 7674755343157132083220) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 765703200144965670) (lf 4765048839)) (node (lf 57728185999369) (lf 85769960259608) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241787979) (lf 1004400582834143244) (lf 6241787979) (lf 6241787979)) (node (lf 7584194665) (lf 107756703416328) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973577) (lf 878287698908119056) (lf 8560226092389193351210) (lf 1140973577)) (node (lf 1369155862324903952) (lf 774704903586414620) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 14698569875) (lf 1004410480183771174) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710125199416) (lf 765688909715030028) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107144219) (lf 878301994438541356) (lf 9002893914660080746552) (lf 6107144219)) (node (lf 101717107957927) (lf 92367030583336) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 1044957722250641476) (lf 778331) (lf 778331)) (node (lf 1056893) (lf 765693304540315668) (lf 1056893) (lf 1056893))) (node (node (lf 270361) (lf 756683904919994384) (lf 9002920942854914785348) (lf 270361)) (node (lf 33539064438813) (lf 1135006070466347060) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781927) (lf 936825693675814920) (lf 16577781927) (lf 16577781927)) (node (lf 3227955) (lf 747687702123823140) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2885787659) (lf 3309929) (lf 990883183661121574) (lf 2885787659)) (node (lf 15772000427) (lf 1080958476085461016) (lf 15772000427) (lf 15772000427)) (node (lf 6241689613) (lf 1099000914021089292) (lf 6241689613) (lf 6241689613)) (node (lf 7852679219) (lf 936859778536783880) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 1135014318145765392) (lf 936846584397135922) (lf 5570453523)) (node (lf 8929061901273753084066) (lf 837755300651417628) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1613973) (lf 122606955888682) (lf 1613973) (lf 1613973)) (node (lf 9298289549712696230074) (lf 882782497342455820) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537051025429) (lf 927848737702264884) (lf 8560280143281303289912) (lf 33537051025429)) (node (lf 66524279136309) (lf 819749695953223724) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 1099000917913403462) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 8117369114535909539860) (lf 3293443) (lf 3293443))) (node (node (lf 88253503491431971867082756) (lf 6641584550441164013584) (lf 9002920943954426413126) (lf 88253503491431971867082756)) (node (lf 581699) (lf 981897974907617358) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 747687700647411720) (lf 16175145189) (lf 16175145189)) (node (lf 3350935) (lf 8117369123332002562084) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p38942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c94207538d81fa4d52025c04b0275212643488488fd722a43f5538b8c8619b29c4c27b07914e1e3549385881e4e0e40a889ca70303ec9aa537f8f3622729bec0690bc210a29bdc0d701a600aa207c3fd081d4de62ae876b0ad9495e0ba9256a6ef033c954537583ea176c985801704754dce0ec83d726e305740c9536f83b621ac0c987ab90161eaa31fc6f3079515c62ae85708c7b18fc31e859ea6db218c453c8a9114d299e1cb8399070a299a9b5c3970732240a9b3c0b3035537de9b38df7031606346e54df79bee061c6f153698bb6181a9b3cdf11bae06247344f2d88ce120479652df8b824b7a9b2c7dd10194d561fe803f024e4c942074b3f967e4d529add35b12714d5e9ab8aff07aa2b929b1c76d0e4d4d8604f89eca6bf0f5c550535d92a60e5448f535b87ae26a29acc4090c36167a9abc3e907ae2e3a3ebc7ff0fad2cfe1ca8383167d4d5654b838114dd4d4e182935180560a1c0ba83cea69f177c2ee8754a69b09ec1e542e583e60b929a5c6f3079906b63b681aca693172c02c85f500ee4d1e43f878b90ba1e2a9a2c6f3079d4d0e30d809905194d063ac86a10e354cfe0f480b301e53b6e99f8edb052e3c2299fc2a705263b7a935c2a524d54cf62d385f4a6770b1499cc64b0c8e167a99ac1f100fe09e2793cf27266a3c542338f3aa66b3c9c99a84651e314cde2d3840ea66b11ac793cf2b1e4e11f47874bbba4de4cd41c1839917754cd69378a8d070a2a12999c04902753b4e12e82451da538a671482471d394cc63ad871aa65f11b423491f0a65b07c40438278902b217440a532b8b82013410f53298b7e1af23cdc85d0f354c9e0228218844301141105325902e1e763ff879ca5bf0134060486788fa11fc6f347a78ed60f5c0ec816710be218443388c1116e21a43f887a7100e4b7c0c9924305c204541bc8348a4f3178493c53238ebe0fe2397c0b3015a1cbc030802aa62f07d41a19316a59f16ac01992cea6431f743ca531f880e159c214531d810e09da3eec8af0fb94c6e313862517554c660fa833d262f012410f531581a203ba989d3130b6616bc8fc5313a06216ac8195311a622479c2d89232a62316ac2d691e8a61f0444271530d8f0e203a985c5bb01814c26203806301b610a2977c4070ace4bbc6745307805649f417c8372a60b16ec981c2b12603011406052ff811e115297ec16f02d6115297dc8610ddb22dc3d3421d8dde1bb42cf40c183ea087205ec0bd00320302979c08f08ad49e60fb92789e4b3c948f392f323a93c96792846908ce3cca792d21309023c9297cc241209939fe73a8e8f08ce39fa97bc6f10aaa1caa97ac15f0a494bce23784671e21129e2b380db094d4bc60478458a5df01a421452ed8dea137429952eb9cea3a3c2408ddea5d34ba48f3847f1e654ba623e84831e214b9e797922b0902478a078c0cf01e14b9640392e390d2219a970c043252a00aa96fc6eb02ce0eea0d6c63d0ea906ae0d581bd03594b7618d80fb02514b6e2d48204a5b3174c02f8422a5af080c96ac07525a71ee43c3c8b10f0d4b463218670a59f07b419582ab040d4b3642288c10f3d4b2e12b8202a5931dcc40652c78e1e1aaa156c1ed00720ab410352c5816e06640ce81d0a5872044443c8a1110d4b0619592bf8e221aaa3bec77d11361aaa95ec0fd02514aee2d9832f040d4ae60ed81bb0ada1eb4460885ea56f100c33e80fd09b54ad609492b38f7a1e664478798a563050c36292af82aa1b74956c7a310d222aa955c1c1037e0b243a78374a553190c16452a782821b1c1ad86dd254b1fa446088a2a5471bc429952a18b76086a94fc08d016d4a6e204929aa53b176c132836500ca08ea33ad295027519be33787450ce94a6e30d809908ad4a668a6826121051de637d83ca8eef197c2d182a70e220b7c3ec87db0eee1de4442887b0c5a4a5e2bb85f2a52b040c08081d0a52307d419e82610431491e3ee88af11291f0e94887c2894f1934253481f8ace1934255472f8332067405681d10202207a396c72d0e821cba40fc1f7017200ac0cc819d248d1f362b384a68f071e0c3e6481990ba207a3b9c77310314a2e0038005062a4a2a949c819252322bc43b48279126209a3e7c8af0f9d4336307860d219920fe3be883e80130024000928f8b961082946c5f510f31ddc43c528b875a19fc17347e18efa1f8240dc77710351f1645887c4a51316ec2e091f4a50f1f1445887d0a50b22bc3e152838fbe1f4e45087d2a50307d4110527f8b9a17d23c9c86511261e4a93ec149028e00aa93dc62b0142122293cc069047549de3f888c1116549d619a8105060149ce13e82c6a4e30e3c1bd838b167d49be1c7837b071a2a5a936c2a305420a4476f526b85520a5486452698cce198c8c2526788fa3a2a932c1bf038a06a2931c16b02de1162930d26122de12048a9526188de11a48ae525d8812101492e91a924bf12048c6525d88de11a48ca525b8382071c0d45259a4b23c2423f91bca4b3120423e8f04a4a30d7c1d1420383da080a926d24f249a4944812830b2211495e3a08281079d493e927832106120c7480252558e82494e0b683cca4a30c3c1928ff6a49b4934927d24f062a0cac7fa524fa02a0c4487c524da00e43b418c914ea497198c33391c0a4930e341c7891ea48f01940e8524584c20aea921c1e707f1) (ReplayFast.packedGroup 6 0x511e13d9344a88b033c4c58989013650b45e193eb04f61d2c16183cf045605c49f85443819e03b2a20c11502a5506e0ae941a82d705a40b5802aa87f088c137541b87c2506aa1ec14102a9509e0b4812f034d50463a187490e552f46516942705ae2cdc3218bd117be4fbe3b686050cd92f465eb93ef284e1dac51681e305a22ddc16b8b3717a215bc435880917ae50445e1942328515046302876b07b2490c1bc941127154bde379872a97a3151c29d8bdf17a21db497b543b8dee0f34a1cc6910ea950de0249280a86b21e43dc543382820d6aa10c16d284150c637d83cea85f09ec9e981c7268950b60ae83d703294fbe51693ef05ae2cda9f7caef17ae1524516809f03ae509c3b5856f05a24fbc5ef942b8eda50a6302938aa7df2ddc43086ed03ae0fb49f781951786055c0af827b17a21bf41e75427945a0b745ed54258a961d742b7542384f61d043a283cf038e4f4aa10c27b27a6507e3a583cea83b0574a0dc6e50779506606780f4a82f079c3b58570a82b1c74a09c89b100550463a18bbb281f08a4a06c37503964aa2a05c873108e1442a04c571272a0552a03c22304d9501616182c90c8e0a32a01c15d032a1bb4430856aa80308149ffc7c1102d4ff637584410a494fee13f861ca7ef033c1bc8bbb27ee08a41058268a7f30fe49dd8154a7ef0de45dd822905860b2413e874f27eb49f41ba53f38dfa14da9f8c0b1015600aa9f7c15d0a96076c43086ed013e06529f6c04301714fae06793d384f60b1a45ec6250eb615340af86e308821c749e985248f571c743d588bca7d312b49f3c6050cdd4f960b38524a7c709cc15b533f819e4cfa9f0c0d101e94f7e3ae85470c564e9e9d3856ea7bb05bc29a53db8c6a12629ecc1c701dd4f5e0af854527ab1b8c29253d38ffe22ea9e8c1790dfa14d29e7c80725c615c29e6c0cf058d1c9635a8724a7974bec0ca53c9819e4eca9e3d2e50add4f160ae8194a7731dac9dc53c3811e02fa9e0c19525f615ba9dfc6f10a694ef63b8880ca7771e8c40353b9872a490a9dbc2d905ae2f6c51693b5819e09ec9d9c643058d4ec632682c6a75f1e743da53ad907e204a9d5c6e30a454ea69cf93a78e3a4e9644d88608faf1f5c3da53a380924e862dd821ea6d71e0442f535d885210f29a9c77f0f654cde0dd8874a65f1904254531d8b624e1a97ac6e311254ba63ae854b273d4b9e3258606a5bb1fdc3ae854b25c64e7a96dd29f016e4b1e06982c2a58b132c33752c18c860b1295dc7f910d54ae6088869506054a9e44d871ea51f026c0784b3f8e3616ac38e48c983f64d4a397c0430e5d231e02192c48f4f14fc3d348c58aba4ae22eec1f70bb915b63b1856c918716ac96348c18b664b0245fc389254d22de97492e6916b11bc99748b1806a4cda0d6c6ef035922be9b5935c9153299c59f48a18c264c72449c55f25e921a61ff928e90bb00f495d485383da4b6a405c03f25b907fe0f681fe84eb07c413a427983e209e213bc1f104ed15be2ae856e883b0ffc20e442387fe108a113c1ef044d08960f78224840b07b4102420183da0802103c1ed040d0b9e0f982e689b3100c26c441f87fe107a210c3ff0841135620184d489af100c26b45218abe1482292c55f0a4912662b184988a3f157c28f47b190161ec2404c80b10111fe640587f88fdf202c3f747a590161e920ddc86903751ea643487a8905b21a441647ff90d2214a3d1c8690f4500563ff80148f831ffc3e0478d8ffe1e323f2c7ff0fc91dfe42e877e8f2321743c8484190ba2102448c893112120ae449882a8fcf22a43f348479152211a44dc8b71169213e45b884e904b22dc41247f3916e1fca438c8c110e11e064608780909b2304426484591822112414c8c110511fc646087f08fd323043f4488f911e226a42cc8a110b120d645088348fb722843ed463b916218ea419c8b110651f6645887d890db22bc4364771915e1dc241cc8af10711cfe464873e911b230c39f4875918e1cfa439c8c50e7d21c645f873e8c77223431d458190e21602437c86f0b0121b643685808f6b21d42c047b390e616020ddc7b303751ec63da81ba8f5b1ec40dd47818f5a06ea00ac78100291dfe3bf80148ef71dec00a47758eea00523b8c7710029148e2af85228a1f158428745118ac2144224bc563092d126e2b1849a89b7100c26d539f8aba15b22b4c55d0ad115ae2ae856aa6f3079c9bc537584c64dd2951c56525454d660fc9358844307d4110532783ea4c9a996c61326594bf620492fca5ff102497f530f8d2a4c3a978c40925e10ab62d782aca54307d495052f388124bca96cc3ff25b14bb62b292eca5230124948421f83ea087a10cc1f50431086e0fa821a8957159c255452f8aca14ba22dc40908b51156204845488a71024229527583f649d2252c5670949128e2b384a28953159c254423b83ee08ea146c1f905190bf60fd82fc860307ec18044e38816138a182c1fb06090bfe0fd82fe860707ec1814429880e10a222bc40908ad116620484588a6f159429b45338aca14ca298c5650a6114d62b28534a4c71024931537d880e4df29a1c1f926854c5e2df9316a65707d4995529d83ee4a729cec5b70d794e6e21a80f0a73303ec172932102514e5e0a9939590c61e8645487a08bbb08ec2ee82c68f5f1ebc0dd5393807e103a9c8c129271f)) (q (ReplayFast.packedGroup 6 0x1d425c8420aaa7172c32e85f2aa9b172caa6555180ea553e9a385f2aa9b199c2f954f9875a53e2aa5c8770be555262e585f2aa8f03f40935545887603d2aa1c0dd01714c36986840eaa8301049ff8202aa7f00d4207930d00e954f60209520aa7720643d947d78efa2072309c6130fae4cb2a94c78b2a5154e62df8343250154de3f587acaa6b041418255338286524ca98d2ad02a554be32785f2a9bf537c597552580825494102552d80b201daa95c6d51311530601e815104a65302a94c0e100e9549e2ca86bc8f1f03843b8878f014d54963dc88792679548e310886caa434ffc102551f80b2054403b5515807e103ca8a880eaa3b16342e292f3091a1082a8dc8790be554662468868aa2f172c3dc951590f2544e32f85f290a700cc18c8852aa23183c436550f84c24c62a86c83f1039542e55a853b15754b4e969820293cb0e144f252b381f60c5c9595509807a0c8c0a892b2aa0f007c05c5505893a4a6a20ec5cb0839540e29392f0aa03172c43654ff8fda1e8c0a954fd82221a5418253e381364f8aa7dc8870c5953e6001800504f24a0c17354f787062e12a7ac293075a2e42a79c67f01f653cc17287e30fba1e6c44a812707321aa2a79c385070653c6093937f0d5153be34782fe978b0f5c5e254ed898e4bca99ac3ad0c1e4cd2a75c3ad05cd2ba657483d915e14ace09392b310a553a62e594e780b2108aa72c03d024e4acc102533d8b964cf2a71c68701fe1362a70c67f0d51537e1c0838314c953762df821ea65f132499754db87ce4c8aa6cc6e510e1535e3f48800a9ab07e40fb82c4a8731a4ca1c54d38dca1c72a68cf8f22f60cbc80654cf85e6044c346834aa4e700ac9bd9272a99b027c0eb8194a9971abc35a9338a9930b1c164827f045a167aa63d36d0dbd160641f8580a98b1d0c3a7866ca9871b140a18510a8c3079406294610ae1530603b92d3040952fe0bc86fd0a654e963ae93a48197032c066802aa97b057437283baa9771b341bb54b98a761104257920ea96f1b240a2835aa96b152c0ca54b382861b1428754b18f821ed2a57c2e10d320d32a56ce9d049e4162a55c5b5081d1eae1f087aaa95352a412e824f202152a672c82511c05529e4318865114e224436e873b0cd11fbe2b8949f0fde21aaa52d27d00560bac1b952e1811a07e4970549d811a02fa98dd49d26362e9aa51c43b04e14f2e0ed815f0a7e4f2c9cf548f8712523aa50c2e106b9527e1c481410d8e0d6aa4ed31b0c563072a4dc8630fd60d52a4cc53d14c1525e37193a6a92b07840aa54938d8a1b62a48c14102862dfaa47c141290152360b481a2a9173c9c45a91d90902486a085c10f02160742a44c6270c4a2ec2586c5470a9214ec58654878a8e15245305485826e068aa41c4c7253552063b1940983c25022601c017003e02fa522c1df07ce1d7c1c683f8947b300c52284af1479300e25e84b3180551fe0b681d0a8fb05b41e7547b8e8219c2a3cc4b1180530166028c1aa8ef193406d84a8a76305149d85475860e517c92654738fe6200a602c4af180951c60b6934aa8df05b4a23546d84f60f3aa35c0d704660b229b5c55d02864dac2b8422780ae089a9dbc64d276d51a6161946783960ddaa32c6e30e39518e0aa87a30fd92c462a3854d1621518624c882b90562192a2fc10505f94e969cf93a50e3551761ac873f8fde1cfa9d3c75d274d51269bd82c8a7d3102c2048530a76f036c16453b18d920d625efc02102752f465e88154905f1ec44174bdb8e861d145bb4bd78f521fda3d5c15d0dca1eac0ca4bd18f421eb205bc043016d2f2e0e38534978721e44374b3784520b14161874f166d2dde11482c9166f072c1ba47d58f361f52577c0db27612a3643c880e945b088c2f2826e93132f5c5e88a2d131207a45468aee93132f445168989095a5062546d44917b62a344c483e907ae2ddc5e193b727d22cda546cbd1145a2a3457781e928b92a36a248bdb131212b4a2f8bdf0eda152454684af17964de4320886b0ce6202430293b9166d517ea248bdb131212b42a58a8d26f221ac40493b927ce2cdaa2ecbd1145a262425684af27c22f2aa24d44917ad2f465e88bd6a89312ec4c454458df60a0c1e753f7a74a4e7a8d6c1c701e92f4625e8989a8922f444c4898b83d250624c4cbd128922bbc4c4898b16ee0fa416682d3166e2f6c06786430eda4aa4339822904ca51724c5c9892892262ca2a8bda93172f5c5e882d9166e1da4a2f8aef03b215242b792fb28892626577944917be26245bb83f10c5646ca4c4caef17be0fb45eb8aef17be4fdc5ed875f289215348d7828f03b2262c4c4856f0ab2218428986ed28be026c0ca8197285a055c0ac8bc3276e1bf459b83cf05620a0c80e91b30cde00f431486010bf6081c2cf87b70cee137441c84db2359517e5e8944901e10bd614082f4a7ef1d7c0ec8bd127ee50945eb53f783b221ac40483f91316262416c93f7166d51765dd9146a8b7211c4315459909e2182a2bc7a9100d4ffe9ff840ea8ab1db496854538092087aa28c74b27a551265e884cb2891513e422885f0ae1513611982f585ea00aaa24cbdb17a20b4c5bb80cf28922bbca25c1e9016603b2a24cbdb05a62ddc16c8b3717ae079c3b38bd1131626242a4856f10c221ac3768809288a4fdca219243037a0f5c1f68bc317be) (q (ReplayFast.packedGroup 6 0x340e2b38d2126fa3362635c25710a5012eb028c95066a0d7ca2f81051b861d340e181c9079e58246818c6b18d206a4025560f844a58369428784ac170cac66d5609811a010c19a810503f60d7c93a859b005608ac1cf55ed8ace57b2b03c1f105262282b02c753039e0b22b01c78d1041580614f8d2eabff140464a55fd84a231da64acc95194d57ee1af82fe992b370c62c85650ace32542308c99086a119c64754858aca159c047845a992b4bfc64a4c19aa72329ca9c8c19290a323a60cc4f718315216a9c8567290a159497f8467192957de354887d0be154e627d8c18aa231c9c2ac54859832370c27d8c589a0731ac2828c68994307c42d1951098331d343a3872b194230642808d031b9236fc38a8d469a07340c38787131a89340e6dd87111a7d30666508dc318ee1d4c3a68747039219b4a9c8c19290a31cc6dd82b10cbe34fc67e83cf17f20fd41e983ad1a062f7260cc753039e159460c865f18f60ac41635485851e1594afe865f18f657cc1588d8b1a8a33fc6c795f703e21004205930f09ea52146898d630cee0eb42d38612abf30e349ddc15327760fe2a9cc7530e8e19b40248c772a7257e4afd865f1b9234a436a82d3176157eeafd8565183257f629d8c1cabf736ec6df8d270cbe1b5461055f98ea6073c94882c8abef363c28a8dae994332846538dc318b215942b392ff08d63252afacbc30be131b621a8c6c9b8757d46e14cfb81ba133266accfb26fa3352afad5cf0ea6073c16355f38ace17342e58d7aabe3009409d55ef820a04eaaefc0390b520a8412882029b87370c27d95de8bd317a443655e98b9a57a2965c5a9259535ee6bd937d19e957b62e685cb2bcf32b49be8cbcabbf3254aef8469191d577e21a84631931370eaef8dc2990b159c2e685cb190a4df464955df89fe577c23f95e6abd7159c2e685cb19ca4df46b4482f905e1262af4c05704960892681c339067a340aaf3c46d1a9d57962b385cd0b96578e66f937d1a9535fe2b38cf726fa35faa42c565290957860828302abbf361c27f84691ab557762b3953f0be6037432784ccab6f159c2e685cb2b1333bc9be8d749b8732842368c949b6f1454ab84d9f8b6a56226c5c5650ace4bfa6afc67d156e4af263bcc771abe56dc6e14c779b3e362c63b847b1b85362e2b2856725fe362c22f84f71b6d576e41f877aa83b07843b1939f10ab4db436e48518aca4af43fcc6ab0a4705f4286405b8cfe1e742d883fd0636202c07d86ab0d5207540af868505ce0b942a2852307c2050442888550fd61fe43d8949f00b650725ffc55b0aca159c6048bff028a52ccae495d9908e1eb2aebc14303c21d749cb939eabab015c3b855d38efa204aae8c5b126a9573e2b285670132186c22d55cd8d1e0c0a286c7010ab11256028877089271434285849509264cdaae5d38f024556deadb84671b152a9e25d8aa6ab93031c0648770ab8f229c36e55c58b7e0882ae1c56526794dfe0938ab7a6fe1aaa52cca592b862ac42a58ab6ab8714fc2a28abcab834cf428455bf86ea0bfaadec0492a71367e21a8d9eab6f15942b392ff18ee12046e15521a5a601eaa42c10709c521f6447887c98d731dc2d38c652b6e5214a908c59007e103c4068817101e4a143ce87c110f231acade95c118fe13e4639818b02520c4c18f8c5f18c20e8c92895beab83319419686d5040a318462d83a907460984adfc35118ba565c61155bd8aca03dc07e80fb18de317c34a84e2aa43521463b8c650b4e070c0e484fb0a0213ac63981a918fe31bc389867d2a42103c409888f0d560cac18a8c5b18be56e60829332aa4300d4611548598ee31942d3874d039a070c0e487512a42010401f8c5b18b256e41a1833918c231fc1e683730daa22a4a42820926ad54861838c772b6e31942d3952118c2103c40b880f0f3a1f0443c820518d6316c36a8c7f06860cec62c8c5f01f604a40c584f918e5548618395b718ca169cadc952118b556ee40a840eab730c1c19e833f0666316463f8c5f007e560633f80fb081e203440b88130fba1e74ac055b784ba308a99ec40b261d49fe4078879102e1e342e580590be60b5403a4c6b8b4e159c99e8c6b26fa49fc62e55b58dfa05e41e746858d0a1b9417355b38a8e1b649b6939eab6313142545499a6da1b6252cca592932296a990d32105cd56be12e9512a7b306f49ec55ad80be0892a2ec6c728b956a6ad48128ab574ad415655a989b620e43ca484190821f8aa86d50d09a9569e378852eab4b10d433755a38c361162aa9c5a32aa650d410155a182de14daacfc73f06b556762e580590841566e19692bf030e22743cd92bcab330d7c11d55978b9a089a3c1c7830f6956562e585f4ab270d7c18055918c1a4d4aac7c7490e86563635b8726ab17025c04c83ceab1301041035587850205d41e45585844a0b7c3ed87c6ab07009405f5581911e55fe173880b07c21aaaabec76507f255eeab686d8aaf31c0c38588712aef228c36e5575804a02eaab9c5b30cfe081417287dd0f6d55c607f868709b555be00782e6aadb2024456556b911e2222a75c68729d555a617387e50f69559e3ee87faaacb0fb45c8405b83de020c02d8014aac7204c20755618ee21e52aafd285044955760a89354aab7007c05d55598036009405c52bf8cfa4afaaabc6d50d5155562e580590be6) (ReplayFast.packedGroup 6 0x62c6a24c5d808a0e842df821f047a314ca8f8d28874316fc19f8c5c80b7012c02d83a10b7e0cfc0228c5d84c2087a1d0c05b0a02325407e83a097ff1d8c9e543a18a02325401f85a7081e203c43c88170f3a0e84597812909f231741288bfe98bb0154a8943a18b4e012c02a835f066e0e8411e951297ff33240c58cb4965f2cbc65883291a0d2cbe18b83131969016e02d825b10a3097461a405b8b4e015428095151929012e2f2805b192a370c62e8c19195a13ac67685a903da01bc1ff805518d633dc33e885109fe337c597840f101a13ec41c886d19de1824a428ce5009636dc66b485198d633dc2f2805b192a306465688510b522ffc0374c6b80b657fa5ffccd904aa1b54a9284ff19bd2146280960b19ed016e5ff8cdf0bca2cbc2d3840f1026223c40b879d00b633b46358cef09f233dc428832d19b5214633e885098d72ffc66f85650ace119467292ff19ea120c62e4bff886a13dc6778ce908be33946c58c5d08f633d202dc05b09ce337a02dc06f07fe17942d38b2f081e204c44788170f3a20343ee856508164c3c66b81f3099e2ffc2ad84e509d233bc67b831b0cfe016a5ffc56501fa03ec676933d19ad2cbe01f8041183232b2429c4b1169915f6ace857b90321efa2b9cd27189a0466018951e80df01bc2d28d7f0b4e15ea037d6090bca01bc08c8c19006215cc2be8d7f09ee139c6b8842d1aea34cc32bc32d1a1515f627e85738afa15cc1fe96091162203c43c80552b5d061613081818666138a02dc80b270e4d5435582e50302061402d854b17fd04662b395e680df01bc6bf9609006616a42f28119185e31ac197832519aa012c6814119823235c40378d7f0cfa100cb04803304ae16a402a855b0f6e1efc3de87b910721e6c40a888f10f222c42f985f50ae6195c36884ff192a0cbc97745f7806616a4ad782a311021f04965457d8ace35ea037d5ff2c1204646b88403006616a427e85731162205c3e08c2f065201ba2bdc4fd0ae5046608c84e91afd04662b2840b261e33542bd960904ae214c3de888f063200cc08c95730f7221e43db87dd0cfe16a402a855b0d521aac95986d30da2527c34287eb10e6195c2f9457b89d632522b9c5672bc5046607e80fb023235c434a8cd489c70d7c1d0400d84ae16a41919509001a530208cc56501ee03f42718d70810b54bc26640558b9a172cb048b2f0b9617342f28c851afe015460c95ed065601be6908d3280ab172c2e68c851afe338caf28035165e17242b985790ab6159418d840f101a205c40988390f3a1e344478cd52b8635c403780fd09b2048c26d817d02be01542f586a30e0215142ac95b680df17342e58c851afe2cbc18d8cd52b8635c467195e5006a15cc207880d107215e408c84db029e172c2e68ce32bca32146bf8b2f065a0464042814d0ab617242bc80350ae6103c406883906363354ae18d7109b2144442587b1108e203c43c85c70af615f40b2851d0ee221cc03786d32be6196c2fb4cd58ace517a042c0350ae6103c406857b0afa014c3b88083010a57acae78cf8990b172c2e68ce32bca00d42e485730af215ec2be855b0ace140464284f909d2103cadb8d71101a03f441c84d909b6145428c95eb2b9e4c7c0a7814d0a22212c3d880530ee2020c66a531f8b9a172c2748d7109f256dc2bc8501190a03f467195e5006a15cc207880d1072136c28c84d9102e1e343ce85c90ab6048c29f80550bd62aea02ac07b00ee075c02a80532bb21442671d31f085a172c2e68ce309fa35fa671cb2f0b960cb46994b2f8b96173459795e52c12338c98fc4ff1929338e0188ce2a5df03f426c812709b61aa435581430da61b8ca054ce38b96173459795e509ce35c42e685cb165e57942168d3319c635fc2b98d0b09ee56da685c18b0e26357a671cb2f09fa5792620c261265530be12b8204965f584401f85cb0b9a30bc1bc85c90ae615e42bd857d0b8a156c2b38b2f1afe103c406881710721e74671937d263e0144b04940119ae570c19b8d7101fa136c26c935502521dc40af81430a22053c62080c72bb1338eb08803f0ae630bc2e585cd165e35fc20788170f8220343ee83790b9215e42e28ce325de5824a008d0b0d1e0cdc1808989004217ac11d820504c257b2a00c03f081e203441c87dd01f64d54172814d06b61fb427488491ae2144426c52ef86a20d7c68580fb05c92cbeb08803f280257b42e585cd185e17242e385730af217149c386d30bd62cbc671931f085e4bbc02896092c270394a9f4b2f807e103c409888f0d564e1c1bc855b0ace4df4130961310e61facb0a8d0b06ae0ccc1af8b2eac2b00fc207880d0fba03ec172949f26a9584e2b3937d0e0a34caa00c5730af25002b08c5cb0b9a15cc2bc85e518323254af68501008235fca00d387081e17aca00545f9a164df466b4c2f8b9a172c6818c2f2b865824a2f80311ae203f4b084d718ace33b49be8d70a8bf517c64a4c418ace2f1c27c853f2b6d30be2e685cb1a06517c6428c2f2c2600c46205613a8be32142e585cd1a0630bc68580fb2c1258460a885cb0b9a15cc2bc955d024e57943cd84fd113a555c6bf4c2f8b9a15cc2b3937d19ae30bc21680fb02a24d54af256098ace31049be8c2ea8bf14042f281152a7257b42e685cb1a0615cc2bc8d7f0daa13fcaf28041270d34862b3937d19b5)))) (q (q (ReplayFast.packedGroup 6 0x50ca04561b8e962cb41ec8b1f2bba0f34199961987ce2c6aaeecb2d07b22c7c0b69556876b577459485c1232a565c7d3803f0b42103c40695dd250a19941da9617ab36420a1dad5971f4e16fc8e285c1232a350c2d0862f04460afcaf190c92a122c7c88383b52c230c6c33f803f263a1b4439f9614a10b4214b05c6a1175958263ee82e6abff4c7417382e50d561b4c36396150dca1cfaaf9cb292bdb097470855eb859a579e1f58b64abcb19fc07d82e6abc7161c3a582bf2a2a0f3c1af8333021a0c02aeec25d1cd957661f583e317b954e63a59513175e54e419b95b7879a0fb40b68ae2aaab544c5d795552a2956c63a587450b7e08443939539175d56be40692852bd156aead582a7054a3b2aad5cebf0552408aacdd5e91cd9565e024833d043155ce0f480ec8a3b03ec28e555d8bca1d2c2df932706660f340b69557048e09747148e2b0cbe547aaabcb2d07da2b12aaac3372a730f9c5ba552f91461b62a96c0572abe2032546ca8d292d5496a9282a7054a3ccaa92cf03055246caa8fc711175d545e3a5958b079a05e43268d0aaa2b1d2c15f83caaa272ebc1ec8b8caa13161c2c1835f2b32008418250e1aa120a9c14990e0aa1346cc14b90c28e5f07dc39754f3807256aaa75c5a72ab9184e2008612a9930c9ca795273a9aa49caa60d339299151ee3a5947aa6d707849b5544d83f65132983c59b260d52f62d29556a57f0cb495f54b58b56566aa4bc5a32b5d52162d69516a8c314f4a4b545f896e5182a27c323298150b60ed94b49227076c4894c238a7e308a617c5a9185d50962d39392a66b0a6c99a53fd82ce4ff22b6c55d0ad94ace3b188be853b0a749594d038292340a965c0332595502e1259596a8031904ad8538787c252f2997c1db284922c61fe88b0914307c4450485d83da2172921c76b24854c7e08a953899e70344997404b809633ca987c04727854bbe32f8b28a56b52a4126825b1c1d4ace03f860f04ed370e29384588bab17542eb87549aff1b1c1ac4d7b84d216ec1374d7584f656d26b8c08d01120b1a415c56f1056126a694c025003603ac0cf80b89a4f05bc2994d218e9e1d2c34b863c9a17185422d406380c60742681c22f06e933fe12c94a899eb07a406681d099df03ec0d24ced8b9a0892674cce9062e0cbc8984ce99f9e0c647bd4ce599ca44fc1978f8099cb0c6418b8fd899c7077c0a949138a7e4e7a488c9111226167a66fc1e703be2aea66cccd908fa119c8d24cd9a32211ac8c64cd787a60f5c5754cd58c3602642aa8458990b19142cf4c6f818a12e431a849a98d7025c295845898c302341464c5d85d20f340e2836e9847057c6114c3583b6064a611c1db03292cbe0ec942c90a30b4c16e8a1c8d070e141c18aba8bef1d8ca4945f5807a0cbc6af457387fe1dcc43684432b39156e6c995cf1a01147633f82e48a171d8c0f0944f2965138e3479592874b1a3c35e41a5807a4ad4102405b80b613f46b1805b09fa069465c80550bee30f20d2c4fd0bca30640d2805b09d2012c0378d5701fa30f401883a51a3a0544a8f87890f32049c18f8d2e874b306419f83a104c2011463481150386072469781a3030e2b1c18983a506be34220d2c05b09fa097461e405b8b4e016c63581a509c609542858cb518b6370c01b818701fa0c7c9c8450b84be169c2f28c19007e03f428544e3834a31ac02d85a70bca147460c803f01fa138c285c40f102e1e7461c850b184514760d28c6b00b657fc2d3803f01fa103c40b879d0f82317465a8c5b0a170c7c2ad44e3806a01bc2d3930d2a3d0696635850b0a02325407e81a5047a016c025851d066e138a28ec03f0b4e103c40b879d047a094428e833f0751147662d8cb5165e156a285c851034b0694020805b0b4e103c40b87c10a16577c611450b834a01042d3806f081e205c3e08055101e21e42f9820300b20b54a9f41a580b601bc2d3804b0bca142c62d8c6118320cfc130803f1846103c4068817101e1dcc3c688790349142e037850b0a3a30d22adc1870251147602a85a71b8600dc207880f10f217d42f98761102e1e3440687730d320164ace9555084654fc31a9493018a13e44558573105a11b424c450b80de01542d38dc3006e103c40788790bea17cc3b088170f1a203441c877318d603f434c855b18de30ac02c959d2a5a108ca9f8635029a053c2859493018a228c45687b110e2147434184da98df01bc2d38dc3006e103c4078879102e1e34406877300b6012c19f8261034a13e423f8c4c834b01542fa85f30ec2045434c81c303920164a9695550846053ca4988ab09f24b8c0d2857115a204745994c6b80b601bc2d384e90d3201546378dc3006e103c4068817101e1dcc3c6887918d632142fa85f30ec2312402c952d084652cc667d493195b21144514c8589d209746244c6b9b8600dc03785a7081e205c3c68c6b04be3122635c0372a3e312262ec3230409016e037805b2bfe00fc2748c490b4e103c4078879102e1e34406877300aa016412e95552bba365a02dd5ff18ba016c6358251199d31ae03785a7007e103c40b87c1199e080c93f8c5298bb016c03785a70096179460c85bf007e03f4207880d102e1f743ce878d18ba0c1c19d812918d64c0c6898d4529d633fa635c06f0096179460c803f0b4e103c40b878d008a0e8411e84f90ae6) (q (ReplayFast.packedGroup 6 0x11ec7604ecd8e9651f41f28ae28f0725bc2f285850e961d1439385c3175e1e0c388907b127a411423792991d9941ee827846108f64114aff8ecc92df16144b785bd12e658b435b951292e7405c240846708e63afc80d9621203925be2f2874b0e8a1c9c2e18baf2a261e0e812870f09ee407a34ec65f12de25cc11e85850b421d2c3a285c10b7e098410895b10e4e2dd45d786210d3a41ec83e893d0f0541f62d0865f12e625bc3a587450e4e2ebc310869d20f6589483e469da32e41e434e86a10b9a57d283dc62108ce41ec73191ab0b9a1a745e19496a0fb16843c1c6210cbe25bc4b9878308e6421472f85cd00ae0394ac247839cca41f48da80570b9a1a743c18cec88870ed42f2844321c216fc81182931fe6552e15f826ca1c3110c1da85e50b0a1d2c3a2872721c2408cad585c305263fcc6309299a0d209b2870c23d06f216142e08261042608448709299127a585ca7a82a52bb23b5478c8de705aa562aa7ad55523294a6610885c1047a1d2c94c95d90cce0b548f38e8f2b16429294cc2130b8208f48ca92991cda46cc23a95ed1e11438610882610b8208f41bc858521c20a9414995d905aa53d46308ed51e32562c6f354f5a0c6435cac58e36a1c3170411e85a1232a4a6473685cd2a96566a855d0e118c25492221c3b50bca110c85586bb29ea208e411826cabf7023405d54f58d76110c2f2826d2046161c15f8ff32bf6400c35a95e307ce53d2b16cb7507a62e32b0cd49f0d8e54be3f4952ea15742ac1da5607aac204a2855c4430bca10442e150698e96011c15f95f2888708f42c2874b0b8216fc13082130422110cad8866720d242acb0c893d2c2e581c73d8e8508d2379ab03c213042217042df8261088656c4333906921561d2c11e87450e4e5864b0b8585127a161cb16960723f23c648ee8315065a00bc0708081222e3ed493a810506a2502c99987cb02fa1e44053560780ae161cb138315065a581c2348eeb1d6e49d41a8940b0f9658be40a88b0ac0f08f42d096071e5558b65bc82dd142258ae06780ed07da07a456c5629837a071c0765627a3f248842348f42ac2f161c3a587532be6023405f80bb058205b40759616ac33168474791e700ae57b4799960781c254faaf6d5ed2be542ae3a587450e4e161caf190ab2c4a5864b1396072c5211a48fc8315065a445caf08fb4ac533d0c18a832d1dd6578475b56279d420c541968e4b2bc237eab12c585093e4d0c9638456ac0f161c2c28c612c425864b0390eb062a0cb485a95e11edd581eb0392872bd158669108315065a4494af08fc4a15748cc18a832d225e57847e650698e961d1439385870b0a1d4c85290b1211e41a449e909f08d2119476a90ab2be6023405f82c102da067cb0bc3cd28fe0d840848300abe70f3ca3e8175017d41a6af18315065a41a4af08f5aabc72de41ec8b6a8887084c2e0823d06f216848ca92991cda015c22196132365110e2c284432192578c49e91a908d23c24af6c08d01760374ac555e398c24d0caaacf092a2b11a48d44443ab36562c3e380dd01c21f4c78488a10176023c8d443b5876a110c32f8ed7048e0974a8a82a7052e3f7c15f8feeaa2b161470295150b7a5554239846108f640a4aff8ec0aaab16f42c295550d6e2dd41e98b8d2bc6208e2c3874b057e208aaaad5552a26578e7f08fe508ce24f47f155158e961d143938baf0e22384a76bc5850e961d1476b8b290e4e56ac15382970b7a405c7f7846708e6318480d893d2039110e1da874b0e8a408caf684430cce57cc14995151fe61c9c2de90310c9a117494d904288870ed481185a10e961d1422182931fe60afc7f585cd2a2a1c9c2de90311c2257a4aa5d58b250a0b54aa5558b806a557602b95e92c1a01d2a8ac3b520460b4caf344438e961d142218c638d6a1c9a49ec74b093e562c22b486f879e071c1614823879e54540b8959288870ed4811874b165a57741ec8b1f079a110c19b961888870ed48118b2d2be619942f285c320ba103438990550a0a384459690230e261c14aee874b07b22c7c1e784431d96208c07089fc90473b2c8118f55030e2b143e2c1e90345110e15f8feb0b9a250449e8ccd0b4218bc04d848b1046193443895e916424a6c33c87c52086110c43743b58e961d142e085bf0e4e318c33383b51dae091c239955d054e2ebca8987112bc64242aaec58508e611ec2308eff2bfe463276bd6111651318e3a587450b7e1c9c2e083b50cbe318c153961b175e544c12387112bc64244240955d1dad318e1da865f0e961d142df872718c60a5cb08824704ba386415f8e2eac2318ac5b24c638cbe17042c28b29175e091c12e8c6320f241f4233848120f658847674c63ab2e578ca848b8d0dca170472f85bf0b0a168431784670902585cb12870b2c4e3a9c63196111dc5589eb108e62ac4b3c2c8d59621893e4bcab0bc5851e06468caffc64d25e50ed63a587450b7e1c9c1da95ff2bd70b4caf555ffab2e17042d091951f4e00fc207880d250a585c2e091952b2e3e9c01f85a10b7e47142078813111e20343ee8d430c5e088caf19509220e19fc18d80fb2bfd0ed63a587450b7e1c9cacb85c1076a586c12396212a26578c84790b11eb655741968ed516ea11a41999517213d5886b1083b4ac4700fc33f931cac431d2c3a285bf0e4e587e16c961aac3b) (ReplayFast.packedGroup 6 0x284276bc1cb01d93b369bc8ec9a5ca490a75ec76b279e490a714d34700e9335616c8b2a98bb19342664b9985ba28822dec4c701e9110e2858b6e876b0b7451143b384ba38a2109c3b50886084c1d982a7052e16f48038fef057e0b4c6bd82a7052e3fbc15f8fdf04863b5a2dec297054e0aa42c2874b0b76452c78390c718c20afc840824305a616f410895388b7b4c9c855838518ba2cf21d9c745076a110c109874b076616f45cc83f5202216dc393951f20292e668038bad12e70e6453f45bd842616142de89730b720fd4804864d0902119c75e92f3201525ce2de821307ea40422dec74504261d2c81090070b6e1c9c3128bb107322a0a1d9c7450e9616fc2dd872707662ebc5d685bd07ea1c448c345bd8b7616fc8a5907b072e2dd41088b2887671d2c1d98625215e08445bc90c107ca2b9c9a8947c876716ec8a58625215e2ec4108838f16f1084e10985b70b7e408415389730b7e16dc81085bd205e1d2c3a28b99175e1cac35b8b752c5a3b341f28ae319aa0eca5ccc74b0e020f9c1f6951316ea2b8c0b68337079925ce10985b70b7e16f4817858512e6120476449738cc6412cb1083b388ce4102109c74b0e8a1c9c1098973054e3fb41d98baf0e2242da1d9c74b0e8a1c9c10989731fda545c388860307652e4636386dc8cc31984816846b20511986233847d207d0ece3a587450e4e170c15382dd1446033c3a5826d057e3fc41d980ed2c5207a41e78ae707ae2e421d9c2a704522e1c111864d1732158c330862f20d22e44a448a830766527c363873eaa2f3fb485bc60320b53fb615390b7175e544c3888b290e960fb4571947d057e3fb41228e12a16f0a9c31290ae92e7084c4b99020a15f0b6459649738b7225ca83bc4b7172925ce2c2897290df0b7416c89fc84271d2c3a287270b8216ec4378213042242bc15482a7052e3c1c8c990c720ee11cc8d850af8e961d14393886f0422084c85795b12a2e1c445bc90b705ba0f94511898b15cd545e33190af10de084410985bb2462189485b5275a6da15c285bcb7921820b741f28a2315ce033c0f4961701d942be2dd91c310de08448578baf2c162dd2857c5c10b7621bc130823d05ba39ac84080570b4254fc8c950778b0a585c630486f8b7617042c2886f05520a9c14b8f072326431c9938c610666545c23391a690df16ec2e085850e9621bcb0d82d9175e544c1f3907690df464c23391a70c9a4bcc2408f068f0742bc1228e9e88870ed422190b710de1e0c2dd83f5230942de2db85bf20b121be1da8443216e21bc3019058a1c3033c161486f8e961d1439385bb0422490443782d32bb121be2dd8211042609842c3874b0ea656c486082dd10de0b048708b7914460f94196831515ce3f5c89e816d03d249d41b081d0a1c30f9c1f68a112c562b640f4961701e942de3a587450e4e0ed422195eb0e961d1439383b5088642dc82e9555175e2ca4a8983ed15c651f415f90e11fd55556221874b05b2577434e9557165a0f3c389864d20aa2c8494d855320861104592554b90ca224433450e1848a384285bc74b0e8a1c9c2dd959724823f5c196961f175e544c83bcb75066656da68bd0ad048a3a72221d1c10b76408a1dac5e5076a110c32f8d17054e0a5c83b85bf200e3fbc12d82bf04d63b5a83bc443076a345c14b82a70cbe17943a587450e4e41dc81290071fde1b5412d90e116c541de32f9077042242dca9cd52b071e0e3455f552b93120e6454550b7a0ee0a5c1539351216d41de32f907704b654965b1907d873229b283bc297054e197c85b82bf20da091cb084d178cbe179468b85bf20ee401c83e826b2a4a58b45ba82bf1d9954963a586b7175e544c1f682bf28fa2b8a94cc3e7175d41f62df90770bca52a459450778b7e179412d8b2904d62eb41c282291705345e32f87450e9618bc3938baf175a345c1fa95130e220fb480a8ae32b6251f459482bf048e41da68bc65f1a2e2ca483d8b750422409436a9006a0f71a841c7914e9a2f1d7c32f825b1a2e453c368870310e229fc40081df2645110e1da84430b7e41ea221c443076a41f483d50e1857e09aa83ed0e1052641f4108929926a30afc6bd5299a17a43ac190952aa0fb4384149874b0e8a1c9c16995e704b641f415f90bca1c31d3c2c485870e9647148a686d504b642ac109821113120c3c19391071f4e0414af083011a064d42855c2d316c5110e1da844320f7408c3c1c3f52025110e2df8443042242ac6bd87450e961c9c860878307ce43823c1c74b16f20fb415f947d15b1110e3a285bf0e961c9c2e084430f0641ec83e8b2907ea0b7483a915d2b16396a870c3e515ce0afca3e50c1abc60f9c1e98b90a15747148a686d5210b26241c68a80a0fb091c12d9074a0f716fc3a284430e961c9c15f83cf2bba096c49ec25d1cb51e0ea8982d90d3b2cb41ec8b1e888747148a686d504b62caa1dac5e5076a110c34e82a7052e1e0caa58fee8f07110c1da869d054e0aa42c2874b0b82098410982110f0641ec49e96171e033c042338efea0f70a9c154907b2a4a11cc77f507babe602344b7c0bb131602fa411c1e901e91e0e14b82a7055216143c18473215658942338f0118c243023c1d0bf18c23bfa34ec65f0bca161434e896f0f0616f44b995390d6e208a761cec3205211bc7604ec38902119c761504588e6))) (q (ReplayFast.packedGroup 6 0x1d74a04568b8a82151c5d1568987320e3c53941a581fa0692b43c3ed15c15a1626585ff0cdd3fa612e8245049e3fa2936c5c10b7e47e275dd26d1d754f1e3b581df0a8e4f1c522568397865522b40d5310db159fe3b18570a8bb0e4c5d5875917262e2c5c085630dca0b8c0a0945c81e7190c079567d89ca14da9e2c24f1ea54bee97d93c4acf74d1ca02567982821e84453815504ba2e42aaed55d216d4dbe9b7856eacab1304b2a5077a0ee287ab2ac4b5142d339667296552cf2416a674cce9209e3d3c18d8ffcac07580c03a47198e321cdc36c567986360cbc80048199032250239fc6c90e7e52da707ce0f06323922b3bc2d113d559d61cc838317dd4b369668154ace7152c1f68eccace30e741a7566f870a2e42135c229073a09aab36c1150a1159ae174934aacd340bc1278e78a097412c12e82511c15599e0a08d7e8eeb01d43c38774a78b076c1ef93c4a097412c1278e8caccb0b44518566397722facb30c3e3207d597e3b593c7248559765f38beb095e2bcab2dc7632cb12bce54a8beb15e60fa49e7565983c21fbab2bc7670ae159566728f52aca70f9481f52e587da2e1a0e9c1d325ca2e8c5d5854507da4c8ca099464aca30164b27ce292a91593694a814aac971b1c1c486dc84271d9caa5857081e7162c10980f303fa180c136827104520e8ca16c4110d76170a24dc57110c6217c3f58829093650b45cb552180665482b24c76b28114a9e9538802ac871b1c0a092aeac8312d4a475261a4c23bf477884671de9460e38a871123053a0e74e8e8308de3792ae3c4671baa4bcc72955ad87ca3b32943c941250e2282ac6c0332596016496a555f8f1601d2aabc155255a1b62a63c4b31729513e9428940a85b527c5be4ec9aabe1eda631c2dd142d2c963a587450e551e4ea7d87ba81cf1e4c07349418ba656b2415c2e107991c9616e8a1282b3487479f846923e903ce0ac82132c82056443782130e4a2ca412682510c9a033c5ca80f314fe2e9c256882b15c622460f4944290571dac0f38549105503ce07981d303d229fc5718ba70a921dac257882b8ade21ac40493b907da20ac5d7486583b20fb4991472585b221bc0ac8b27272e510c0f3864d164212c43b481bf03d22b142a4856f10be21ac3f88809158a079c3b3886507f21c9476448658e9e0de41c1838d26a2571c1b990af05c20ba45969387163d1c961f290af2b8d05660ac821310ca193414882a3053e168486482bf011a420c11f82d3169e2d7405f8043095e39b47d3872500ae513a432c86f02b2033c109829105460a7c2c481e9015202bcac680af03d2033c06e85890b0e16143a5875321920afc630908328fe05b411f83cd021223240288067233e39b42e980332bd519a6b218df882b3084c0ac8251049a19a416c8ba703ce1dac415c74b0e8a1c9c39586990a722eb4a63856c8cd3084c0ac823f049a21bc16c8ba70c9a2e543b581e7175e16243348ae307da152c1fc880725c612bc2b746698c9a2e54067876b03ce2ebc0f480a9015e56345c184af0a8e15bc43187eb296e2e720acc213165205643a5874518c505663268b21164e12d40f387691282026c0fe81ed0b4218bc5968669158a555c2a5932f2c7e218401e86ed040650b43db81b502b2056c415877108362c8a334c64d164212d40f38769013616143a5862f25e618942a3856f10c22194412889109161224334840d0882179459285c302de14dc2778534ac8f00f410156458a721caaac6c75324fa51fc0e8940502d208cc01550af8e961d14ac64ec9958a42bcaab8ec9265d590e18b8e48832706cc0c95641853e0a8c1508f08ac7f152c99792fb032d21beb05886f16520b5c50f5309a6fa4c24161563da50a33b21bec37d13122ee41c48a8a86fb0df41c9837f15290df65f7837d157d58ee93491790cbe45dab1ccb4f095e2d7283ec2cd20f941ce8398e59048e385a839c25d048a41ca59eca6d07062cf26ffc259048637fab15c2cd21553aee75d962aa7f3077c9fc563780be33b2b1ac08f017558ce1688a489d9740c476584692085582e169960aa08b411481884751d951c963a5874516ba490c3b581e7100e4b8c2b785390a8e1c945b246618cc2410c818846520a958c66ff82471c1d56c603295b0ac5b011c05f562b9fe60a54765562581764d1e0699346ac3f1734af487c38f8617ca75dc2a9052e3aeaa6bc76503be535ab0dc2d1147728ec2578a42ac2f40fc5ea54998d4252642b8561185a228aaaffc1e10d8e05043b195feac1f3af45ae560b85a20b3450555ff8ae2218cafac7a10fd6229cafa555d80625572afacd7f02a60c6c36c55f38f0a01d2af1c65f23cd3f2eaf18fcaabdb174caf5d60f00e9578e33386631fad3f2e7e6865f1f9557863ac86a10db14cde3638141266d57763b181e10ae1576625793ceab8f0b6458d55b78dc621c296cd287044920663e5881925b156c61b2823aa06b56c43319034ab634164333904c9c13119c70450358cbe412a813d02708ce40d2acdc0592a7d535ea4f94d707f155561c28a74aa3f10d407a55178062381aa89d5c9112952261fc95c710094f3e0ef8ebca72f0b64531535185b22c729a3c08d05854b960f48ae0a16f4e5c2b8507b85ba2782834c1e7095a3af2820c5cd0be540fe0f38ebc9fe326241cc8a729fdb04141804fdf85ba) (q (ReplayFast.packedGroup 6 0x321698080f098df10649a94c63839603d25d1c399148a1a84abd4a2d83c259fc9b68a2c973f1d8c0f0855d2cfe40fc85b885f02fe1e02516c76314592e6e217866e909f1d644274b97822a0642427c1db109d2df61ec903e96db010c09d497982da25b617483cc92d707dc0fd837092bf4db436d484f87de213a0c9c19302a5213e2a586a12d3a4e7a411c84f11191e2601992d5259519263248c8483a703cc3c481d312d6190c5d3864314fe190c5d6876312e225d499c864d172a07845ce882317060e243178863095e59fa411c14303c21d8c067864312e225d499c874f0c22257c1cc8b75095a084c4118ae292d7190c0e980f30f1229fc3218ba70c86193483b8a1f03ba25c44ba93390e9e2eb43b1967f10c62e744af8b83071218ba4afc1432cfe218c45387a10c222dd4b4493cf02a60cb42fb48e585e20f32428cae307da2eba40cc01d004e02fa36fc38d04251a1626e8d268c974ab4671421383be084a308c39d0c2118be45386df0d32524a308c2290c21084e08e83e52775074e1098a7d01e61e24109876910a22ea45cd86c50732077c067864d1726158c3258647272e25b44b586430e961d3c31780f501e206f40df870917024bcc342868d299614dc98d81d28e1308a41bb90e105ee3182317cba90d8a0e640ef864d1726158c3258647272e25b44b586430c5e1d3c21d849b17021a1434686b3299613e41d18b731756517498d94bf2d164602342c74b0e8a18bc36f880510e60fe43938bab26361c141f686e30e122b845d18553247d126e067822904da09bc1ce8221250203b400c81bf280a0bdc1bb42c18d8e05041cc88bf2cde088c45194050fd220ac1ac42138582084c32684b514f1084e079864b0c8e241410981e72cae218c42f87671502229c2ae874b0e8a18bc363838510e240fc36c86990e0a1b7c3938ba0842703cc3258647120a079cb2b8863114e217c83d87670aba1e24079862f09362e145bf86c510e21a141c783f51fe2084c5c387258d621c7e3a587450e4d084eb2b886111361d9c312854704261b5438f46858e961d1481f86d90d321c143938b8689371d3c1148a8114f61b1424d83792d121846176837089372a04114903f0dba1794137839d12f229cc1f28a50858307843b3864d0582238ca48849b095a199c25a8c63172e2df40678b9101ea22ac45681e925c61e8c4048add26f2054c0c5924289370b04a4888e303c21d9c2ae8789047a191c325864d01e618bcb2b90b710c6217c3f5861117322e7c5c2897705ba40fc36493b10cee126c40c887101f60ec4b0487848c230784b2b8863114e0b04a48876711c650243c4823d0c8e192c32680f30c5e184406e96a709361e1481f92850d0a5964af48b908d0b07844af8b7d16fe52a42cf461183c2595c43188a70fd6211c42f876711c642dc2ae87250c22596436395ff172235fc28594930a2221c42f6963701f619f43e4888f0fc21a1435548e3873253da40cc11507ce0f4cb4d8bb1171e07a40b68557034d18465cc8725071218423bed55d172118460f087670aba2e6463187250d8e590425a81412cae596485b886310be07bc40c80570062229c414887118de125c03a8b910db219ec30888e30f0a17b42f3886c85831e2411480f30e9e1df459b8371255607e4160896311ca09a411080ec92c70bb41749339004e5012472cb992d1223923bec7890452191c325864d01e61d2c1bc88e5019e43843be84ad096a03d40788963037a5aa4630477d81ba0e741bc81e10ece08f4326862f2cae218c45389790efa2b74b298b6c92f308a4067839d03d203d4076822112f11df60f096ad028642dc3be811d15ca40fc19694928efb07844c4850b292640fc33e877cad5b2b7cb298b6e91cb07843b38789047a191c325864d01e618bc5cc8c63096a0b7481f88e5143252a633b877ca77307ec20586950b3d126e0f09491281242dc018807500a6016402b849a945b59645168b9092f310ec1364905920a241c2cf497792ee25e42cf496392c625942cf539792d625b42cf4b21833602fa3d2c2ed06e51b7e36481450e961d3c42387eb0dbd1e26321886f2d4e1934079878912ea29fc5ca8b29174e4ce42b187a517062eb43b5839503c21d2c3a2862f0d8e59e4402886310e64ee49bc85390e122ebc35787288f4b190c5ce864314fe050c3b58b29072a0784079886f2d4e25d499c864b0e961d3c3038bad0d8a2c8435982ed0d2e133ca59884b108a1e94451815504ba1b72590ca7f16520e541d4821b295124fe0f0967f2cf2218a3c4c2d9272e190c43780dd0c9a03cc3178b27164224fc3b484b50cee2c8c59581df07324f3c3bed67f10c6229c42f855d02861b147a69493216e1b7443887890b4a1c14196877cad5710bc07a56a985ee0f32abbc8452aed5a9e0fc81f721c13d360f0967f10c6211c3d086c502861444a408153083600c403a47339e9a119c7aa46df8a1e4ec426782e10d2d1b6e36f87330db5239647288e10b3d24fe49f894326715a9636286dca56b33fc95a569f8eba5a7ab51c2a7054a122ab50c7e91afd5a7e2a38568ad3b218c43088a711361b649a0c73726815a6e08e8ae52bfe2b6ab4cc3eb207d5a5e0f480bead2b1b941dc569387d60e6499153f7a7ee534ab48c8a711361c629e7c399279d1c663508718ad1f094411f8e26ad1b) (ReplayFast.packedGroup 6 0x63a969d2d300ed5ae61f688faad6f199c9595507802e541ab5ac12d03455ace8bd8f8f065a451a52ac38514a92a461c28a9092170e1448556b187062662b57c05f2b094fde2a593f6ad5b0ba4ac356a384120aeab4ed1851df612048ad569b8ed20fe2b4cc76507f15a2e8d9865f236159de02c953f22b959962348fb4acc71894a30566189be14dab2ec625274d400e7aa831b20055966b2c86670cbe3a3ab2cce8d0cc63a72b20c0d1094958fe18c8f82960712c45815577aaee52caa44c76529110336066806aac6f172ca4b563380b24b5e01992d6952b0e1454a562b80664b540ff484f8726213a5f4c6c50d8e2fa25f5d4d717d5586ea4292ca9daf06fc76b5611819a0524035560f8046007c00b822f24fa01aab04c31321f157fe8a78f87063643b2afacfbf1f9a119c7d755e78d624d8aaecd24913120e64484557b83f6167c17c93f0aacf0f4c1f283e71601318e0df8c62a8af050c109419787ca5174a2b8196aa63198c8a654f783b658faa5fcbdd07da2bb29e0c6c51769063e0ec83e528ba515c0c75277a4ee2bb41eb8bc0a4ef0f941e98afca35b0f941f38b16a0fb185422b4edb8d1e4ca260bc08b01120742502c4bd095e2812590c08b16412f9e0cc80be95e7132c9f34ab3837a46b2521c2e9269628b60e28372932f1854979494f89f2139469043d1838e0f4247dc3990a923b323bed27729a516f606885bc8e3314fc0af88c48e13102ca5f89cc8c5f15249e042c18c860b043178997157118be38c862f132e0b04b53864313a21c2238cc9970582190c38c81d28e4b007c06b94048e330b44521462f932e0b0432181d301e6306c4e889cf183a1d6499c83eb059a0e640ef8b5d07f22014401889b2636229c3ac86430e9e1c645ea861117d618bc6054709a9961c7a24dc6c5028654c436e42c18c86191c0e9874f11f6253c067899705822afc3b182cd14da126c38480f501e22a540de81e901360e1452e83e927963b3476d8ab28937190c3a587450e9e12b424d8a95070a598454596992ace2b0224dc61115160e3cb3042c1932e253c06788fb0c86191c32681d30e961d3c160962b09362fbcb3a8141145a262439280f501e206f40f4809b162a0fa492188070f52308c60b84dd25e614da392c76b0efa21ac404924307d61c946104a2d8ed60f8c921880725c61df407a81e904262c523bec1e1095a15c224dc1e10c221c244c484ad071a0f8c75e42c18936265c47d86430e9e28b430896750e9e126c47d8a2d0c2208f43b18997129e033c321864d03a61d2c3be80f501e206f40f4965d0582088c15f8be715e6535a160d347017e0b04107957a97cf088c15f82612bce535a579c2a7052642f23f7c68d020e0d323bec0dd095a1df45f3965d2bb2494c1ea8be28efb0784b3f8863114e1d8c0a087ef0efa523a516c997129e033c47d864303a603cc973907d145a0e9c57980f501e206f40f4809b26024ad456983e917fe3b345ab8edb8a724bb2579ca2d074e074c4cb864320fa03cc97381e1129e033c06e84ad15e607a4076930129ee4ad4b074af383c259fc430882510c6229c83e876315e605043f7948f127e2e4485b958b2c1e2b4c0c596a2945b074c4cb864301e64b9c24d894f11f619345168edaabcf0a9c14f82931fe549ae14b8fee9db703cc32182ed03a61d2c3a28edb2602559c9e782a7053e579c708825d20b13b6e067874f01da06fc1bb82bf169f49ac76d4a2d859a12bc5a7449b932e253c06788fb0c86191c32681d301e61d3cafa849b095a1c2407a80f106fa0e8c0f4822104e209a42f282232566597224dc64309360df41d18a2d2cc5126e323874f093557d64cb86430c9a074c07992e720fa0ea410d92b5169e2cd41f195d8a4a70bc492946858aa61a1224dc49b08761c22ad6c6b10d2d559e35887268e13033c07a80f1037e1c22a7bc1d3054e0a7c8094963a296197c8a6494f8c86074c4cb9633132e190c0e99677129e265c4b186430c9a074cb0596650712586c516494f932e23ec32181d32cee190c0e9874f2c161844b088393129d52a61c48a2c92c7265c4b1837911f6190c32681d307460b44b0d86432d321c9452549b782821b1cafa499785a6074a4b1c74f29ee23ec308837903a60b4c4a7c64303a65844326961b2cc123ee32181d301e6253c47d96a72672258cab389b705a60e144cb49b7929e23ecab394a912c603ccb5393390c8619340e982d3132e24744db84af1459559e07988fb2d4e4ce4321956703a552a61bc894f11f6258c07996a72672009c00e80cf0c860e8ca5480f52d2e03c2a54c1d30e961d1425696992952261e35c872692c703cc47d96a726720074067864303a61d3c1149567130e0dc413489632501261e114801d0c86074c0798379073a4a044c3957b8bca09b2ab3c2d313ad261e3b182d3130e270c1f186c50dba55b49214855acfe1b1442a48fb8c86074c07995672672074c32188faaacf0b4c16888f891f70b4c16888fa929f190c0e980f329ee5a9c99c82d3059a253aaaec5390a1153de321886ea8d307e40fb81fb28d152a616989d89fcb38841278fe4a8bb07641f283f8a77707dc0fa8268a76318141384823871e56b20c9c11d07ca064a375c56327fa1bac411419383aa0fe440288070f421ea40c952ad871a262283bd56707e53fc63a587450e51))))) (q (q (q (ReplayFast.packedGroup 6 0x350a418c8310ee610742168cba8beb20cc2dc85f518ea16e423d8dc08beb20cc2e085b9199637042c28ca9106e05f423b84611b6a3624a8181a11b56328c6a087110be920de41980470b8216e46658dc11952158c2ae86630546550c05c80dd098620dc3e0885d194611dc2828db4aa87023c2308d889067161465485630aba5da4bbc8d6108f611846338d4d2a063554baf8843107620e43ce87c110662254aa18d5d0b7632dcaa386630985550e65497692ef2358423d8c670b0a11846a695031aaa023cbaf8839112a5d8441d88330ac615742f2865d0b86130c0229542aa8f03742c285a1011e540c6aa9761017202f40169547051e080c0398c3aaef35da46ac977788ee3582bbac4731b715dce2b185610aba2ff2bb4d76919515dc60d080b6aed35da42398c50aed311cc2d080352ede11c423a845d2ed15dbe20793ad2ebd5da62c28db918f23634a818dacaec306846468d2da57e34b2aa3c02d008632341979546aebf19f42af856109a932a6654975f1ac932a621c8dc52ec232a42738db12ed2207441f976a883b158c2b0841caedb4eb4bb5c55f0ac203f426b57698ac210b462a94e91af95d9e3b994e8aecb016420f57638f824b2abb0d75f09fe359241ac4c3106a1eeabafc4731b8d5d7634382e4aeb7008411782fcaeb300bc03a5757809a17049405755acae516c28857538ece15baba8c7110b5618b2b2fc1e72cbd5d3e11182c8ab470264ad15575803655d27fccff9065e0c647bb4ff99e960c6c7fc57418c864aa4ba082c4ae9b50e417f4bd782ba506c5eb94ccae973f4c7da84651f895d2606b823aae8f4a6cba18456ae8b4a4caa4574381a60b1aba0c0d305195cfe2ed823aae7b1a2c3448754ae7704bc09a937aae7304b4099937aa8e70dec171924328e60ee2b77c3ed2ddd5b36104827080f75b34094407980f6000403c57378b62202c33f8ab6ae6b283416e8b62ae6707dc1654fdf9fbe2dd2a67c59b0b3a533c015573194920b445d656b58382071c05987c52d6a04cc06543bb900a20043f587f107760d62b97c43309515cb62ab872cae571d2c3a0866cae5317e42ff821ca9cb026c15c46018a7215b22fdc5fb0c02087202dc05b18ed04ae2da80fd29c90496095800502495c9e19f932aac9f016432f85a304ba593ab92c1b509315c8e1ec8acaae430f6458b5709982630742a28b0e8beb16cc2fa52bf8b564afaa5ac0372969599e2da97089db70cec76d55b9867256e23d2c6cb0f4918463658610ac430e24b334c2f806630ba342c6f50d09494e37b9252ab671854b1044938ac6124a417c563105d15ce2e58572aad307ccab44f258eb256ca77ac47b08c23bd2231cf2508c611cc23d84611e1d5c7eb8f972108e611ec77857219dee12048aa571fa2f2457423a8efcae3b11848a956e18c2a114a231d6e108c611d48ee56e19e321174795417b812a0f04086817aac735b8499c4097812e14b40bd53858b6200fc9c286ac90a758e425d8852ae37132c0785719872e2aeab8bc2e90c7d552e3b3954b0add5c562d4805904095c4e531839916554be62dd92e6a14b429497c8e8ead1f40fc59356318b6609027f4cfe92d1e58c29ffcd9f0b6a01049ff570dae1a0e9ab88c5b120b558ae127962aae1f0d3cb86c35f06995c2e73f845d08e63a12b84c5ad0b4e4162b83c45d08e6410ab82c5a90b5e16d48fa509f88ba427a81ed04d08ce40f2b81c0352639562e125958aa5ab19f433f8e448483090496a55838036560ab80c67d0d555bfe5a383d715a55bf656883d716895bee32292f12c814b5602b820580664b5410256f9807e4c72b7bc03d1be55bd62d78204ade716b4989509580b2015c84a49878e8a1d2c4c356f184221adc2e14ebb9d76074aa01c1db28055bae0fa820f00555556471955515012bd677e846322dd295652a8af4abc35bac57183d515f92fb63628b7e94ab0e6452a46838d062fb41cc8a929217242caf056ef82be14fc61a55ad8e961d3cad6490b8732242ab76c6c706ad5ba6b748afb07aa2b82b75c3e907ae2e32b74c3e907ae2e2ab73c03102a546968d2847108be46328d2d1a508ba4642b72c1e703be076452d56e3adc60f641f68afaadc72fdc1eb8b12adc309ec178863e95eb2bd41c18a5eadbf09ec15a56dd895e26e2b6dc2bf04d15b660838696a5774cbc95d941aadaf033ca254bfb87a62feab6ac27b28f95ac6404924297db1a0c5f6566182e65982b57c5d32d5d591625d8c04abc35ac448f4affabc20f641f68afeabc32c641eb8bfaa54f0f9c953945ca9331d2c3a29644a9175784a6d52758ec65262793c76324ea17da1ddc1b3077518be0f2862e916b3c9ca4588b5090611fc8ee556d8d4255b4522462f813e18bab69c02f2abd4a9e2a692a6aadb55b436d55e1aada57829b5c15f26d5518e0729462ada304dc0d556cf8c4a534a3bec77d283545168a1914d08ce4512b66c79d11015b2e10483a2ad93023415a4197823a065a4fbc3d907da27dab63c4b318015b16333866324814d069a095e0acff0794b3f56c39f0e43b418b900681cf039c2b755e78e96579c857863cad8304145b648558ec62152b5fd55916d95af6b5e838d071e27b2b5ec9890732278ab5dc74b0e9e28b61748a2d079928ce363838529112796519839913c928ce4f683831465084e08e82130366) (q (ReplayFast.packedGroup 6 0x2a040a28a5f0a960fb41ab80db155212dc99788610dda4d8461143578a960edc16393d304e62f5c550414586ba27b416b8a6f05a22a04561814506ba27b455d80db155212dc16b8a6f05a22a0416e8abf19be2b0c3ae85470ade1814435880906ae2624bbb94db04520de41374357841209b415e82b4828b337c55d875d076e247c16482c727a6088c114822b04e62a8454b83d906ae262410496a3016a49cc25e8547155e04b42b7965f028a1b2443183790fd652841a2435d9166297c0f480cf06ba12b407a435d9166297c5618abb0a8e20ac1ae862b2dae2a02415c3b707d60f6454093eb15410d764598a5f1576337c5619461156a05bc06781e90aca074409e83b70592088c163875d0ade4e9c43187370dc21b943f58aa104f62a041668a6f04522a5c415835c916753944598abea9cb2b0c1f68abb0a960edc06782c704e61d741698a8127d65dec55086630ef922ce5798ac307da2aec2a583b7019e0b1c139875d14de0b3454093eb2ef62a84a0d87f70fe21ea44598b2f08f6534aa39c27329c942bea1c8304876f0edc55d43b9a15e58e21dbc3b9158651cc1db43b98c862afca4c8643157e0ee416c8a6e8773190c55f864d155212d416083b914be5dec870932f10d6202443086ed0a96076c11483ed26465ddcbba820905655dee139827b25762a821dcc2c10c862afc3268aa9096a1d9c3a596d51542337c16e82d928e60f64372856f13da29bcb2f885f10c221ac05983790fe2226c40496a326622624bbb830f166e09cc1dc43b78582190c55f8abb076e297c16e96d713d90ede3268aa90c862afc25a876703b615bc42f886b0fe220241db549985ba27b21dbc2c10c862afc3a7898713120b641f2969b24de29bc1bc8229166e0dc4139827b05c22a840ae83b6a8e72aeca4c854715850d5e55d822304522a5c17183d319be1dac937947307f21cdc40287eb06ad5de610496deaeef26245dd94daaedf08a41d454f18cfa03f4a78550b8976079ca85975310c21bb4bb75775813602cc52a8c23965e308c5508d7515695dbe06788a917760b4c540820928962954b6f8aa12d46026c597550b977614e42a4950b14aa05bc09b976983d2069abb0d675157d583602c82450ba601d4b068226ab5315d4ad447b182821ec2b31c4bb2cc55d765538ab909622a92553c4af154d5d3e0e283ccad9f14ec2208524a8b31b2c1ba837705da0ea2292c56f28b21492124c24904961b72472c6f711c918be25e862e8eb71d6cb675691ad223d0c78d84731e695cce23c84771e315c4607f975cad235a4423a848124655a468fc847b23d15936b2681d0999311cc66455fd83fa3fe488c83171f6d56562d685a70b624902ac4c5a72e2154a623a8481209936fe1ca8abe9b7716342c286069b3716442c486068b17164c2c586069b0f07e4b994331871e0f9c35083309ab70bac1b74d118e960f32325c7650286192cb524cfd8c7a19b2664c40d116e11d42388f3a98e7077c0f189e8807300e46648d8b18e611ec6dd4cc99b0e36ec23080399b3610d46ad8039199210ec60c803f18ee01542d383fd081e2034aa3805b1b7e3444a948d872b9e33f46508dbaaa8f1d4c0e7974e9a7f07c403f87708f130384b274039807231dc2d495fd2b2a1e243338d9a989b12ec5c94789807257f463b95471a7e159c2668c4d01ba56243c44039807210e46ad55478072356caa385a9087231daaa3c64f0072356c69f95472b2a31dc21b8d9b189a00ccac482030f7e1e2c0728074ab2b34fc02a85f311021f049658c4caa8f093c6264039807215942b392ff1b0e54a62338dba80733134aa38dbf0b6631cc1279589007234fc10195290f7d551eaa38c72ab13159c02b80592b11551e6dd848109fa356a6d4c17d025134fe14f8d3e9a2319fc33e8d112b8636a2aa1c4bb2ea552f63af838f26462014b488802a82b19f426d5413808e02e296cd2d904ed4fce2d48257259650d4aca4ec99d92080a9f0ca6d15a6047459a53158a96076c9d24dcd83d202cc0d44bcb9ba637a418c8dcc82e705dc0b944c3898613f427c8bca9b131c6ca09969899531bd42cf84510a6931d69ac8aee97fb05e437e83cc832f0e340cb4bcb97962ff2606ca09097e2d725fed7751ab12f2e238977682e705cc0154aab83d24c524dfd41507f120d625184a50e962f2a418c17927e5130e4188835098632a42b1855f0ac2157425689c118122ff44df8aab0e96192426e8d890a6e071c2524aab8ac215746068aab0ac62ff44188835095a1f340e08c748deb1bd437c859e9b6b16cc389832b2e0120c64188835095a5dcca3b8433085a36d42388d5c98eb15842ae84ad073231d407293e1147d4abe06884a890635dcc2568ca9106a20c429394771b1310b42198c4f1aba36ac6a0c035199716c4bb74c758e7a06c40dc8735255d30a63128d60906b12b42f288350cba15842ae866f181520de023808f017120d641a85630ac21574256842d28ee2ff241acd611952169441a976f006a314241ac4711b5a13946dc483386564ffa418c55f0ac2157460445f5864e52f2261c8330b82168465485f5106e19742b1855d106a30a40728831098520d632e8251054620d463a8201065630da63ac7b70ee610742168c3e906b158c2ae80e5106a4b2a41bc5c10ac61574666866718a2039441a8c2f0656) (ReplayFast.packedGroup 6 0x1c6ebcf89150dc60fac38d4641af3e04543ae93671292245446e86e303ca12f49d2939f10c2226c38b8641034e07041ec94211219252608a93670eba101c20481e1273e218c43588a7101225242568965038e05b42528a3d07325a64a4997e292cb12b49b384070812069c0e084a5147a0e64a4997e092931d740f0939f10d62024430889b022a5e7c4a481a712ca07044e5932d07b250844d449498eba07849cf886111365e7c0b689492fb925960f081a703820e64b4c8f2707b250844cf494983c210142048cd90c8305b4bcf864107b22682320c1570eba1c1c0b681c70c4a5b3c32083d9134d190632083d913391496bcf81150eba166c2c480270b2e164400e8407120a25a40f086e3273e218444d81ab0e2e189405d897519e607a44b281a7088212bc0ab852487e313e41f881371292151c7d14edbaa6626f24a4c3eb1db65e7c34c8307129206ac204840b0a8e3f447e08f511efe0ac434392831ed53b6e1838edb07d6151c7a8c4051f624ffc7a849498eba166c2c48597080a1644204890512d20784371853d273e3ec44a48fc087e314041f84fa1a62a4e940f0890087e31d74203840908160fc47ce8f9b1f423e8c2a5854512024fa429781e102ae071c370874b095624c4249892e87e31d7434c840508125f94bd78fb11f820fc4480893303c21b8c9cf894990c2226c233871687e310247e084051f621d7434c81db07e24e7c4318861114e226c23387170e6e1b8c4e589690db225241cd8914929310147d883071292224c1048f50afcb1024205883107b20fb449657e387b2267abf0c8f3096e26b2befc0d109555f7638b86e50dc62682bedc6352e235e944d9554b896a18d4aa552f588824bd2996c6e30ebe1c6a44fc1c90ea91aa62d8867f2e221f9444f86a8a50703fc1d682e725064cb2becc16d079152c60f685af0c1a52c410357d793aa15044e44bc5818a5e944bf435786ae2f12be0c9872f815f564c393ccafa7098c11d574f85d20dc41b787492e9d5f46bb3880caf9f16d410157cd8b6254fabe5c7490e4d5f26257897ea40b101c2049204af8f101c20497a0a40b131cb2051fb880a101c20491fb2392119c90257af8a8a5ebc49d57c58aa25eb2be1c0cf0b3600a42c4801d27d609ecb6f8987058618fc10f97c184520c02bdfc1e90996506255acab5155d5ef604d8a96af771d3c16257b982fa1562bdbc14313815ed691591e32f67119c90757afaf5e2752bd8c9d113ae3c9c4e157af8a7e273228acde31bc214546ee57ad8812102cad34545af5a15142a589c8af5b24d429e8932af57027c54b57a98eda515421d938aaf4f04dc284578184125e02bd2c64d080e102406d84aaaf4707140df81a68c83101c204864109555e8632084a2af3f05bc9f4481f81b6207abced5cd25720434951579b8d8a0e64a598cad0db1559eb8997209d9749e49db4ec39d863b2a1abc3ed06ad2f161ab956717894eb69d684daaf3345ec827831d23695e5e7d39023065e4712bcad79506562ababcad7951eae0c547a2579586260cb4802579397822f741ec965e8efb0f843be579185d20ea2a4cc4c90cdd4e9e2a581db274d3fe67fc9498af1f05041c49494af1b59cc4f855418b6a5502bc5c86f2f130b0424b54e98c8653a2bc3ca1105ae2c6ab1cd7872c715c1616c9704ac7358e4515578785b20b744ff578596920f645b3578385ae292abc0c27b056527ae4f58a6caeff0d041d4577d8e821a5ab90cb27158a59cc5964afdae422bf41f68bf8ae430f5cb9054c7a98e287abbdd02920625dde22e9042a05311cc2309028ae6b4edc83e9734aa4f1614a935775825a0d328b4c46722d15cd694d82c4ae6309fc15a49eb85ae27aab82c9df05ba29b2b33d7052cce40c42d1902ead932f5425e8a2aabc75b2433395e2ad93479433191f4ad172d8c1c98b34ac730b5c59a4a49ae6a0b6416b8a4897335cc41698b98abfb4edc94d558da4965a2a676c74b0589002e14b860f19da002c13b556f891a4a6aa9ec47308c2476aa9bc5270ab14006b3085589ea73d4c189900090832104173543d8b2a50f2a91cd71017554362598b4caa1719fc17354e98eda19caa72cd71017d536e1c28a00a59b5b2415d417f82fe03e40944c6f875a55bc13c48938b6a54f2373caef26f914860a192cd2985125e06782c88193034432084c90f99031e220815f1126029429087390dce1ba424381910912134c24c84970b5a00fc06380c918dd52863b6938aa71f4e3c0925499abfa40caa30c4c7255d50f613f933aa6c35434a74535f8876443a574cae9090211ec887843b15d2120488a848108f62ba4887842f22161e2471f47d18fa21f6416f4789805e1e2266fc6170a521162611d5a315de1152049c09309421152574c43515d12f5e2d5867d2a465c02574c47b090613dc8954ab586320cac1978f74955f2abc18b832922112abe7d483111f092aa611482c892db1bf44b64aa1828254dcb104a9782ba0f840ca48b3870650f2415c2572b190ede16c82dd141d0d7628181a686af559c5744145876e0d5c0a28abf05a62a049f5882b26be0d72415c145157e0d5c1698a81076e033c16482d914de08a455d950b0976597c2a4835dadae297a1abc14529322afa171c2e321d905161ab8a6f028a515426582d713d90d5ea15814595862aec1ae89ed05a2))) (q (ReplayFast.packedGroup 6 0x5c4441687ff09621104b9293d4835f004c0518935026e2744bed89d513a61d6448c840508165e7c28489c90d3227040d786e30d8a21cc4538640835f15842af89bc8147004c05189d481f30314b8840a380260fb43af81d90a9a05f448c89d307320fe440388030f52226c05184471345028e2028409081620c42ac89c919b25192009c4050812102c1f8841b002605f407c80a3106215642848115035e5ae44e540a381f2106c009854b0eba076c9cf886111361bb442f87f102fa0fb4b3988fb13521b9454b938726e63e8459f80a32991111e1f0925d152d0d661f09370836b23140a189c4835f152c3ae81db273e218437696ee81f3106c00983f10a961d740ed939f10c21bb40be84050812102c07c88dd2f56027c4868831122a15640af8b970a1103e607c8163a40a243a07cc54b0eba076c9cf88611136217c42687f10812102c97a8915106224341f0941b0eb609cc9e4891c8027106c3ae83f10b3616242cb84050b22102c0098901026e142429c8553122a1b8cbd2890f095e11042b4885f105221349fe93d5121a06d40d793db123a03e446e93b5120a0fac9ef40f98eba15a4430882524f60b5c48397791205004e20d83f1080a102c0098939026e142429c8553139627140f0875d273e217c41486e3028603e439d97a5137212bcb6784412e4903e63ae939f10c6211c28784d101f204febd289b881f31d749cf885f109a20a443187eb0dc60c1c2cd85890b2e164425796cf08824ff40da815713524f6c4eb80f9099623f4168897727120b84174899912160d6207cc405081248547df96f923a9004e0f0841b0eba0fc42ae8405080e102420580130f3e1e8442288632bba4e7c25685390a1204dc2928545106220d4496892f29b2123ca6189308027078420d875d07e20c1c1fd8405080e102420581630732121409b85090a72154c9cf886310be229c42680130d821b0c36288d5137a03e436d869f027e52540a980310a3e1e543cc877310da204c223840f29ce471a28fc129257a05849d540f98d8a235436186c10e6e07843ae939f10c2226c42f884d07f61b4438b85a30c4204fc436949510ee525a009c1e10eba4e7c43188a7108e101420486dd01f2001c00981ef03e6235c46a81432bae530ca4a81290f2a1e643b988132b3a22c4220910d21120d7c8a940f98eba07849cf8863114e1b6434f869b0dba217c426884707f615cc39c85c7027e52540a980310b0252cc4de93ab0a3e03e42238681a75e04a22c0c0310b8e03f495e87950ee620e443684d90c6e5674a61413f87f606cc0a1813f137a4eac9ea84d9088e16022b9c75d03c24e7c43188a70db2217c42392e30aba15cc469868102aa050c46748d383c21d749cf885f0aba575c467d5b7137915cea59857313791a0601892e301fa4af43ca8839282a15ce3718874890b07843ae83fb080a101c20588cf0a4a24c40a1949502a6045401885090a724e7c431885f108e229c41494c329661a0436c86dd0b96016407e869f257a17943ca843d0ee620e44368771095a21a4a0a844f2b9218dc24c4163921607843ae8405081612142848539273e218c45381632f1e05540a18990890b045409b8153028224aa0b1c1e10eba0c1c3f58163090a0504b25949f02a6092c02b8031257a58f43ca44858eba058c340884703c20c1c1fd8405081624ac46981370a1214e49cf8861104a236c07e803102521e543cc879b0ee620e4409889d09b2530c2fb96a50b96509434f959d17ae15cc25784848d031a0434d86d891b7575c4c841638fd6211c0f083072966058c0a981411321058e0f0875d0aba101420581150062142429c939f10be21ac46d80f902521e543ee8163137a059c4c886c72c42542c36c416387f6102420588310aa624b4467892b02c65754a4f48db909a14e4018840908164eac4de88310aa624b4292892b29b21b74b1087b1293e171c07d805304960894094879b0f95106e1f8892113b607843b189490a724e7c431885f0f42211c45388db1276154c4e6899b12421c240f089db138e52cc269841b07325b9ca4a499b927604dc3848763060e059c4d589c7296626844cd82e906920de41ce94952d4a09744aa49a18e121d8c0f083892f1e592c38d8153133b00c42d28d5e91b7102420588db02be05744e688311355236e49081e113b61d8c4a48539273e218c45388470f42217c1f8899d022e046c20dc9210e12276c3b181e111b615741fd89c729865e944dd839908361e04a4a96a5018a572412e95f2933b07843b18539273e218437688630f421c240a98c3506f20e6c1c48955133613ec1a7834904120ba44be83df13552526490870913b607841f884050816142408a8137127625244b4c8630f4225961cc81528e13050c4e343f18d320fc449089db03c21d8c38484f92f3e27344b2853b273d259643188a707321c6a384c3f113b6248434c893b09f21c224a4c76303c215249cf47098ec607841cc87090e3717dc4e34709915622b4971880912260fe438483d713550fc634c83f109f2079c38d8949120214941cc8f249293102420583ed2ce6152c7d083990dc21b8c29789148e371024205893907da152c7d086e10dc614bc4e5464187321b62292c6c512610fc61f8869909f2151c320852526f25e7c3ae886110d6226c404871b03c20facb49932d1395) (q (ReplayFast.packedGroup 6 0x50c28780c90d8a1c04202840708161d8c0f0805d01ba4814061839902aa054c08a85090a7215b44318847114e52cca6186d90dba134402c85e50b4a146c21e86ab095a22743c5825d1e99030e0f08763028615843cf87a1108a218ca5994c30ada57744898519125e12443d6406da72a15b202ec48f0a1e032400981e10ec6050c02e811500da0e6485b406d818601b446f40c383c21d8c0a18969122501760f087630d72050c2b084050816142429c856d10c6211ca61816700ba1c6425684070812030c24884a5097a23c20b3c8630fd6217c46f81670f020314bd2892e82cf055c0b3892d269659ac1709621125501760f084050d72102c28485390ada218c42394b309a613443b181430e32078420286b90816142429c856d10c6211ca6187010a3e232c1cc805d03c2050c36283fb07e23c9c42a811b0b4a146ca8986aa8a3f07842b68863108e530c02e8701018a0e6479388550a3716943eb8868891f050c28780c900265f14494848f130623a44c28763178a1c62247c0c90a1e0074014813b12521b140a181d50a362614285876311a2004c38083fb240a25fcaec83f1091e3c9c42a811b022e154433e85a513061aaca8987188a1f0324009811f12125764287851b930a146c25e88e88a3712b44c2840708125904be4450f8026047c2ab8985091f050c202840b0ec6078479390b70d3259b208fc557080a102c35c97a68193004c18395d9019224643b1811f2f5a245429d81630ad2218c45385f70d321cb20b1c4bd095e058c46e411f8192004c29c85571202208c48c40c982860e4c18386c500261d940ef94570a1e0f4c28b8863023e03241d4848f0a36249c16c8936891f0f8c247851f28de25d416c8942891f0c1c2c4801d043e0f4c1f1859b00520c0c4b08945249e0b5c280848e8193004cbd480c88a4b10ec338451f8eda4bda28dc76d25ee24b228bc3930f42229c0a9832d0db1143e0ef87650726101420583f92bf220144038115114e4b8c36c86990a12047e29c855726f224d2064c1df0eca0e4c00980c9095a145c08f83f9207e20144db8992823f1d941c9945703be050c18386c507a6147c08f8ce32d021e7c18a96a0823f050c1c9832d0626524c9528d7e8193047c3b2839328ae077c0a183070d8a15840098405080e10f42f2864b29125a94958811507c60f4c18988a30fd2588428f80c90a1e13e428d450f81ca143c9028ab32ed224dc49a84b5125d143e11492ab0a1e237a28fc59b00520c044959471131d047e3b2839303be050c18386c50746145c28d869909f2524ca999557115622b408f88491012530c1fc832906a2101420380c9087a039413282672c1a3f9c2388fe08a371d941c994570026101420580c90a3614242ab8937097624d228dc1df0eca050c1c983070052007408a813b2bf2192c1f183d30cce25d4a3789a68a2f12b4064450f834e055c0b6878112c2037c247d36711d503261a887650726515c0ef81430d8a158400984090a1e08a4247979b292654ccaab8f271156228c08f89352fb6212443880c90aae530c16e89c92c1a146c28b909c891f077c3b2859b0b12165c202859108161a6424789350aae142408a95f907c60f4c9cb946f1345123e0ef87650726123a287c1df0eca0e4c4e897b1091f42dc19693ce87e31014205876303c25a040a986990f421424431860080db12b426084b700da24da1c8c1d503ba237a009c391091e25f4009898d13b624841c987090b36162435e8029080a102c3b283f103be24ec2878509022a57e41e989ab02da373447f82dd05ae27644aa86432daa09ec9c48749058a0c04928940e8a1f077c1c987090a722754766856d10c61e844538153065a1c6a247c013072226344ed892107261c242cd85890d7a1014205876503be0f8c1fc95f9100e045497185090a724de44ea448587ce0e3c921441bafa222c21c8c485249212142cd858900261af41c8891f0ebe106a1c8c4850b36162400986bd0eb21a841f3848f0d8a524c5d18390891f166c2c485970b2224441f386a10eb210142058ba307e2077c39b85251b12032429c8509022a150476d448580262424009898911a20e644c29673090a24a443192e301921e8442388a713061b8c29e89810aba1d641fd86c5028617dcaeb94b32d4a21d4a4a869f0d361602242d3790a7a59cc4c180c91251106e522880725c60fc449c80c913a6272c29e937887e300a4202801d081605f40c9813b2ab90e464568809248624620d7c391073626220b0c0cf1551028e174834480db5f1c49740138026028c49a806d139203262a9979e80db028c0098935026e27544e989190a2606bc4e897d707e224d448c840900da03244d9844102c202cc0b2d6290f8905864ea859b0b12165c2c88409272e18ac1f591a880db077c34c85132fae0e642af89d52f6e236418383fb11ee03e420d82d7129a08241a6967105c2264cb108aa10fda05840b287a30ffe05540a9803100da558428f44478b3600a410482b3069a59c418283c1078651b220dc8f70b3616242cb859105a24e5a1f8c3990dc6157c20d87590db2228c452887111361c5c314862103be106c36c88ab10925edc46c83072aae5a0401889c107f652cc28884d309a2173c34041af8026274c20d89d50eb2193c0d7853907e1106e36289c087e31b8c2af97db10ea) (ReplayFast.packedGroup 6 0x1c93940cb800e032a468c0072981233e00394a4919b001c97048cb800e4ce2464c0072899231600393f08c7b001c31e48af800e2322455c00726751cbe003872e843b001c10e48a5800e49f2015c0070055167e003859e90eb4a6c61196e12e8521a60a1964890930afc15b8eba906b11bc2409088905b03ec33f95688d37076c34d46818ec61a02411c54125e918de2568cc88c431d9431b459d8b3a188240cc0412f9d1f5e3218aa88f5f16d4ac447ad83ce31ca3d1c1471ab5130e2618c968f17130c6a847818986311239fc4c31b391ce62618d988e37130c67347198986348a38bc4c319811c262618da08dd7130c6ca46e98986369236dc4c31ad51b4600383d126f51b0eb3a8bea8d830e1cb3c46bd8ebe4a9a34fc1db26dd039e0f280e68d371d749fb437f86fe26da340c389127d1906206970a8c7f5bec95746378732515a0cbc1df032d189e3af8ba283270e340c946238ac21cfa309c1f10c25188636593068c03095cb8a43838706535a2e7c7652cdd166e57793088b2f2ba4772459181a21f322c4c14317a1123eaee8389091e218a171c3d306f60b8a2b9c4c31a6d1516302826c896f11ac73b44b58d721cb21e8c59107a25a9c25a8545096e162447c43d187a207dc0fc96a7258223e42b982d311c115ce0fa81f905690f462c883d105ba0eac0fa81f90b12165c15a85728b2f53543a79469132a40fc1c1891a87a30b740fd81f703f2535496082c30e960f444d245458a8a07dc0fc92c1136916462c489cf2d4e0b7447a458983ee07e496044b58a8a162425a88f48b13151426084b9136116067fe900d061a3d3a25ac4b511dd15ce4b883d5134915a6372854108824f922a2c0db0c9a361a29fd26b204514868df901f0632440a28fc31b1fed14660fd81f90c7d143e0ea92dd270d0ee600383b889a757f487044d1800e4f64057816a89231d8c5c8448f8d8e05043d087eb114e054cb1086d9022a52ba223c64d20f9106eb528cad298510660d0840b811e4fb2204c0590ba60914ac24407852e5612202c03f2b950fee0e081c7034d0fc696a8e4d0d0e3a521c8d2270d0e44c20dacf03235e06247cf4167ae0a27aa0b1c5b1081d04fe11d9376823f5aec9f54117841209a2063c75d273d0176379936280531b1c1c286d8804f589c79691df08de3c6a009ccd92352465423291bc800f001c01488fd123e004cbe289cb0b3616242cb8591018e009c0b1897713a61dacbd289b9018a51bc02e8938818f001c09f8007005223f406289d3096e001c48f80132f8a272c3b5903f2bb2047c4e2936b127100a600389d3018e00a481f8117115d00a6003802913ae166c2c485970b22009c0b193b512ed00a600389d3018e247c0f080130b3600a42c485970b220b4c4bb82d912a6045c75e816304f64fac31f97c121c1058e003801313524d6c1e9811f1311045e009890b2bb208a407cc987092d032620c84d326a5031e0038407081212b4b2096dc80bb057c29f81b4804f001c00983e307d2262408f8938803b078485b4007803a1d8c00380132f8a166c2c48597080a16442038911137a009c4e180c7087a366c25d823d2bba218441297a5135a18d4220945f080a12ec20497a5135a11048ea846323f639fc04d805900ba188ca9f40c7af8a26f425695dd10be213429d97a5138626b426693fd133e5f0c169896680bb14ec24484412f4a26b2013c01d0b2e164400385890b3624440f080132f8a26f43b180270a72155c9cf893110c6217c0af88a71052017425684cb098a23cc4d680c508825b3c39c849880bb07843b18405080e5f1c21e89ad0bca181425796cf128e1cdc1cd86dc804f5f144de8409004e5f1ca5c89ac804f10142038409098a10ec4d6853b088247f48ec8e810836486200ec9c1000f004cbe284070812032428780071212245448080f91052213448c853f03b6017443086ed104a00744c38163004e5f7c4874027919a166c2c4859707f6164406393fd120a4fac486401d9202237404f88dd2f8a2454480859b0b12009c2cb8591003a2ffc05c83e9120a0f5c16b890d2f02240a07cc0132f8a245442f891900bb1d8c48940078a1e004cbe284050816050c24786b9000e24cc0ea805d0f3e217c07c8509022a259207cd7c50a7215b44e4405d80265f14287800712660324422805d2f4a26ba02ed4b32f8a272438084af07321d8c0ea8143216e3c9c42a8117282a169441c88952e01001e003805d0192004c1cc81430d8a1584380876503be0554aab852125621e7c3d085a5108a52cc2689701112a172c1fd97a511b221b437488730c6e26ca003c05d01921b142b080130e020fec07c879f0f46211445594b32986134402c816701ba0e643b286d90dba09742d285cb0a361aac44a889d112e1e2c43c80752a92001c31a886d0dd221d20b3c84529661344a6186c50e021d941cc86d90dba09742d286ab112e21e4aa482dd11ed03e602e8013091e050c287856102ce0e4435c859b0b12009c2cb84050b220074205839919c604542848539126a23dc05c815f01f201cc3d7894d0dda53341f48447272d059e02e8013091e1ae40a1850f0d8a166c2c48597080a1644204840b130e0e643b28ce3022a142429c8935240a26cc22080c313a25f6c37589a327d64e5c40c80a50c4e3caa061c4cb28a90176009848f0d72)))) (q (q (ReplayFast.packedGroup 6 0x251607d80fd128a119c6d7498185624c9a4bfc0fd102e1e74bdc812892d3092c0c38ac692cf21e4a4b494f8cfa32823d9c94d08be00e427c87b2928f0cfca6e4931a6d20dda47ecd2f191e31a46b194b51aad1f462d889308f67117c01c8565038607240d187470e9a54423c7c01b187a4c7462b4525839e1d4c16485bb0ea61d1c2929368844f09743e841ef8aca30cc99e8c48809710ec661401b92da006c0258cd31a8e0ca44b88caa8097012c00d8cb5065e25c4645404b80360cac19689711901006e4a3845f0072012c00d84ef2b86345200dc04b128e117c01c801b1a2a16fc61981ef18ee016c11385031a11089e12580550f1d07be4b38947060e099c995821f1a12011462f84811a25006e0258967060e1d340e485650ace07bc1e7822704ce16ec995821f0032006c02283032b9a165463f8d6708b611a46c9422783de012c183822701361ecc15c97568f67306401b8c7712da36cc6808c571ace100c07e81f100fe24ec9de88b0844f1d340e481ef079e012c113855b88be13dc01c422798ee01544b3830712da36cc63f8d0118ae359c2018045116223f46e4880d19ee4a14650824b044e19dc1a882fe83df1ecc025894f18ee30642ad81ee8f1f54b4458455baa8e016a0f7c98104e6156c63f8c57030e00dc0408db301fa100c4b38307127625a41308cf703de0a943c74969a65611a46b3494f9302573c0258967060e099c995896d004d1ece4bf804b92ce25342b28969267a253c60c832d009631944c08cf903e21eca4c0c967060e1d4c0e782b1264e25d613082c88f6715944b3894d12d24cf44a78c19065a012c6328d3b01fa19f42018c770b4a01544ba87b5187200c449d8015010e362c69a404b8aca259c4a68969267a253c60c832d1a7603f433e840318ee169402a8037009633e40f8807f12ea1ecc3bf893b187125d63078d44809715944b3894d12d24cf44a78c19006e0cb469d80fd0cfa100c63b85a500aa0c1cae78d35010225d46978c410096351461c81ef00ae56424bac56512ce25344b4933d129e306419695cf12e925a64a38d07065a321a4a7c3070b76259c133821f002e253c022894d265625844b4832d1a7630e46978c651a66100c07e85b100b2103c4068d451a7e33e4ae7846f1a6925d62348d3492d30c1c2dd896704ce087c022894d2656323c62c8481194d259e4b483070ea6073c4b68d2b1a320cac1968cb3191230644b382c8928f251c189831112d20c544b68cab19a625d498f4947928e0c6c4bfc96d1a8d251e170894692fb093caa04977802e2f7a4bacd2b053a334a4b8c45f09f600e24a3c9691a32322c4b88947196a0a7460c49718a02322a4b4c379039a1d444b4837324dd25a64b8896912ea16ec1838753039e25dc131821b043e006c9e995cc92ef07341bc875112ed25c61bc8751039a25c4111897786ea49ba4b8c969060e25d44b883270642322c4b38cda92e325a44ba830719ee259c4b88caa92eb25a460c832712da25c618f8d4692d325a44b6c45f09f200e24b4c96919a60c8465a4969864a0c746a3493186364e0203bc25f006201dc08c893092cb34ac4b28caa92cf16ec131945292cb054462b496192c200fc01a8c2692c3323c0188c3c929f159c4a749558bb65f4a4a9c2452c25253e2ec8428928f251c6a383111a29253614e931e929300fc9c7494786320cac68349438cfa19fc4a18cc4928b1594686933d1b05250eae18cb092670c6cb9b41e783ce1b1447d493180ae01ba497c1430039166621d8c7688bf24bc2cc893308ca24c42cc845f127f10ec6a9493188721666497859908ca11ac49884351ac5166663b85990ace24fc6a784710b4e360426680dd18860974ac5959b00dd24fe21a89308b331d4c3a385990cd924ee02b805900dd24e6add887e8b3324e42b385650b32114c499c4391266363a49cc5670aca1664229846508d61d4c3a389311ac610dc3364937802e556a49ac67d0cfe355cae18d088b331d1c49789310b3224cc6c784651ac524ce23e846b1a9d24c6498847708d63602498cd8f08be368a2ccc5850b32165421b88f4925f15942b392ff125e24c423b848318d924c64978c7b08f210d46d1492f925e358c2418c68925f11f423f8c7a925b09541298e8287270e4cab6492b8eda19c2494c3ed07b2295a135c26b0452184410782110f46232c003492787b23b32490d003065e58fa35ec38f0d42189435e491f8a8e597a48ec76d11be19c214ec5bb0539246e33f85ab0e22183c35588950f9e1f74637491984ce4b7a48ac32702a253c226cc0fd09b1244e2a38541179d24461978f7283af154c22c406783ae1534bd5406380ce018a487c17912d924360b69768921723a4395451f8a3e409206cc0d90055242625d9652920f02bc3e249058506563c2cf47d180b20394714954c853b099c98c4295852a1f4414e4903aa761082480c0fd09b5164e2c985db0bb201ac01548ff81162f9a47ec33304c2542410f48fb871e522a003c007289123e6003943c91ef001c65446f5800e1bd247ac00719f905ce003817291e7001cb9d416b800e05aa478c0072d6917ee00385fa91df001cb9c48eb800e4fd2474c0072e51238600396ea91bf001caf342f5800e0bd246ec0072c1d236e003957a8c93001c32448d9800e253a46bc0071a41235600394ca91a7) (q (ReplayFast.packedGroup 6 0x138e1918317229a138c88349af8296016a4d6c4cb133126ae8a7832f1f0d26a6253937c934746944d149a78d660d3a4d2c42f23150bee17d859e934746bc23291a2934351dc429499f8aa2568a4cdc5a910ff5524b17887e9333011c05d4995808e57ea4c9c5230b3d264614982a71fe5263e0188656931b09742d3961e930b015c2e6955093071bdc1e6497f864e40924bac55b017525c6082802a927724eca7e496d8e861d3c338496983161c5457849658212052a4b0c323064e413a4a6d675152a5d824a2c7150e2648ca22dd2ed08b5250e37a8534927f4ae449dd3d126790c2e49d832306163dea49dcf8f062e43ca49ac333057505d60ba88fd82e200aa26dc4db180523b60a381128a3f2ad428f8f48850f0a1c0ba941f058d233612782511d3d1c163ac87370e0a1b5a3fcd14d2b7a471436a83070672441c33f87f92e0646523fcc7f909fe3e9a3fcc8cd238a169496f823d0ff2453413090831cda015c2e6963d10ee23b421a91b291db179492585f2919b5d5cade833f229a1fe47d348c780ca018402d4645838e4bf49318645095107be3ee81ef0a39202e15895c489b319f426c41199f4e39b48cf81190f1a205c3fc942523291fe6736880b0ff20c9c27e91c490171e5c3c38439085a47048cf811984be04623fcc03102a2139c09380fd23711ed6bcb88928f6712c4626478f8b624e4a3aac31b0a391d4e405932502c51d4606d94008e9b1b941f093148e8f0cbc9ff472f88ae115430b85328ceb03ac1024063a4e2537a00dc01b00c5175600d974c8b33006c33a4567803659322b2c01b215d156e00d8c168a47006cb9e44db803633d2249c01b0ba9117e00d9438855b006ca3f420580362332085c01b0215074600d943a839f006c46341ad803606b20e1c01b269d03be00d872e80ef006c94a406f80361d5202dc01b03a1015600d81990ce9012e15880452bf6131c9be4039ac8a51e200dc05b00aa006c2ad8cb88037016c02a8c2b0096316c0378c77086632f402c897119020ff4017801b08be00e40e781c30ace13e42728cd3198a16c44a1816301fa4e34b7c880d102e204c69f814f10721e744478caf09b2136c95e97012b9e10ec0af86e30eb232fc66180ef0102124c07188ed0ee101be4b88c81081a00bc102405580aa01dc03740858cfa5c0a037c45f007201bc27d8c9480df012c02d801b08be00e42b284f909ee13946348d631ace4c4c6ab82ad126a03f43de94f3111e1fe202ac45f0072015427b8c3c8097012c22f803909ee30f402d8c2b00ab006c61c80550f7e0a7c6cf405580822054a55404b8e8e117c01c84f700b6006c0258c7700aa354c0378cc280ab016c3a38599009631dc49d805508be00e427b801b12e2258464a820503da16a461780850f6e1efc3e088390802117c01c84f909ca359c6ab893501fa136c3da844f0efd081600d845f0072159465c85a709f213944588cd3198a205c409894301fa1e7444786ab0a4604a2025c04b08be00e427b893f0b6a25c400d874d040a10ec64c875100e6224a3a8c01b08be00e49c68d9709de570c6d387d11a1d1d362198059087635b2102c01b0b6a093c10245999b16117c01c84f700b6310c6a78cbf1b021664042c5b5003624ec12b820501ba02123a3cd8b08be00e427b805b00361d1c6218d4f197e16d43a68c7700aa24ec12b8c2f040a1ee425f951a8e9b1d1c6c58c4300b632fc00d84331ad20164072962b053e34d23a3c4ad08be00e427b805b0ea61d1c2b3874d0ce610f49be8fe904da214a3a6c45f007213dc02d843308ba30f465c8d4b00b2006c07296012c5502162da801b0ace015412b8c2f0f7221e404245258f7221e4aa441ef86a20e9a0e6c5870c0d01de00d824f112501be12b889280b7016c22f84e50071016e02d806f1a4a117c01c8565003625b402d806f1a5619f427b8d1d0b6213ec4b081631026223c355870112fe3222037c52508be00e427b81ef00de25b40e68c771832097c03b8a6f0f1a1b5440b88b11acd0736037805b0ea607343a387510b7610ec33888a926d20dd22fac39713d9149622f803909f613dc4b084e503de25b402d801b02a2259460c8c8f193a10cc2d8867d1926016498e839b2a7e10ec0728c9883df25b462b801b08be00e427b84e509f6258461e8c49184e16c407e867d26aa0e643c7406f80de098cb02406f92da006c22f803918ee306403786d509ee1394292406f983225b43a6820908be00e40f78151150201bc6a383e907d6297c2ab8ac280df016c60c81ef02a200c463b823d0b4a4d24a1f806e83df31dc02a896d047a006c62b85a503de30cc33f95f70cbe314a0f7cc7712da315c2d28055183208f417081ef0cfa17d494688968e9b117c01c84e509ee25b402d801b039a1d444c48bbb06ea098c63b8c190daa149662b8d671b6603f4a7541c991ca167a02dc05b039e1d4c4ba405b91fa1d343d98525183231dc4a6801b0386072419f972700b6068c6348d2f12d230f247ec74d0f66253422f803909ee139447e8d668e9b1ecc2928c1918ee253422f80390e9a1d1c02284f7128e25846b18d2f0e4e359c2d187110036117c01c85650ab205f42728d5f1aad1ece2928c1918ee006c22f80390e9a1d1c2b28567007e1ecc02289470e4e139497f855902fa25140948799102622c462984671885) (ReplayFast.packedGroup 6 0x375c00681eb0432238404a89ae8433598480080771e0a086475347f985521fe408c842b29e9272602589bb001a08a413089c19382268a4e3c287138e23824d1c9a3054e0a9477e49c782e225ba4e1c0f32a451fe673687f9238127064a682d513c926ee147800d009626c602289b093473bbc154914c8a7f156437a967c823304648e0421ba34a268c8c7404b851e0034025821b01e2131c5a78503a53610d4271d4f506bb0aa4780421b819e0f44022821b01d626ec130822904560b046b893cd017e138c0b5805b12ca140cbab835d0691140e114822b019e0f4402280bf02d6016c4b281a704c22704114822b019e0f4402280bf02d6016c4b2817d045a09844b795c51776393c8a1914f21da3e1c167c0350ea5086e02282c11316539210cc15114b1012e006828f009616ec131843b1909012e147800d0a7e033c15282a70526012c76f8f3f2c5203b46f381e904ba0b3c96f82a11e3200d410c83f51df9086614785030432086c1cf80190b0a0d7c9a5828c8a070a3cacb8eb725be3c64199833f1dd63d0c1f48752859f033c147800d054e14fc02580ed03d258a42658261045a08a415382a51dfa2eec153800d054a0a4c76f896f059d012e06783d1008a03ac4dd826104560b046b893cd017e00ac271816b00b604240d3804b0a060d24bab49bb808a033c98085830b0a03cc6b893cd017e0a3414f80650559012e0758045019e0f44130822904560b046b893cd005602fc02584e302d2069c02d8965137627066308585044213e41a449bb87a2011405f822b005605a4114822d04c208f406e896f044216845dd89b99cb626deb3b91668a7f03c4147898b0a7e26b616093cc92df0a240e4453f851e0034022949c859f0a3c16995e083930f4410881c8853f08ec0b588a500b50a460a081e528c6527a0e7c1c1034d0036148828f039e190c6b8829f26ee2664167843b0522073c3218d71053e5cd4006853f054e405c4db901c8a7f40c4bbb904c859f073c14f92c10c9e00343378fe9138e0a9c8188e111fd619d482c429f839e0a44147829f008e190c6b889ad12dd0a7e29f82bd059e10ec006829f13710b360cf819b00b50a7e4dd81cf0c8619c43b6853f057a0b3c30282911ae2003414782a71c224134072896f015e0b3414f49bb839e190c338876d0a7e0af41678605001a26e44c8c2cd054114fe00689910a7d0b3e148828f039e190c6b8866f099602ec02189c1005a599c327800d27660b3c15390311c22416412e842f207649fca1242cf9c0a408412e89c6839f0a4414782cf268e073c02380bb017e033c4dd42cf8522003414782cf01ba033c0e780471386381481182971fde023405f81e901ea138c21b842b1382408480c80312c9d270e1488047019e00341478293054e3fcc04680bf137707a4a8f41cf859e00340e79023202e0a5c7f789bb098e4a6c4e149bb9376073e16780dd001a0a9c70882d3139210ec1539031006a599c82c825d2ca2073a271c0eb09c527261698291054e00341498ff3011a40c470882cf019e0a3c07a904d03d202fc021845d08e2270482190550c364a6c978950328ee144c8288433206200d4b339059081e0974406880f107221e448085790be51ed62199476859f1ed421a87b508760b3a4e2c04313610b3eb33828f05221ed400689c505aa0b3c18095fb005a271c153903120b210bc81d8939927255224e3d6671c0a408c80b9021085e40642e580592a9221dc2338773203655bc21049c5acce0a3c14887b5001a0c04afd802d138a0a9c708903120b20974217959b207527167029023202e4084b2790192a0a270e233901a938300347aa82a71e91073e217903a816f02340e780b68f6b0a4414787b5008e26c24dec2c11ae11ed61478291017a00344dd8293054e41347f9903108ba11c482187b520a926ee00689b9a03a408c2399016936f117480d49b592c23d3a4d8c2c12a450c0657784cc85475c341d442a187d20fac56b429f87d6283a148d5ab001b0f44147829f05220a8c1508f09219200344d880cf0602420c164823f01e6232c06782c90e960234a02908301ba26d48ca8047086e2acc07a8e6d079a23940f4868f2bde4714bcb9630936b023484180dd008239b402b80750f0a5cd494291a9128211748cf843123650c064d880cf001a0a8c14f829121920a84784808d051e26d48ca8047086e0c024dac43b23660afc067972f08ba4a6c8d449b1801a0a8c14f829121920a84784828f087646cc4d88995232926c622e8471017a46a48de87b58c36154c978400d851e0034bc487b4931b0b0416447b585460a7c006908323820a4486482a11e120a3c4ca91951cda19d64c682d52b1500364d882a3053e0a4486482bd05423c24046828f001a465421a804706035a5c07a400d9cda0af48e0825106020032271c0430ce90c06075808d09c602bc18086758cea23fc46343019f4e1ed44da830706460c5c8a6910706be1a3c17f830102120ab2271c0bf2b06010c7d387b509c626d606e86012d56467a006ce6d057a4704128808d23662acc07a81e908ba11c405f9583235246f4021934319be3e9c3da83cd0d1e224c00683072b2645324d9d76f074526c6151829f051e0a847848291219226548ca82bd2382094405e9575039e3e9c3da889309c70c1c27141cf811a073c0ce80650409))) (q (ReplayFast.packedGroup 6 0x326609681330055325e54183ed14a132561f383e515cd324e8d98f030902463a647d14b200e095c7274bed83b252245198bec991713fc27e970e991311cc23d8efe990f2de4b398ad8990b0e5c1ca8a8099032b945198ada98ff1004a584c7b8b4a261263bce5f228605447cc4c739cbe092c83c4c6d82e614c2634c3e307d62bc2567c53b0a922b3a268c3d109a2069a62bc54718ad314e37e8c5298cb395c8bf8257201d317e3ae93a898b71faca194c5996aa150c5684c578a9a2b425efc38b17bd314eb3e853480c749c40314c4d9cde397c6f896231c791f0e12585cd0f86502a624c58d085131161ba979106ed310e2308f28987b22941d349858496261248ac031122930e684f908e986b190473d4c3388e611848c64c2fa116119c84d4b0187d22c02615c45708c5309e1e8802a983319fc8274c178c3201ba57acef515e9300e780846f24bd2fae532838f14dd2f9e4c48b33279e2992031c06317bf0e5c4c44bd78bae1b3a580c3d507d62c025e8c92914c12f3e291845f069926d6aa780788197032cab94961936a25841928fce978b0504a7f949e9747519c95449ed93da2f525cbc2d106ed2e4608e8988969f18742cf4ac3968a1b945b04ab78b764c02554c7610db92a862d885b52de6417254ac5bb286d23fe02188fe8257054409548419fb648fc91c92211082450252cc1310055295e3a48a56908303ec6db86871081295e30e82d093db2ae408e8b0e93d753f428449db8eda19b24ecc55b017d275e291932893ab2c34b8449d381d603a402d49d1a02a3fd418d8f46939f02bc14f49cb8ab213944184221a02608847ca49c9a90649824e1d58316d92706a2d94b293470d9c0374991822600aa472c7eb0df72624547949f1779166e2cd843c8ceb0114a72451d8b965a0a281c0452bf5138eb328fc485ab3aa475b84671d590b4636686cb0b3d0a36146859506090a9e25d82a6859f185c03742a7897a28ea149c2890b3d088618b90f6843316146304119ad6e596a079c5852601028655b8128812300d42d39650809704648a6400d801a0a3c04892df00964c9c95080a080970034048828f044216ec025821901e64b7cb0585f925824aa40e58293134622a41fa945926b2138a149c28f00960884048800d043203ccb05930b00924aa40e381c10346006496f833f03de2644b9a84e284430244147800d04324b7c05040f387a2033c16480f31196030400c94052c52239210cc091001a0a3c0229301009603cc16480cf13850246110829301220864006828f054e16eca1b816505a10a9e10c804b04dd0886025821905260a3c0068d7b04410a9609680ca85270a4c006820f0122012c14782c107a20a94096800685270034107804b051e0b3cb124219801a0a3c13382a72eae0284147800d054e5d5c133804b008a0884079829304310a9e025828f05820a9c16242a995665da2153c28f0582003419e820f0122012c14982a587a20b24003829783825232149c4972bf5028602582a51392028428182a9238219d48ca421980960a4c10c89cb0df619d4863829723810a4e14982a720c643a471b867521ad0246025800d051e0b541338605059e147404882d193460b44b5e4091851e0b0416480d7058a024400688e10f4627024e6c43b01e1272e73682971c5d1bee85f8297232907261e786fb03910b5616782d5051e0034bab804b276e14745a7929b054a138a4e4ce6d0552375a4ddd29b08c5147602292da8a073c1c33a8efe854b0a9c1528de71e7e3b5433a8f1885ab012c137828f0582003419f833d041e08f402582cf276e0b1494f82d50a06012c006833d059e083c14782c1058a4a7c16481cb038e0ccc1e880070226139c025828f05820b2406b93b7087a10a42c6974708c50b5615382a51e7e3d0c76a8de71d6e1694af480570062587c3e582d52abd0b3e14782c10096125a10cd05f052e420a050cecf0552420a025c00d051e012c05085bb04c64dd495092df2602582c10c82cf0a3a2d3a167c17d001a098c14785bb0182012401692a1060e4dd41a8930125be0cfc19982cf06ba0aa47d39195238a1d4c8834219801a02842dd828f04c64c045a792df25424dd4025960b0432147621d947b25a21d0c516934308c5086600680a104c6012cb05828f0b760304024802d25420c1c9ba835126024b7c19f833303de26441ae82a91f4e46548e28219220d0d767538eff1e163b8c10cc51d26ca058a0f7c3d10eda23a439340a1939226ec0258b4f03de582c33784c525360ea44d196bd07ea02841ae41ef93762d3c4e4804b03de582c33784c52536268c006828f25be0fd427141ef860e26ec006828f139208640be9291067e0ccc006828f25be0b3c0f782a91f4e46548e29107006e1d4a167c2a7054a379c78c8f431d6e0b3c77549c99376003411482611346012c16889e4843308644dd804b051e582c5a7866f138e13144c8929b13920d76006828f25be0d724e4c00d051e4b7c1549515232907be7838dd71dfe3a9c7858ee3116207bc40649c78eda26be160866c843326ec114800d04c2268c10c8bba86bb0d7478448df84522eea3fcc3d10eda237c3364219851e26ec5a7800d045a08ac15e89c7268609844d189c90cde0fd43fc800d137609844d1822d04562d3c15e89c7051e4d0c4e4938b0eda0fd43a082290096) (q (ReplayFast.packedGroup 6 0xfc6f746a78d5a15d43534ec58b764da275ece5b22ce45748c480592f99296609c8a589d770cac8a349ab9356401a742c10906053a0e25f84bb14513a0632484a2977f2efc1ec8bd89cff11d48ca4e17ad5a23f41e448b78e2a53ea31bc8b70c6e385a714c4bf2d8d385eb9991f108f63c526e6c27f05a136fe6df902c9b9332848714bc7897612c45e34c1998323ff26dfd1f30632444a28fd7950a3d36de69790209b2b41146ca4db39b663c540c58ea89b6706340c38fb09b5f12ecb714da782e614da6d2c2b121c1368e46281090699295e3a78a569b430b041634d9d858253926cdc03f272136663a78496972b12bc5ca4d97821200aa271c6b9069d0b5616a84e308de12047d64d8f801a363a084c10d0212016a6cad02b2a523b126c9c747240d363e1289540859f185416742f985f20dda606cc0d097a12ec5054beb97aa12bc5e44bdf97be2fac6c5c399255920d641a8ed09b1346bc79781871f91361ea3b89ba9b072ff4ad14d81a5360ae26bfcecb28ed35b69b484969a9709fc6a54d6baa4a0e5c6df4d69a5364f326b3d47725352cee5a08927167507362c781cc9ac70f645a24d5b94d20f645384d57903e1332140c1f9022253f4140802a8d372b4c5b28b5d0d362d1a6a9c6490951354646582c89a9f51ac4694c4585d20f343a48c449583152c5604d4b846a167a6a3c2d111d534de452836e9a671d3c1bb4d2f9a5e0ca41888f809a5f441418b8fa49a5720e4ab8495380ae254a135c39d04d5246e18a891a9a470034b154c9587c632523a9c03f0ea500a63b28028877314641dc48f98eca5e6a003d4d5000d23462c288f891570f4446846f787a222aa16fc00d05bd0bc637b82f08a070ac42814d2183b64ba2143c0d3050d34361e8859e9a131d84a534b9f87322e7a204c00d081106be0d7968a92d7092cb0f42f583f60bd2467c96b119d33ce0068c3899b7521c2a48547072a2b5a642c32906563e5a61ccc852e2530d661a847322d130d68b7845d22f10bee0b882fa969f04dc9f64af399b634324b0d5b526790a0ea7e828327711fbe1e88b4e8d1b2584a6844cb8d1e1a321c5cd2107ce0fb457542f786560c547ff413f827e0e341c58a6a827f2a241ca8b328187132c4b692c50bf25a14559947b15e6030c17b813f2e3602c40558c2f07520f449e48d090c8651ac46982b10fde167a617c37312d6229246dcd2f1a5514d629b84ed0a691fbe3f786972efe23b22ecd56b0c5913262648d331872091461a44c99cfe42941228c2e85ef04fc17b8cf301865264264896d1a4634dc68480690bb2236cb8d4d3786ea06fc2de4d2386be4eda17bc4cb027e07ecb8d80c305ee0bac46280b101562294691896d04660dd217bc0c32e364b1409f81fb01622bcc2fc85ff043e34dc17b859f1a8b0a0c15a4d3b9caa093c8064cdb99b611c423b915c9a6f030c09f971b015607ec05888a51a46132c4b6837515e64b142ff821f156651ec05995ef25720ad494d82bf0a6e24ac2ac83a50872142269acad50732293a699d02908c2093c11f8e1e91b717fc46d4d2f872a5c62695cb5f073229aa692d00d2a824552691c0c306be4dda690cb1307ca2f6268ec7591b1123ae4b588ea9a334b0c3164cdba2f2455423e917499b34544b57906e81872bcc06188a909964b149bb8ab3027e4ed4b8d93c928f6190c684927919e65d1c2ed82b12d4e02cc66c9685087233044a18d0d161a5b8c66d9007049e393a68ac46722d5344e8a6914708e6450a17dc3d105f60f3a687ce55048a41c2686d18122b211cc8ba42f185e20f2a684c13f04fe4f22683c17113a534068a5825d1c9d101e02b85cd080d33f672884811cb533de21a926091e323c4a254cf599ee33d266bd29b05652bee57d8cd707ca2efa57dccd715f533e6b14934a99ef0fb41eb8b4a99eb5c8c56b4ce782e22312671c6e5137f1d7c4df4cdb96c22b441f6801299b32bcc1d342fb85060bec1e649eb93d60d32669d29b05692d3e31e8b4e999333146ee84671bcd331624084691d09330e08588c4998359f42ac4cbf849e414a2fdc3e71659074e2fd806e827f132c00681d3027d2de6b449084827f4ddc09f800d16f25554114971296f34b1409f800d099618145bc4cbd94fa0e645d44cb9acb62e1a64ecc9d0705321e64a8c86996b08a41d14b7993165c820e9c1d312552b6656c8b78996732cc53e4b8f97620f645c7469b87c21a6a659ca832ce62942657c3e7297929e653e8a7714f1321e6438b7299032e8470182451fb92fb63b6872a8d1b1a340894ba1847e093c1268e16827f030c09f464b8bfe167a22dc45b0b3d04fe265813e8c8302a4057802a827f4b1421c813e88872dcc4c4844314e504fea3d92c50bf217fc11e80f1156e2acc09f96a72792262c325853f0cc2093c1c0cc351cfe19041c0464ba6865aa49ac438188c239ca09fc4cb047a0e04a7485f901e22acc63184db027d0e0665797bf2dca00341c0937704464b142f28bed192e32b45d092b30d8a192c56d818b28392fb67668c8117da152c5d84cafaf7e00346538cae99630fb481f4381872a0e0453a4caf801a29f45d48b810706088c9bb4a79995229e4b2f4cad95ca0fb45d84cab87ae559256cc3ed15b129e62578a789953151c5414a7795060f6453b4ca7ad0e2eaa64ec3d917152e8656f83ed1741) (ReplayFast.packedGroup 6 0x46fa70bcd71058e0fec05c4ccf804a044c26f84588a2327d42a48a2884730bc470b82390b3d0a0646582eb000d08c63628143199e14420dac28104624ee20c6c18d03694a0e28f9638a4ff0edcbc18b649db73b6c79a50338456234a077c12f01dd2fdeac9858f2b311ebe5fb87af206616948174447a76e111a06cc0d9097612f452544a981aa12a293ecf99065e465a902c27d1e29111e9028446a4f7070416451a5a34a0d5a939c6c7278149c6104826ca1533a5c12290a8982b39f418c8e3e8037067400d45438a863052853ce91048a429a11fc245047e382a0c6c18b031a3aba935c4a90c8a073a931c8ef20fd416e97382c49c270c1c1d148cd919a416c12e8e129e2b1b441614e2b848e097471549eb93d64f448b44ec784ba0944706448f83c2123a087c10f1e2a03847634f159cee4ffc7064ec79d8e3ce46c78f14a4bf006410f525d8ec61b62927c25d04a2381a924d5af116126a64d4843ca40b4a6c96343b9877250ba5f2caef2b46207a3e2c035007e37aa065d62901961f1257bcbe507ae2bda8fdc2dd17a947ce02788d29aaf10bc6ab51f183f20af4115827d1b2d477e05680b5005547664d99190a34b010c5b695ef02060f228d1cb6d2d7e040408189d2a32309b41d4457d8afa4b2a565c3d31595460e1b383a289632bf467a83b705b627da153c2a7096145b6114826c95f745b457d51738aae06aa8b7d5b9266604041bb4b97aa4e2e5c1d1507f838e07040d142f984c25eec17c40cb825e04d40654e29a0fe39a48c8958b237536be16286f705861d3c3a586d1020a5b62551c6d1058d0be637b82c303960be436843efab6a561c22c43dd87de0f7251dd02127fe464a51cc3d307ce2a8a1eec3dd159512c67148a39096228ea523cdaf15f9036652384bf1839035606a80d8a2db12ec93b45658212159262ccacf18b13afe75f95411dfd45a6ae0834c97df1d142f14be9a9760e9a364cbe917de1b24608516186520cac7db51598cfa4d828a9c69328f9431e8c7954120390f1602d83c51d0942de4528376a15f061c79c4bf78f5e16cc2d491f692630b444984bf387a62fca5dfcbbf07ce0f4c5fb50a5950e0f645474d639ac62d82290c91317b10bde0b78530821f0bdc2904097821e025a82bc825091525861a6850912c227aa17bc2f720ae0c4489d4e839d065b22234c4690902487252fc39714bd219e4338e7b09063762829c25304be414a84fc98916e62da4a548a72a1372cc41eb8ac69c3b55242f985cd1c39314eada929b02f2314a653d09b194d427650e809f15c13ca679484671e2d426e1f583e916253efe7df9148a0df114416850639c9e03847775051a0a20c9c1878f74a0a33ea418691088c5718ac3555025807e00d46f8421d843a1c9a76dc0e11d213b560e88ed48c330fa430c49158daa169448a45f58bea3b6a530c3e716c117ee83185fb1635266e8c191890e26460248ecbab07aa2fda30cc3eb14c10f0e50783d914050dc61e186188543463c8d184672365086e150821b04de22a4a62940c850b120473b421b8c0a266c15083d117be22a42fc85ff087610cc48e947b12da0dd41b881cb05da500431e859f043626ec15c421b97be22a41b882e906ea052480c8285119e01145d082b5208a33d494d821a93374094137899aa04b0a84795c60519e5266e67982a1854241bc96042a18542030c4cd850325813c962d1896a933719bc21784c520e6003496096670c9e4a6c828899b1ca23c062338e529337266c8ad900922a23af6812954899b306849f6499b88ce45b48b0899b20153206504978d141d0a8621d82a1018610cc64091551caa45e48a3803515e63c047c785ad09f21394207917b22e6204c44792be990332040728e5108e6396a640c28f15e6193c27c8c8108e63cac75e4c819e4a3362150c43b05425c7a60bcc1718c10a86302843b28f62adc64085ff0bf2003468986710eda0a8459683e707b22c6c58f925328fa4d645e84671858219c2844ccfd1ba90a560708294a10b0c6c877507594420e644f042a185425c82831c3eb07c62ce2801d063071a400a7f9cff320e341c423f8481230141c677e847d1df141beb8f9261098a4a6a7b9d2591dfe46542419190862b0c541968f72a0c726241cc8a88a0070e3c55d4ef7865a3bda68ad063200611f468a401b825e066400d802aa0c745748c0846522dd417e26f8d26a0a3459c8c2915d1cb6266c80949dd83ca076c4ee504589f613e41a75043808a58d2814c6af0d6a167a812d7631101406605a80ad11d5400e8ac846b22a53ffe0f5855b01713fce8ae915909063bc22fac3950be93fbe57f839b12513f9e0728d229fbb190c6a74fd1850a02e27dfd14308fa45327d0c3472a6a0d3a30ec12d01dd0a1604782850c393d4612682591c153d3602293a09a3316b468c840e9e033c04b8f81a115e53cb632180069e57396c12290749e4b3944122906e9e032f44205971e940b2814a868a089def1c446af4ef589063bda3c9c79304052f4661a915d2e3a4552494c92917a20f5c55146ffa6b207449a146198c321bfa771d54122850b8e58e8b1b05c62c7a6ffd66b163d0b2ea6d8a0c85170a2c1654ba199022e846ff4edf8926167a76dc9df0732283276ad4310b3d3b461f583d515453b3e168837099f7123467d4ecb8b4e16b48c246ad806a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e453c949103ba0d545d48b8b17020e0c1ec891c86ab15ac43187eb06aa178c5c3463d8876138414b826d04461fe41ce823d0f5e131425680e706f2003497e87ef253627ac272863d02fa0c1c16a8ec327fe4c540708ec08fdf2584974863d8a72131425685591966314c31e909d1d7d18f665393572cb62bdc2f1c92716f5138621d8297098a039c27084fb09d60cd409b8131027202f42e183d1298a5cac34b88b525363212270c3a708760a5c2e1842f098a12b4073837907a20d34b8782ed06c60ba431e85e30b3e06b47f4800d14f22c9c595869d279d0a5e0738297008a140c05d835d81124eca14bc43b0ff20ccc19e84c5095a039c1bc829706a20e741ae929b27161384b68925509ca3314006869d2519138694d88b5001a1394662956686bb5cac3fc8307001a0f2c9d989cf2ace4c64270902524b20d7429c909c852f10ec19e83a704c2083c14b95fd25810a5e14b84e511690a5eb9587f90a123cb4954829720011c1673f8f088a3b4c7c8c944e185ae27da073c4e10c0a5caca62864300de1d5c073448b87fe14721dfc893081e2034407883910f255247fd9571206d039e27086052e564d8c33784c524e208241ce828f05760ad496687ef169e09cc94d89eb09ca039c05a819f23e1039e29c82e101361814337842f095a5cac1ce823d0c9e0de460f95590ab2272c660802d060a144c0ab86770f5e0c1c0738a3b036e224c46c8e04836f405c8c6918b232a172c63f40e7adca0c1c57f89292dc627dc247967f15ee218c42f8861114e1fc441280e70916215438283bf17c1039e0db80e689172364245871123da474c793936091b3224c458880f10f25524813903a89c323d42ff85f909c20f441d387ef05da0ad413f859e8fdf0aec9668b4f0699138647a843b0bfe17e421987510666085414e83a70fde142427082b1162113861e8933309c2167a3f7c96d28f60f4427288d90d2e167c99982b11fa21fbc2a992fea66709fc15c524fa35e48b4915912b1236437247ac66f085e23d24c8d24f2cd123d61e889910576170c9668b4f069a5c341d382ed11ea2fbc854c8d10b3d264619994c513222e8c1d34e25a15209741238e2493230ccc10a972b298a0e9c4c8869709c313847ee499186ca0ccc19e8215042e0f4431e89911a96385c15c5319a63239f412e91f6a6334ccc12e91152632464a999ce7b1c7e397c996c91b1c614c96725847d1c8d4c7e8fb91152633435448d91f4896f39ec25b8e729fff11f42338fc093230f4427289911a960ae2662ccc505aa009caca931893230f447ff819f0336156c4638990998b0b540139319007e103c40687dd0eaa331412e84691dd133166628dd2a6334c5412e8f1723d6464ca5a91f4a62b39ec739846f1bb125d605e819f12e94c2611493b698d30fa46345307935209b2654cca914f94276766909ca5fb284c51092fd13c14c065e2801d17014bf6b2d8a1c9d833c4c0d28ec0a5eb1cbc298528d801a2cb448f8b26a2a74eccba482c4a1df16944b54f51802e00842544ee3a2be0c648774e97a2a6166a706ce0d1d360c6472349138a4a080a290c9130a4134ee7a88d3a997f32fc74b4c8f87a62d2a62bc43704e12fbe3a18bee97a70bac7ee4b13991e3b8a489c9130a762f4a530ca611665293662b8a4d15ad2c36735824521012c2e27781128a87150c5868b130a822c2a6a7c4fd0879335e9798cd6983f4a341b48ffe91fb0f24ac388fc836f06dca404b118c86385a099c133025a3f7245ccb111632152460f48279a9e4bd46a5471d89161c7441388b895d7151c2a68aea949b15245b04a41949a290297bc55902e614fa97ac4e111d94ba683f93b29bd7094412e8deaa5c351dc15352dda5363fb4a3b52db80ca001a96acdf11f4a095c7a452c7940a431a829d6e3097a27da12ad0531d2e095470652c5884a354a598cb3107b22ce2931d48714b5417e9008e8b20924fcc9144407848a101a26dc4db126d002e123800a9aa351d425549cf87a2498a2a1c5490a8525c61e88d5084d70f44135491b8536246a4b7c55320bd0a2e069828a91a30f44468490583f625c2064c4030191240e0f489ce853f07dc14f482d87fe240a203c65f080d13460f484d0839325bc0e44055837a015228cc519120918ce18d882c8c6318c4319886c9d033a0425282f301a94b0e2fe859e876b0ed45d752b9895657bc92651538bfa10f42f0826c8953109c25444b9a98e595450e84b917251a564ee85708223044434a8c84835305ac0d44c87990e454c6344d89803257c20c6c18d1b11454e1f48c869fdb10cc1384b43925e2d0a17ec1051fda454c17e52ad838e2372955c00d2aa94a9e16082c4a54b287416e8ba6a53f13349ae49dd83c22772948c00d16f112fe25f84bb097a287a25fca1d097e2e9a80ac2711e8f45b41d14ebb801a3f7a4c6c2291319321636888cb058d26aea3582330e9e23aa4bfc8c7047512ae2559291135625fc7a449ab86420c7c7ab44ab9356321480a832d1e8d0f7675d979906420c9480e43db87ba2d2c1ed8ad6886310c4255505ba6d2416a5d0d2b526d22e8275dd7991d76403294ad00727fe450a771cee3200d4a46191831d064a3ea2946d50712ca3ffa828d0512bfd46fe08482fc8a8715342a149f793ee28dc1eb89fa949b27ec4f786211499407e7d1901f065e) (ReplayFast.packedGroup 6 0x10b4714405580ee0f4404a804301d203ac8d1805500b602a445283a280ef0a94132978900ee0a9413280950156318c1e88a5908660332152c09506c201dc19e83d100860a940f480bf011a13fc74b42a58086318c07a82a513b10d8603b8095008602ac938813100d20bd627f843c80ef10ec04a80e901d60cf41ce826d00ee23fc463856680ef09b407480eb00ee0f4411588c48507362406180dd09f610e421992f50e5e15ac2a18360812b02544e6809504ca5e2404a8265172a0a0c04a84a704ce0ad413295fd074610e413385fd0c0609946318ab3016202cc1e880c3086614fc0669641128615ac17a854306ae407a141c09504ce09941ce8b95056a17f4301834d050602cc21c843b1566125c223874b0a6e156428442f5856a0f446a282f51306167a2d0c767175915ae2b584c92f69129e21d809488bf49f480b409588be45b41d184a7012a117c39684f71d2e154427b95a3260d129e5f0809508be0e741bc80c304da03c4559898b044608b43b785a1094e1bfc3ec800d10911bfe57b8bd8894f129c577864d261e170c37f4af781861f6600682968b4303c404d826d0456262c06781fb073a08f406188c505de0bcc45585a10b8610343ec96e315fe2bf44948a470ed6123caee8af710c2151c31290568fb30ad414783070fb210b46b347d981ba563416f87d90f720804588901c97c3117c1a64af989ee10f2382c539035502565f08af90e0a117c1a680eb01d20b041ce845f04da08ac9e6809512ca274a5f0c70515f203ac074845f04da07dc1158da2909332cc6568ca72cb64b9456d470588be09b411e842f098e003421a8705253621249e64af988be3d1a382c0dd15d6009c16a8ec30e0a1d1c02c8f0d238e11bc8e849218cbe0b7a1eacce50cbe2482146c28d07d20f5457c4bd9801a56345a7445f84c25e2422f8bc7856209848704ba3918a10bc46e49cb806231ea22fd39b13950dc622f837100dd272e4e5826109a622d24e5c2612f1208240fa8261057203c406584c725362e5446bc9cb11ad2e5638f84968eeb0ffc02c877480bf017c96c4b899ba62ba47254a57a0de295a5a7c0c314fe2e9c9e78bac96330984993423f847e3f92588d01b08c2408a214d4bb08512c0e81e902a95e31d945b1876716bd2bae66493148d2f0f441af823319861a5a01cc03918092b7613082b105851aa673386a91cbd227e91a8f37090648da300d2291d1648043009048878f227c1e38c1695b33fe46748473124324848a0905d062e3f6a550caa1262501a60fb806900550f06aca85a30b5647da12ac25518c90a3656e83d71711025604a810907820a3251dd13d08d23ba24fbc31b238527ae5818b0e93bb0ca49ff49b3ab2a25848fb85ab23e925862d185a523f124fe7da832d23f1160664a85808ad72bac2b549379d22382c18c8e4286c30d8470680591b7e3834aa0953f2de64152493ce091c2116066348ad886170c2c2c0491da462437c917912d123646c247acd2f1ea636da46ccb1b05b22dd23a8c7511e5211a6234846f23b5235e1ab87ee8ff3007c62447278e861d24a0885070e4d1fbe60194f48f6716c4ae947af8f5e3c5c79f847d1e711ebe3d791f508fe48ea3d7c483090247ba3a8d28908d23cfa1f5ccad07d60fa458c47058b664b5a31ecec7197d178e7258e1106323a822b5caf10a922f62264cbc717d50efe7078e9e86c3447c81c831924150d564628ed6852f1ecc5ca8ba681db2314076428b94161894507410f8396044c06a40e7821e0a5c145860501ce0e8c92883d104da56e447987d6852f0a2c30280e7074645b43028261298a2e8a145c0e70751043e08780e70cde18141d4410f81ce10ec087828b2aea0ea41d18643136645b40228006851710ec08789c7051610eca6280e707520e8c4d987d717464cf4284907f0ab10a2e2628c5301ce043c21d83a3135e1d14a62972b13665d041458ba30b2a5cd4b308302836f011410f410f8876039c08783a90746190c4d9916d05620b12087c0e7021e0ea41d1907f0fad043e21d972b26c6043c21d80e707520e8c14b864f01ce0a3c21d842f07460ea4b95810f036e1424a62893f13662e8a0dbd50707a213940db8297811e02e4022916c836f1564289823d1396369c1ab802d008a1ebc136835f0a3e28ec1df81b7232e19fc87d410f88765cac9b1843b298a5cac087864300dd043e21d80e72e5610bc262810f05724a6c45a410f87520e8c1e882b90576491494d820d04162fbc66092ad25ed039e1aa82970c0a0e9c087947b12f215ac0738ab708660d84396813722d25c3c9ee808f09910d862b58355026e043c073819f0aae0a5c2198605156e0e9c1a683610ab60d34174970f099300343a8973509921a74963456b86aa5b441aa8297021e10cc2a9875110ea118a1aac0e7017a043c31b856b052e181421985e50eda043c07385591b0e0de400695b51966559c1aa905309c115ae073810f0ce11386644870486ab4bac0398a1d144228644ee8854852f19bc087c43b095a039c1bc83d1052e170c270839d06aa045427d84eb066a04dc46b96e5017a1cb4136866d001a088c3ab8cb325fa043ca48930111710d5614b834d09c20e7421d84c5095a039c1bc87f92e5609b4111863d017a24dc4b2856b001a0d5497e456ba5360af416689ea86ab0d34170896128fa)) (q (ReplayFast.packedGroup 6 0x15499380b304ba197c9f0481da28216b43ec8e4d012620741308827a0d6208632f896a903b01140db858508fa119c89d9127011e4bc42a980b88127024c3ecceed15d245023e6c5272b45024e049913f0f9a10ec89847cda28211cc88c8093087244fa049ce4d067a3e1401891410b46024c88c84352262089c3c9c42d2245024e8a08e4d04ba1794022833d03ea11cc23e8467226244ec893808f0f2608240b280b90336067c61e805b0aa6024a3c9c0bb018601543954783a8ee12e2395c00d25dd17de1f683e7158d12767158782889f1db44374375918e5cfa180c6e507c24e9a12aceeb12663ada0d6c5f706ea06b42ab8ff2835b0c04b9683750e5617dc28b828f016602b43c98557282234540d6848d093a09542df81b7089e456c72891510b9656749499496889f08f4765847d22fe395c8b2865f10fd0956227847d22fe395c12a900f2c364592227d15b1ca245442be900886030dd4180844e8f27155c579444f8bee45742ab9070860302b42fb837522ba0c0461a8af30aaa308a180c3750166396c2fb8517229a4574b96872b0602113c8098271099a58e4217946f17ca0c442aa979d21ed0c068c2825d1d96140c180887f085e459a180c64f060106b626681ad08ad1d468288315862a58247cb43758e560dd45dd46ef8dde4fea1bac72b0aae50445ef8229203249941ba472b8aae12d2393c6b70d6222aa34bc3d111e117de27e972c8b433e3487883172015145e28b972c886310c43e645178b42155c92d8b250a2e17dc13182c88bef0aec2d0c5a10a2e1a5c1e885b70bfa155c05a80ad282217dc85b83a30d6242a237fc95f2bb91a5e28b85570d2e08242d08b2510160b1234bc5a104d2145a2fbc5a107a216dc28b85fd0d1e42a2182c02b045e0c122d0c51704c60ad41e885fd04fe40a228bd72d0a02145a2c9d26b25e5145e2c985f7016a5cb42db80ad07a236ec973860726d21684bd1851724f6069a31ac7432f9517de8b985572da24e8c15d45ef8926181a2d0c7230e42148c76f45938eda0f4447485570e5515ae73d8245211d159e80584672025117e8b0845e8a2f071c0b48592889f190c2ab89db0eda0f44485444b8b5e1e4a224c2091151110eba5843f9ffe3ec42358fac82b73de42338f7681bf0e8c46e83a8819329cc0f0876312b2255c362814301be2dd4b4484bb2bba110cbaa8f272c3a215400e885f0b96169433e80590bde00c407e8829109a12643c28795112a01d495e97010a960324ace882d1042207400a883f02b6240422793d48193133c2ae89570c6a517ca6c843f16d620c45b8844b0892032224cc0fd0062172c3b988390c6221b4ace89010892572424c40df96f2145c0618a110c9e037c5394517818612f450840df828621a406f8b9f00f6145a29fce4b1c7a1c4472643e387ca0f8c16845378806253a073c0c301cd129e40383f88737088c9db42d194a20e6c57182d105ba27ca168c4a70a6e0b0424b822304520b4229bc39b15c60b64562439b8a6e2b9203dc14307361d740f0857110c6211ca6188a70a161b14b0e8855125e17dc93a80710b4a552407e807a873701cc1cd968c8a6f129c1cc8ae1018627cc327853715ce1d740f0857105ae4f3c4318ac5190e229c302826b15b60b442e7948f21de00a229bc4a715ca14dc57087010a2e2b7a050c67f01f6028228bd41710c640fc3b581e102861b142858f2710aa21a44978517133914de1cc8ae4894f2b8425d84bd15c6030c4f9448f8ec61d745d8406d83c201b40a944698342468a13cc60f04f1017e2e9805e888f479c8ea846b23c510a623e97b28767179c35243618186281c06186430cde12b433689df0186077c3278757141228342fa9417125e2154793886910c600c42d288472ca2530a05bc2bd016d0bd601992d285db0c6caf242d194a22b8456d965b15c90a363b1848e82cb0a340b283d1019a0a340f480af01d202a416888a513a60ab40b582332cf50a3600680cd05da261c16882f500aa0d8419992df095a0eccb72872d0a72261c18380c3092e4f34b14822326964d0c26387ef05aa009c57596e926ae5784146825d2ea6552c51d8863078211a433f87eb2c2a3c5a1d9cb2b14c62b1459393cf07ae33e458f4361930e5c3c24b42f5892e5394022970e85db01541d380c30ede03341b083d1098e0bd44d6929b001a5e2c176823525be559c45a8aeb0ab209743a886f485eb03ac17a4361819a01541d3970f2f110bd6160867528850bb616089a32f150a0e02394e4819b033416882bb042e085476b9629057224d414142d180aa0e9a141c3d104fe0a0a152c3b31a2d0a06586825d048e3862066c055074e10d406783d1016203ac1408217056243849e683670e960332140c3d1069a170cb8782ed05010a0e1688377057e209a066c6971195032e3a1977c812b1d8c2d04055812a01544e6409587a2033402a809507460a0c13080cb1b3245ba141cf47019b0154078809500aa0cf409c81310576131c21a84fb116a4a6c03bc2c11545015602a809500ee0a94066805504ca025403b823d008602cc5b681072bde0a7415a95fd051e318c55983a306ee1d3c39385910505033602a8077012a0334152c98b1385033602a8077012a02cc7a38261041a0ac417a80432bde25dc63183d101ba0e8c8b784290e4e295c8d285590a86) (q (ReplayFast.packedGroup 6 0xb044e9867502fa02a44bb91f707821c441968d5f23d6042c96d802a92ef571419f896187ea456a33ac2c10ce9257e4af91db08fa486427d8fc30b5a00fc2078813111e486427c84e5243e485c95f91a692bf257c21a921092bf54f423b84f7243118ae19785ab0cfa4adc42188390f822254315885c847308e423d8c42847308e4798417587a205d2254c5a72a9110a623984288047008c25449598b4e25821d2c3a5172d240e0fb890292af3f4405e494f83f63a0249ac23d1741006e021801a92270f4476a411183f60442254c017095106a61e881a88ef30e245e243ef8ef20fba30cc619192d07e60fc8d4a91fb0c9cae840a583b6152405292fb2a8523be2a5932f2576218413986ed2f7a0ada45bc9eb097612bc582487b88e611c422e921a8e4b180c961439f80aa0e7a377c2f3068d17de2fb8b3907ca2b5a371c0cf12e11aa69738d6c8c8f19242c84387819e22aa17ed3b70bc251da004c2fd1f9e3f6c00484731f6d0bf66fe842f1f7a191c7ed80091f6e0bf401a865f2c9e33ec1e24009887200221aed2ed11ed00266fe800901ca0e1a004cfd906ba3ae47ed80090d52097417e865f1416003450f85a32c9e20acaa480031eae21dc15882090f9e3dc47d48a2b07a609e2004c3871fb20d7475c8fdb0cbe168c12e84ad156610b47de964f2a92118443b8fc70ee6023c00484e715f2123439746a9885a3ef21c3c4351f9d0d767ec8fdb0f123ef423d842b1f9d0bf66fe8fdb070e3ae417e8fd90cde1e247de848106b90e1e7ed83871f8e1b8c354843708c23f3a371c3871f8e3f6cad284671f6d0e1e1c38f57008a00347ed8dfd0186193c04782fd1fb219bc12e85a30a0602e47b88fa90c1e1aa421584c51f7a1154aa4855310f622dc7ea46a99fb60bf43378fd90b4637f412e864f1f6e00d421789391f790bf621c8fdb1f6e11cc17e4387870e3edc21c800d1bfa193c7ec866f0fb210ac7de43879fb611cc7e783870c8f10ec7ec4387801a0e1c6fe461d808216a4006825112250f162d3825d2e8a56721c3c64f0fb210bc7de42f5860e0ea20eec25700b200cc17a820325ae4fcc3ec81dd0f6e1d84a99976686bb10ac7db42fd88763f3a11cc46f2421087651c90a480c3541c0308065059903be371853d18bd01de3a58d271a1501c603880770179032e7688a7680ef0f4403880cb033a0664477812d0672010c077820500ed03be46387251a22001a065c50300e255d402180cb00e24c9c1308f14819701c4ade9757286e161c06581a1264e35ec10e929101dd08760cc819d118e010cbec82fd28fa24141b48089078903be396800d21823efa065c0710179021632386ee80e301c410496bf00860ac4077812f1e2901c61ae82b107a2010c98b8935067a085c19c8071010a087411c80cb0962253c1c34239926a0d7411c8387819649fa11cc04307a20ac449a833d042e0ce4038821d010a0d7411c42dba6d236ec76742399ad617d4380809b022a236c260823919ea53dc69a42cb87322b5211ccd6b05b617d210ec77904725d3a042c043015a187469b4071926a0ce419e8307262e0d7415883d10086087406588fd096249fc4a78071238a39bc12c82cb167a039432f91b50876470a038c167010a0e1c33f80711cd246f412c8625167901c6533870f1cda096416580e500e246cc98e843523290e1e883870f22050216533850509e20e1c29f90fb010a44021c3ca6702ce0e1c16582dd16790e1e12c83870d51253e48585050832451210ec93506ba187410e4935a62e0d7449a96bf03421cb41cf8063121649fa49ac93501de5afa49ac3a905625eec80c916e91fb23f406b882686bb0d7415880ef25810d76158835d27d9242e4cd914f22921c3c8a6490184ba5522475c27d057e1d3cb6d820b11d523fe5ea80c314510e164c48385177923760239634896712cc50e84af142d12ce25984bd1725150629d854116c10bf60b682fd079121fe46d84bb1ad521a672e83191c75212602a8270906316c435542d381865d741cc82d28193003406442d385a63012270c055075103264c48b7301922dba0bac175268908de2708c92843b08744378217262e01246d7827b2606032c19e81370962393c831906d048a320210ec86f042e0cf419c81f511a23b3c45440cba62e21bc0fa8339042e20c410b8339009207d409880071546234c13f82370e5a08742cf84f1019520c64658ff109e256b2413d45126992076680825b04b239aa40cc20929451e4e51e83971409092e160800680eb092c03a4253801a093c96b412b84a60c8c095459d801a039496b40938b3a44fc049865f2281024e04990050b3a44fc3c98d8f22311e4e2ce913f001a024c80287931c9a1f6421591228f271e4c89880e51c991e4e04990050b3a44fc128800d0f26446440c87bb0fb63934415912305be199c21791308f27393404990050b3a44fc006882b0f2516d602c97588b3b39342ce8093200a093c00685b5087610cc898912301ca58ca3ecc5a904ae3af2292c5a90a4a591a2cec439223111a60fa8217042a09f42ce8d4a8127024c88483f521f1024e0498e4d22821f6414e913f0b46209c8a087d901262ba4239847d1dda44c4234913a8fb3024c72691410fb20114416913f0b462074413d1191882209a416c267274120763ec8f85012639348a0881d0186) (ReplayFast.packedGroup 6 0xaa0b9ce6f1cbe1d4c71e410f8f66058a060c5a502e502fe19e80bf1bf608647da8035021e3f5c0608fcd067e00242d28fa7066619bc006825d1f9603944c28f5b04c22ca450580cf267e209cb7f4219817e0cf40608fcd1bf6043c7eb866f04ba3f2c07284f7067a02fc7d3833f00123f4c3968713149601545b240c1886a12b410c833d017e37ec0878fd71f4e0ccc7c1833f00120de4060828f04120ac47b7825d075a0b547e283ef16921b4c5a28b4314d10b567b783ad0012169433f86130b9610bc7dd40c1867a02fc6fd8fb5021e3f5c060826124923d6a060c219067e0cf405f810f02ca0114b1a8dfb1fae03042c182fd1eb656c416a42fda4923ed216ac9750885086619f833d001202fc0878fd70b4a37ec75b802f04ba038410c8165085e3eec02c85b52ca21e1432787732a32133210cc00d0cde03c47e58a1f0412282a0b9c7130cf5056e1588218821f16ec13380bf067e0cf419981f5086610e47da843b1f9a117423a84711f8a3adc7e9804501ce07346dd92f318d6540c0878d52817f05cc240833d066602fc752833f001212a40ad891b1d45056e19e8333017e3a940b9815b05aa0cfc00484a90e22568c28980090b560c1c3558895107255c4758852708fa3aca0b9c15b05aa02fc19f833d001212a43888333060e0bf47548ea512363a8c0b9842b25363aac6e5848d086e016428d8eb482e70bf419e80bf1d520cfc00484a906663a9448d81731d450bf617e843505fa13dc19e847b09063f2217ec33d05fa11ec7d742fd867a0bf47d98df30f1210bc7d542fd867a11ec21d8fae82e70b54026c61b009a0ccc19e81f501324a6cad195fd05fa19347a8947702e6098403495b1199d056e05f833f067a0024199867f02b50b5605f833d05aa02fc19e83b308c211bc21a8eae87670cf405f8ead090613dc7e0415b95d23a9205fc33f067a00242548711001a0ccc18384dd087e02fc2e084ed11161a9c4608f791efa183433e85d8817f137419f833d001212a40068333060e02fc13385bb12c2056c1d9860f11ee220cba8864f20b50ece7b284671ec102fe26e8045067e0cf400484a90e2200342d58333060e08e40ad81f30cfe0ecc158808d0a06222c05f80c300aa16140be8c61075651c41f98b2d12f62ebc3fd861f0bd10ece33f87110b560c1c4bb8fad1ec243341d688f70c26220c44a83b32ea125de18384671eca183c47b88830cbe5d4247bc7cf0fba23da4b0c267260923de33f8c6e887f0cfc26e833d001212a40068333060e10fc2e0888b0d4e23047bc846b1efd2306388867f123617643068f649117140c02a93028d4f197c33186a712363dec21b8f808d4f3d9c21b8f6c8a5b19fc35544dd8952003419f833d00120ccc183899b0a5a1a9c48d84dd1eda198c21d8f668d4f0cf4199852d1f0210ec7bd843908e63dda296c33313360cfc19e800909521c4400683070cbe13747ae860f2ea21764445867d102a3df42738ded11623dda26ec08f008a1c442d581f50cfe246c35585d9112a18243b9883925e24bcc28995711ed2149c29684dd09be3dac015847d08ee01447b08f670b8210ac47b951d1ec512a6006833f067a002419983071eea19fc35388c11f3a25847d284a91f3225dc32f85d90e1e267627b8fa28bb316ac2ec86aa9333266402a92de93370ac430d8d8318c112a66f88f750cfe07cc25489778c12183c9788f5f17fa0ac463044a9895211cc7cf44a987fa16ac12e865f085e3e6c2e58bc30951258619e84391f32257e239843b1f3d230619e88c1086a11847cf48c188ce3e62353c33d11821a9c7cc48c1867a3a9c27b84831f451a9e19e84811d4d19ee35593831161194e72f829b1c6118ae6fd8e4b1d421d4c73d451d86ae082467a450d878211ec216843524050f0627b8f3908ee10d4798432f852e030c259423992be119c237832f1e2e10d411c432f821616bc4af84670cea049401680431f660f0419791f7001a081c3de888f0a3a02bc286451d824a00b408585af12be119c33a846123ca010c7d983c1001a081c3dd8887065e47dc30691932ea2193c6ab43c18652464a197c4f90a3904964af84670cea04941e0851c824b257c23386751aba042c30689611f660cbc73c862b02fa464c15592cf0e221efc3de87bb0f36223c443812511821a9cba881510cf619e43b0865310e2228c554462b8c563672286c10b065e257c233850d0a3918ae4af84670cea25847d9810b051e21743de888f0a3a0cbc286c5af09ca47ac31597010a2614324b0c4fb0a3919d627b851c8bbb02e496680bc8a3b257c230846708d61472085c95f08c2119c235810b0a3b48a421a91ee892b03ec33f937e8217257c23384f7205e022427d8fb28113257c233846f1e2e11848f291930216258473c919301120cb41e0c4f923ed02260188503008a022411e8245128e42341e0806102fa556428e833317ed02268c9850321aa0a6c043860d011205f427c83c1a32647dc1e087111abe13948f540898a06435402280b92a0e022421791cf00be423413083a10bba0d7c28e410b88ce11bc78b846123ca011420080e902160ac405590d5010e125433a83a1058519d64b09192892b39e401880e901d601140fa84e523ee43540f8919323d6147407e92bf0212225424a802a821739e401880e901d6464c02281f51642)))) (q (q (ReplayFast.packedGroup 6 0x4a2093c0451cfa049c0be818b1d3611cc2338e911d0e023c2938455098e02e20bfc04505625272093ce7d0b5a03ec1838d9a810737a404184ed090239f2041cde909063a6a026c0bf001e03ec199833f060e0fc40268e95010637a401b818705fa04a471c8795107255c424085131cfa568c27b8e8708da3a6a041c33f18aa02fc00780fb06660c1c1bc815b05ce1f9442194e3010638e4445899b0b823a1c2338e7c810703ec17387df0fa61f8c3cd829b0c1e53e413c8127025205fc04181d50b11056e007833f07560eb400a8e38809b003c05f83070b561c4404387110b560cfc19983f1001e02fc183891b0d56225444e87dd10722054176878f0756056c6ec8de11ba213dc21a9571009a14520adc0151c6213dc21a8e3508ee38ca00ac33f0029021e01b8187014100560ad888a801f02fc199833f060e003c1338015010e14fc21c80931c7e00fc5c4810f156e15fc1f8828f1a32119c12a864f05aa3902043c00f0872136404382770666442c19f8093002a43ec00785bb04ce165c4b090b30c1e003421197510cc64d7a211c883250a108c9b4906489b30cfc073442380b2174c1228224810f02fc199833f01260054007830706f2021c21184331a0a00c42d5840f101a1dcc2f290fd00b2107ca7386390af21744b7c9579021d108e05f8333067e024c01880150b56103c4068839010e13643b9800f04ce0c1c388810f0afe15e413b94e7223a12047738ab7051e3464233847d0c9e446c88f82d59b76540a13bc433001d022607384cc810f0ccc19f8093017e00c400a85ab081e204c447808701124afc0c584730666003c21d912b09ca44a2043c0bf0062005400785e506660cfc049830706f2021c044c333002a003c239843b21fd021e2d58949081e205c3ce92bd0e224e1436294b3108a228c3b286dc802b003c199833f012602fc1838e4b0872445c00a80451dd61e1413b847f227100561998379060e02fc19f8093001e17948838e4b006210e488b8433224201641338089227216c42078817101a1dcc1fe85bb04ee05f43c28961216a07c4043801501fa0b52043c07d010e02e489280c32a3a181a13bc0310b62103c40b879d257a0b52044c5b1081e20343b987130316195c9c2810f129215e433c87652aee108a007c333067e02fc183800f011244f472584f7222e024c2d288b1101a20e440b879d1026223c13b82d589ca44d213bc03105a9022600784f706660cfc13b800f0c1602fc19e83070ca2392488a803102ca02242408ee88113024c38885ab008a022404780b902fa13946af91328ca30ccc19f8277001e182c05f833d060e19445c48165008a38fc01f80930e2216ac2338e41011e02e40be84e51abe3912328c333067e024c13b800f0c1602fc19e83070ca2059432f86d309ca4442369c6d30e2219f4a5a85d91dca183c28190b28da70a6c15790b30a063b92328c0bf00620ccc19f809304ee1c442d583070da509de007860b06660cfc04980bf220a38f427b82770b9610bc87e4277a1f600c488385ab151a103a007c60b0666003c8839103086a11f487d400f86660cfc049800f0e261c4489c400f8c160c1c19980bf067e024c328833d086a003c12ad3251c7d003e21a85a500621dc489c9117031611fc23280c1081e0954892857f1b3620344cd800f0f9e42d400682768ee310d43b8846b08fa165c886899b2166003432f860f2ea21764442857912cd1dc63b8843522251dc601885a50da719ec20785791519194689b913d1c9216ac01886572266139c23e91148c170cfc19980bf0c16024c32886d321fe11dc88146d3867e0ccc05f860b01261944369877109ce16ac3cf91371c92263c899479f867e0ccc05f860b01261944369877109ce10b42d5879f1c8e44ac88f8031044d1e7e199833f012602fc30586510b5611dc721898f22511dc68898477221d1b4e23e84732255194689e91071c9644bc89c85a50062195c89a84e708e2445a305c3330c16194427b91168ca3182c199833f012613dc88a89df21f5182e199833f012602fcaca803f060e1e3c4068817102620e43ce888f05aa139489a847322510b5607e9701282a4af438085132f71055633f88310e0653843ac87dd0eaa1b1c3e881410ea60754176815d05aa0ff431d8e6b0c1605541de879f0da6328231dc7530fa207543ee82ed02ba1d5433f80fb03e600fc1fe860b077a183c436805309ba171c99b405380a6020c3b8460b8d8e050407d81f3007e0ff43fa87f70fe6229c0dd888d2c9657242e386510c1618ea3bec15d29a61eac3be88bb1a7e014c0dd49dfa21e38fc12e80e50eed27660c385a51bee3cbc018842d044e3c7a4e1d07705d9268e3ee82ec8e570974395497b84c249e24bbc0f113f225d60728eda918312b433796c5162d22b67258e6d1c6e19fc05086ab248e4a2a3d9c70f0f6506260c4818b030e3cea0c4cf09031246f23eace691c7a1c3c33f87b3801a17623d8c78923151e1688381871dd51b4e2e394d88d4f082456b461fa37648f4388923a8c271c3c05045e98bd2062c0c48f068bd342bc8dd45b58cfe4e6228dc037006200fc6ec44dd8f6222b4b2544a98b5616c48ca44759e22061c8c7443f8316061c79e43b3830e00dc07d867f075a4c8409442fd81f600dc0c393350faa04a216ac5b101f619fcabf421981ee) (q (ReplayFast.packedGroup 6 0xc00080bf067e0cf41bc80cd09ee10d4396866f01b22acc02a9769046e48f4918818b0e2a230206cc155247a48c438a80d882ab003412e865f0516082450f40cd82aa011404e800d017e0004018800f01f60cfc18389b3019a09dc12e865f2c9e26140b9820904c2287c5cd909882e70d8450540cd867e000404e815502e602fc19e8379018601544d6823723ee11cc0669230846f00c412e865f2c9e29b45788b5304622d8a0b9c04500020ccc19f899b0a060ac4092805501861caa0aac09d0006000405f833f067a05cc0aa833f085e5a420b9c4f7086a1cb421f81ab0cde03c44fd862512ed05560188155090247dc3c491d282ab3d04b278f22813b000c000800f067e0394070809d02aa3c6c79a85ad08763d0432f8027085e3c8c0b983c52ade3b820aac237008a037404e800101ca02fc00780fb067e0c1c21d91e92622119c0aa9214846f0374022809d017e003c07d833f060e26cc11b8277a3ee119c0aa921e846f197c000833f013a26cc06e8503008a039400180bf001e03ec199830704ee4364871842f046e0f14246808884ef197c12e89b301ba140c02280e501f60c1c1d68173046e10bc8f4866f08ce485404780bb04120fbc5a34237a3a6119c8ff8155811e05520b9c60f075a197c12e800d2a9221dc3e78274813b00040728333067e170421c843509ce10b49188975244e0e4490385a304ba197caa4888b0806172c6e488768107280c0618b468007020c001833f013a47148cb85ad017e003c07d833d060e11cc2408467236a3c2c8d58045011e05940aac0b902fa366a04ec33f00064714041919708e610ec8da4083867e000c8e2842d0106168c21c91c281070cfc00191a100020cfc00180bf006210e421a91c3044e46d2029d29b006f10eca3b4003860e02fc0078001000600dc0298255013608dc0419193085e1ec2041c003006e026c21d823680a700dc0018001001e02fc18391950ea6026c8ca847f046e0ff433f80fb03e605f404e87ef00a61c040ad4053a37a00c421795370ab2467c8dc851300b2576c95b4037800600dc27b8435237a11e48d94037886a16ac001809b017e0004018800f067a0c1c01b84f7031a184c8d7403788f6000e00080bf000600dc02984392381014e01885a5086a10b48d98227233d00de0018d43001e19fc05f8001006203ec183919509520ff401b91c10cf622c43a987d12df21d64406814f029a1f74176854d0ef900de00191951e12350c000800f017e0c1c2f2896121920ff433f803101f607cc3a987d10f1e5be4087814f101a1d643ee80530eaa0bb40ae84dc8007000c21d8307017e003c00080030ae6020c21c8036809b2bbc9794037800616ec13381548007000c0be8037009a13dc216817304ee3c0c23b8f0484ef0cfc007867f017e00040188333060e05fcac682772186493c30787b284ef16ac23b8227233505ce8d884772375013621a8037800605f42d5800f0cfe000405f830704aa3bfc8c98173008a05fc0268037231e30cc04780b901ba101c3739078809b183c0264255806211f40418d3d1996139469c41739dfe05fc85f40378b5600c42b98083006e464a041c5ab0cfe00c4087878f2df21c2c381880d0c76203a01bd18b044e463a001c307067e02fc00780010062000c307808302e6095401b85ab0cfe10b48c9918f0cba02fc0008031001e03ec183939902520d443cb897b10f241e4639904084ab16ac33f80fb03e610f427b80a102521c3c30f879504aa54048cd4173887205ca12ac3ff0806466c276919882e716ec1338083006e0556000833f0866463c07286632316102483c812781ce4da2041c43b086a16ac001860f006e003c33f804da326000400781f304ba197c217848b231500de0078753017d000e00780bf0ea616ac05f80010062003c07d8307014204a438787950fba0bb41d58003006e005427b8f04806f13dc86240039dfe005485f4001801e02fc19f80011d4239b400180371c6e0eb417687e3102a1e3c27b8e7a806f000473680bf06660cfc19e804d006e18aa026c17d030e05fc6f3403789ee000e0008e6d067e3a8400780bf06660cf41838e9903161c4c31585c10006222c6f380870b4a11e474e84371d1d000e736833f1d42003c05f8333060e38dc45683ad0b4a270c74e828f1231000600780bf06660cfc19e8307000239bc33f85ab00060134734870f118622543ee82ed075600dc00a8e2f0c1e1f54331865f1cca10dc73540379bae37dc01b80a0809b13dc001c33f000239bc2d5800f0cfe30dc05f8333067a0c1c1bc8e5f02e631343c787d102b6203440b8813101e075438587dd0f3a223c3aa81550bca590a000c00f017e0cf4183804d000619fc2d5871102b6020c00080871bb1000638885ab0cfe13b46fb891b0d56021c05088951ba2378c000847708d61dcc6ef8ddd086e10ac94d8de52a32376a041c307017e000c007867f0e22056c026808302fa062c0bf812709da246c71a415b807e043a093c17f2659020e0018711001e02fc18387530106049c0ad8e310ca608461d689c282b7011419f81f511160234281801502fe08440cf80cf187a0ab2093c00f0666246c718899b096d020e273804c8007013405f800f01f60cfc183808302b6049c2e084ed11163a6c71c800d03161c541f987fb0ffa1f3c3cd82790006) (ReplayFast.packedGroup 6 0xc05f8053013a22543ee82ed075e1d5444e879b0ee60c1c00a82670b7601d43278011000200c407d81f3010e10cc21d860726d2171405086631e2211d484a91c9211611bc090842107fe0d4c0a795c9105d02869828663219d021e04e8895060e02fc007800300a6005413385bb00ea193c00880010b5600c4060867f03e618c42018433010d0276183800f0006014c2d587110a59021e1ff8401010e432a008c5ab05360eb430782ed0fbe1f4c13c80110c0e1714319407580a6000c007830700ea0a6c30788f7029901d618380bf001e014c00187110cfe020c0ad8074810710e400a4075810601d2043d1cd238e1f348e54083802a10cc4b0843b1b0d01d618380bf001e000c02987110b5601d40438edc80eb0c1c05f800f000200c400180530182434c388801504ce19fc55b828f0b561aac2ec88950c12433441c8128802b003c029867f000602fc0008031060e01d404185ab0e220274060801502b6038c05086ab02fa22540bf87dd1072434c17683df0cbe176430490cd02534bc40478dc30a264adc86840e38e2216ac33f829b075a183c17688f70fbe220c44a87d30c5a1a9413c85e7002218ca066c0c314d9029e388829b04210056053801481831c442d5818b0141029e001805301061c44007867f017e0c1c0ad4015813a000c029808300ea003c05f8307002a0bb43ef87d30e2200344e1817d02fe43543078274802b027403a8003001e0eac1d6801521a90276001805301061c442d58075001e19fc05f800100620cfc18385c11116246c050818b013a13dc873409d8e2216ac355889710f213dc216865f1202436a041c07500a6000c05f80010062003c19f809d0b82222c04183ad21d2169427380a70cae4392041c09d001e014c00180bf000200c407d830705da1f8c3cd81290316020a053c4f7086a10b4915822724110276029800f017e027405382ed0fc620543c740a7801e014c33f8003017e0c1c0ad83e10ea5027605f8053001e01d404e82ed0fba22543f1879b067e26cc33f8003000200c407d830702520fb4355409d8006003c1d583ad002a435a03ac00f00a619fc00180bf000200c407d81f3067e0c1c04e89b3014e03040c380cd23ea0ecc09490d70f2a1dcc03a91d107fe01642e5959d2c0e21b4246844d01034a6c8ee4075817e000c0c3800100620c1c00780fb02521e5c3c380530b6a0d44040897b23ce423c071805700e9020605f8003030e014c0008031001e03ec0f98307076616d409490d706a21e64a82897b23ba423c200808100ae1dea066c0c1030e03ec6cd40c18cfe00c407d8f3f1e3203046cd840f02b6060c406870d0f56268a053c00300a61c4419f809d1366003c05f8307014e021c388867f02b63c5a053c00300a61c4419f809d1366003c33f80bf060e029c066815b12363b72066c711010d029e00180530e22000400780bf060e03340c382af13860eac053934304120622053c09d019a000c0298711001e02fc0c38933055e0004053883504c2062632f80e104ba0d840b98ad30d2e2ca2053c00300a61c4406682af014e57a4000414d91065d42053c307017e014c001800f030e270c1d5800100620cf43e587c90f221f843aa8351074e082413082d120fe501403e80e1014d03360018053067e02744d9800f017e000419e830706f21c4433f803101f607cc05084950d5619ec6d9814d112a226463387dd110e1d5417683b107be033478987cd1e1e1004306975110da196c31885c90b9a567a066c8390cfe07cc201941529c6144cad18f0f0c1a5d44436865b0c621734311409d80a6000c05f80010062003c19e8307013a16ac38880a1031613dc21a89d90bd102760298003017e0004018800f01f60cfc19e830709ee139c3968189035604a43ca8839013a1c4c2a180a10a26169495b889e813b02fc02980010062020e27b842d086a48ec91592090b4a089a029c003017e0004018800f01f60cfc183809d01063d0c0c380cd00a6067c27b84e70e5a48fc91c81290a861e542898d2a833f3d0c0c3823680a7033405f8003067e02740418f43030e014c875829905720b42029c33f086610e40418053004d033604e833f01060cf40d584f723f202fc0018f43030e003c07d8307033e0cfc041833d035613dc21d96908107027405f800f01f60cfc1838083086a033421d8237a3f2067e4d98d9a81b310ec0b240cd813a0cfc041843523f2000c000800f017e0c1c0be818b02fe48fc87583ad01f6139491c868705ce1f8c40a88b108764902041c33f013a48cc0419221019a13dc22e91f8819b020c19f809d2466000c0078333067a0c1c91f847124da47e444584e721d60eb44204083867e02749198003001e0ccc047899b21d60eb4066923f08e247e421c899907de020a066c33f013a48cc00080e50006003c199899b21d60eb40478045067a337c1e5808304ce16ec219930b019a02e4501819b033e0914858936906ea3f74611852711d903360618dbb25f24abc22b4083867e0274919800101ca490433796c504ba28d402a8082813b0ccc06682670b760274061860708764da46318be8813b0cfc00781f3017e03ec0008031013a0334133843301b2055621c80e681b310e42dd843b26d2036412290a708e6424206cc00d141627f41458663042a5a4428b9207017201f43ba40cd813a))) (q (ReplayFast.packedGroup 6 0x3092203c4090e120f2c20f878b080e1bacbaf8839112a141420984c2880f1024203841f88120f2c3c0803509ca332c3754413a57e15ca204c7090e72102423e878a88130f2c21c873f0abe15843c084e7085a1bac8ac86da880f13b43c543f387e61c24240878b090613dc39c43f387e610d421d842f1ac235246ae878918750fce203842f079600ec24083f31af1101e21d84811b81100e1fe8c46880313946b743f382c64b2420e43ef8f82216a1efc44917750f2e6e38c550dd20f2c2158d6507be120463e43df8dd20f2c1f78d91085635941f98cd12a0a0f7a1f7c3cb0dd2119c2158d64879735f462a83f319a2100463e8045080616b42338d9108fa0fbc6de83cb2785100e2b1856100b2107c3b988770dd2359421b96371b89100637484811aca10dc3c48dc487fb158c2b0976487e71ba41fe8d6518aa16bc1f9842f1af9080e006824f04050ff662a80330b5e1ba421b8dc504ae0ff43db800d04050ff637484371b8a158c3b9959d085635f21f9c00d0082158c2b0824f00b2080c2bd841e87e3197c30e43ef856231541efc6e908fa36f402285ad011e56cc1e593cd01710f2e01a81a1001213946d8976b107e558a085c92d15d6097c0858158878b003446c43b3887610e4b8f43b19cb6395423d8dd4875f01642ce43ad84120ad21d5c1f9074d0e460f48c99120e365c06a4375819e08a4308839d04d6125c16189710b765b6a1b0c1e102861b143b096572eaa5024431885f00b2229c41481430d8a0784baa850b0ec2524c42a892f281219f42f68031093257ca1a9d59d00b2580a18cc9d1155e0c64488434d8b2a354a121c2431c410cfe1708699022a0352184cb0106110cf616b82d91446030c5d7433383be22ca184ccab05a10c0e0fa82170562000410a80ab041222a445287a511964f32149d175245a417c36a922883a3190c0e885ff0bf20a4c48940258032009400342fd8a724d0213cc01904f10bb6b10802905c20b9634c80d485ab0e64b4c422590c21bb442f87f1044a2a5a159d0290e590abe35886b70b3d049e06783d1024d0a9659b822911d6125a14ccd7b1d9d0a06209804e84f300949024007a066001a13bc68d29de0c2a0c7c11d07ca1b7c81f81b3095a4a3c0c74275895a03c20e9d4c503a5091e30294c483a71db40e9866c846f050c3b586de844b4f8ca0d41c38926070c1374219a78a37e20f9c35702521602092c66f054d028609280a109020a92050c0a1024b3fa411e812504b20974122907303364232092cfe9047a049412d824720e6386c0cdc001265504967f4823d1cf2389c9958243000241ca050c281033600347f4823d024a096c12390731b9e00040228981036e0a944a38e150b0a197c233847d093a183cba88e1f1c4a1c44050808f1b86388a092c19b1fd2379402282a500ea04920cdcfe9047a0964769825d048a41cc0229081000242b410f8947130216142c3849d20c2246c83384732146049423e92f325e2389425095b51d0a34a41814105820a010c19a813a831310a490984652455035606a834c8123024413a8fa481233e9c0f98f9f012211ec753409183e63e7c10c85e525aa3e9c1128f9d1be23d24019819b1f320244023808f01760a3caa98188844b11847d3421983363e6410c82251f3e07ce0cd81f2844b08947ac8fa70cbe168c4b58df0844b1794256866f1f4e197c2d1800d03363e640488df104ba03940b98a1f04c208247c38a2b085a3e6c2e5838d13690846820887700171f3c942800a833737c41088f491f4e16b404882371f4a120432f8ea708ce140c7ce819b000225ac7ac82610099066e7d384811d4e119c7ce808f2e6a0f4404882111e923e9c2408ea708fa3e8c2338f9d08e63e7c02296352b66066c7c3850311be01360db85850099066e022808f0172066c28182092e6a01840158c230a4e0b1c57781cb08ae044c2c682eb0475084600682371f4a07f496a8fa725965214112409184223e6406e8fa704ea3e9432f8df104ba024213ac2111f3208de4af8fa6844f098c9b44091812208962398f9b085e3e7a10cc4391f49084621a8fa71f3e11dc4ce41f3886a3e620cfc001188106262168f9a830719fc10c82e482e30c74184831f1e89053e067827b058623240589628829b030ca5f858106ae0f4416c85f7019e049e13d82c7058608ac3a5812719ce0f3a094c27b0792071c413412787a209ec14383cf056605c4105802b024308ac78a40e380022c6206ac001069103063218c5c817f1b1c92e40a19112223c44185a50cfa14dc2f586a2813b054447e408780024a82041c00d209e48cc7489231240e197c3ec401581aa1292001c0010752000c8fa823d04c2423c73d80570b9a005401895eb000647d4130908f0b9a39ec02b823d01ba03840728f1923ce423c11287c70fa6020c28190d68107003413988a1058a56cc8ee4075811e5cd200acfb50a023ed402a80711cf63c64070800323ea09848478057047a5b4c3e595e8802310bc8e8400f80020ea2001c00104ce0ea2000c003002200540008083001d0006000843b0029000600080590006004400a80bf006210e48f380e500ea423c2b595ec80eb00542dd8267067e049a029c43b08c5003e21991d08007014c00180bf000200c400783070b625602008c00f00a619fc00180bf060e1c44041815b001e) (q (ReplayFast.packedGroup 6 0x92450e442988fa11cc824442380665bda210c0b5009d107e748870f1d1d10760c4844688274a6c9d94409adbe21ba203c27b1d75100e84d83e515950f1619b83c50b6e16fc1b543c5866e1a3c92886e286d749448c8436386c60dac134412ba44a41348bc8fcd23ce04ac74743ab87a2232a0b4c6e7014102a61e283ab015221bc2278169138d001600294d88803001443941bb800a06ea1f9c00510e10f1605483c50756003425f80a907560fbcb968b990d7200345bc87ad0d323c9c1f983fd85ba2e721f9c3ab015228621f7c00d25490f161e293ee879709c48c1826c878b0eac1604125895a04921d5c1ad0aae145cb9683ab078a47642df82612a1e06dc0d54333a4b60ccc1fd43c5964a0f4416488f307f50eaeb9686b10d6e0d041fd897100025cb41a083fb056a1adc358872707550e864828c2e873713344dd437f87a223ca1a1d3b310dd0a7e15e829e85c7287416b8b2682d310ec33840a98aae12d4b9685012e5a1abc2ab898b112203a405480af03d2243474282e307460ea41a1805b02d20f44a088641045e42da1a1c5572f450b8e4c588912e5a155c48683432f465cb406186b51316224405995c5126a03a40f486af1d0a155ca08800d06e60b8a1a1c0b32b8a528a199c0cf00e109264f086c7071205043b181e107360d0c3d087eb114e0dfc19981532c420d6c014964b0492015c018867f0b4a1aacaaf889c86870e6c51183c514361bc41d0853906a2218ca0b82c1095a0d0c3b6806f0e5219cc3448bd6878b14ec1d0c38902821d8c0f0937900da218c08a87eb114e0dfc1768a1087371b1c1c496730c4e0b4450881370736286c29e937910c61fac45382ec87370e24b3982d102de154c1d085330736133c50c89c126f10e8600286c7071205043b181e10dc21bf450a83d9279e490c9fc8a332afa0e0c40288010f4221c40a9865513950e6eb3982d10aa605bc29984cf143223e4a5987132d62212a1a1ca1f09720e6c08c4187801a061c59341b981860b040b083c4836300340618a7f05820b640b08a62830f0b645d3416384461de2091cf310cbe3cca005c5b71325001600584330016001421d86da8017001409186db001610d46a4400b800a048c6bb800b1b1e32ea091c123085a10bc3c54123885e1cfc0058d8f0e2d002e002800b079610243c5400b82c613e40918401030e002c00281b1037210a20d8c7190ae61ce426185a7036106e609181870b4e002c0028343085e32446988d1f0363054418f818b1291061e00284028247001461f842f0f01002e0b185bf030e011434c873d036206e439a8379128e00041d0823d10164a0414783ef189e30dc0058c2d186231442748501079617343ca88771106168c307865f188e309461d85f10c5a03f401f955707da048a1f7c3ef07e6061c0b18045074213a42038cf107fa33aa203c0052492100e6bb842f0e7d0ff6bb688b087df061c0b1804507420fbc1fe83cb1ac2197c79243fd800a338466e842b0e350fce0c38163008a0e841fe834307e6328c6418ca50b4e20821fec1630a02130a1f9c005068632442158c8c87df357421a873e8017061c0b1804500020e844058c2d1862002c6284343830e010c0b180712b7a0d0c07580e901661662002c00507e60fbc6d68c4707fa1dcc43b9637087636aa1f9c4e902c50fbe0b1800509d21baa002c3cb000a058c1f7850119190fbebb5883b103600141fe8c3a800b0014406877307dd00162af856107e6135c26a80050aea103a1f9c83b10360fbe1fe83f308761e020c3c3ef080e100c2408401194a061c6a144078aba101c2b08b06880f10040d5855f0ac215742a98c088807100c1f785610aba101c5839773098e027c51f4407880e100c209855f0ac2157460497730aaa13146078c291815104e20384010e0a3562203c43508070f2c3c544018a02058a1f9c41d07fa313a1f7c3cb18ce107c27c8162879713f40b1c407086a058c20083f30842100c0388413084611f41e584651b190f2e02183cb0abe1574b1a840b051e05f46a187130656153c1f78d9e884710041f9842102c6100c038841300860f2c6dc84671b0a58d414788331a79100e20083f308460f2c21f84028827331c23e8ccc8807327c23e8ca487e7058c20083f30796157c2ae8c671ac23564387846b1a9a023c20987b710ae153c0be840b017202f46468045051e100a209c773080e108c1fe8409885e35220b1c4010826102420083f302c6319c6b08d59191a11242758d5488930f2c38785ab080e157c2ae975f107a20e442c88950a9e5c040be83072345058e2248035080e0f2c23e842f1ae60ff496481628893329422484eb1b5911266a083ca881310041e58423081210fe224843f089a101a204c423081205441e5832706f2030c6b0800d08da357432f847515165b3453f446d8876101a204c42301861004203846d1ac2346c02a840908eb157432f825d16b911b620383cb089210fc226c47d085110fe21f840688930ff4964878e887f10bc6bc4429885e35ca211c4010827104c61d442187e6107e63c847d18e1104e625847d18a1102621d8d5c8803100427d8c8d1ac20f2c2af84e51aaa4adc41c88951a59100e42e8cb6880313ec20383cb0812332c201842f0801100e1e584091996100c2728c9a88071e3c40684e50ee6100a204c035007e) (ReplayFast.packedGroup 6 0x214c763824680d7017c27e84e080bf011c27e8439085a0f44035823d09ee020c2e0843504c2139c000850325020a3c396808d106e556405c950718da005403e8543024a480490790dd2456017c850408d808e020c00084f70b8201ac940833315b9020e27b806b07a210e4023826d011a02e405d80a909fe020c64583fb086a4f9c3b781a702de0d9a0d3c2b509fa0afc1b88bcf0bbe1b3a041c4ff09ce011c04680b9087201ac13684f707a213f4216843507f6020c0de80df0825020ebd183fb015205f4136823d07a2069c156816f02d651dcbad81250a3e020c29082c9078d104e1d184130055023604682b51379104e1af88ec8823150423f8b5a880b08e491d406b83360b8c20284fd085a13fc27b83fb07a20e9c15183a900d6035417591df00b510160cd82e309fe13dcbd143c7a0923f240d29222877b3f248ba92231d1648a448a922c87772814bd08c0c86cf10d421684e708221a146a992f486ab0ca419580088687051c1aa42f381861aa2171c0470bb90b262d985ab20a9089697885530d0a19242c941d3a3661c3c8d7405f8c1a017a0dcc0011059051617980d4819705740dd87f70779019e20993dc804b181433784ad04d6003401280672aaa247c53e4067804a18149c587570cde12b40a2972b0c8606e40f1826b04125de42628067123e151c0968a55089208942b74067aef208240f18a93153a1a0c55286c70dca4c8c40383bb0f521ffc17080670ad2296c55896a3056a02d494d800727ba5dd429c86991a390096302938b0eae19bc25694a12e56190c0dc81e3060e08f41fa83d907da032c01282092ef20aec15a8929153a026c05a827f000e04dc07b896f0a8e116454d856f10c2209425684c51532110424484870c52101423640cb8c0a4e2c3ab866f095a0514a50864304d6003430c80cb14ea29f492a82e105de32a42b788630fd65bb411182c91e5a151402289ce8373003406189e1018618141e8864303a627bc135866f2ef227a44f284ad16fa279a0d8ca8b0c4a2a3a0c7ca710c4a29b20c3ceaf1f5e12047e640f58ab25cac29a40f381ea3e3c07984351f1103ce7ca818f0d5a37bc7c980f3101e21e407a8f8f2c6e061a0c7c0f508763e3a0c3c42f1f1503d60c38f89095a03d20c3c4731f29059613c973481eb3e547c7847709ee3e42079c5ad081d021e0ae862e80b7021c061818700b612ec00680870186016c256898b05a2061c0d881e12f12088c5948bad0eca03cc5c186c107061de4431818b26f103ce04380c3001a061c61c805b095a262c1689673175e2eb43b281b1031e2dd4078809b15665e244d682bd01ea0f4411a81b901e63b345ff85850c3614e44a18ba480b7021c0618187001a30e40d8816505c62d3c5d687650372506421d805a8373003406181bd03d20b4442895e1031e59ac0dc42e38362059404380c3030e003461c876705b25a3c1a1843b00b606f40f482e28687003404380c3030e30e40d8898b15660b8e1689567031e0f5c6ff8b1a8363021c061800d14c60b6453f4165810e030c0c39789044600340b281b12cb64d420d8c00d19a905960068b2917061a045d6405b80b6021c16094431ae25e244d682bd28d606c411a8205120605fc00682d1010e030c0c38c39256a2bc4ab3818f09c62c6a02dc08701860b04a219789135a0af41d383a928d60d941b3820500b605941e386b90edd03ce0788ab32cd63182043c45b010e113c242408781e600341688c39010e12b41a18a2319620b8a1a1c00d05ae559a079c00d1872021c256886f098a116c1a183a901e617ecb47434390de021c0be800d187212b4327834313fa2cac5968b2714c601ec5914343810e21bc09b830708b613140be800d1872028407983a700020d7c0e784a9295a08e494d88750686154c1fd44a984ba09447088e010b4603ec6cd8435132103ce95a84350952097467e849901e63752254d1852d3a410c11c4485935e21ba22dc43b010f003404384b310de0cf63da866e810f21bc9688485001a1d04227808708b62c9a043c4c3089e12141d4808706f21794006823f05ae0cf417189e1144232c437f82d10d3204dc151445b86f22cb465882d11656298c1d4845b074d121626a886f0ce2113ca3d84c30bca003469d8b2b165a2c9ca0b886310d6229c40485cf090a2c74254978689ab130c00692df156e30e4b8f44c38cde21ba254cb2b14c6559c593845ba79e25e434e42478cea52b210cc45b1169073e6f58218825b0de40968247281e04b40e784a906f220645dd44a9a7ce04b2224c3991521073e9558133252209ac096c379025a086c09995a4825b0de44548bdf19e608cc1e8812d056a09f464c834505d6477c15d412d8466190c1e8821508d23f740b582c7028e04b41758449039d04ce1e883790c0a10e410d813311522f7c79584a9042a190c1198fdd02d611a40a382eb08920fec16344b7a4561c4491644a98c0a0de45ef8f2b115204cc21c842117a60d121cbc397073229c2099c60517be22a40998f2a894b1c84391806e835307a4a1383d10c8206ac09a81a8893b13e407344999ca2396c67e95c6892b45ec12d923089270154134448b83c655f223fc54716a911d65df85210a76151c5f94371856a0dc406a446d91261cca232c001074511364688d4688932c2c06a443f8ace4022215ca211426))))) (q (q (q (ReplayFast.packedGroup 6 0x256c4ae8497045a4f3406e823d0d8a0d8425686671316522424d82d1022a05f41f283ed07ae2da45c38b7b0d7212d42a8805501aa0d3c0bd81c8842b016c0008544818f190c302866d0eda1d04006839d0002031c53e8bab07060f646538b8b139e494c92a92a9066a0bbc1158281115d031e32180c30c0a19b43b6800d00020de412480c7196607de148828c818f030c00682490c86181433687ad0eda1d5c1bc96d1026e14e425e965b15061b1c06388630fd6229cb7682e105ca1b620f7c2dd170506f600683b482b75a7c3128d08829702cc15d4083895a020a0a2c0912d860c8c1868ff6827b3ed41558f4a81db3bd48bc40658872412a015c32d02b500661198468802b0c8418f80088017071c36884cb0289001600281bd002a019494e85db001608ec0a38369003203b49958f4d005503b60e58065037a176c11d8147000a00540a5929d01da3f749d9843904f60a3c21081ef048d03b60fb81bf039601940de85db0476051c076814b2c7100662ed823b069616ec10a8fdd0c0d002e002801500ca4a741318229001625941a5400b8452098c0a5929d027a088c2f28989001600645428439087649cc5db9009201a11c4a0e401993121794363835b0fd2228c2e7400b829626241148605027a088c2f2800b0d8e0d6c3f488a300324acc5548bd4803326242f284911511002e5db860517721d842f28a8503c22ed420d8855256201647f34005887216dc0de929d002a03cc0a58065039604f4111800b2e7e25544b28605028622ac00c93d3058e148c13987570cee1a642f286b30d5e262493986d711461fa43f8835b0df62ee45d9941b000a4e6432c843b21e50066032800b057e06f44aa82b48017002c2db82290c864da2005c00b00321d041b48147037a0054032929d038a07dc11391df068a0f3411485b7037a0a3c0a5929d26d21db41234227837a005403291f2803316dc0a381bd0396089c3358fdd27660064022827f0f6a30aa005c36d00de176c0fb800b059e16dc37a929d039610c427c80ca848f0d5c94a41bd837a0886302805a837b10ec0de82198b76089a0dec14b18c600340de8fdf002a4a741a741bd801a10cca3b8c63253a16dc49a84390972349200ac065253a00540e581bf276608141d9402b88765c7a00ac0150056010c02481a680574a740328101002a10e42ed823b06d207dc01582db0b76016c13e82b7011e13ec68a401584c6181411e810100ca4a740e581bf03ee10cc21c843b2a8a0ecc00680430056023c00a82a71a49052e03281bf039606f40848369029506f694e83b3037a098c94e924d037a098c302929d043204040068221087610cc6318783061508860de81c50b6e08640e588ab13061a2c2ca929d04c604040a383070526091c4b792f10b420884230843b04ed0a4e2db81cb115616542ed81f72051091e183939d13060d5cb614219837a0194114814a837b176c032823b06d24a7412387510bb6072c18381bd1e9a16ec10f801926564a840e281f726d24ecc219827f09f210eca3b8218837b4a7412380f30bb606f4032823b06d23fd41899006848f176c032823b06d20c1c94e93a30a0249320dec1fd0bb6019411d8369253a091c18c81bd09fe3b8a123c5db00ca08ec1b4929d0a0203cc18b832921d906f62ed806504760da494e805b051e14044be8868837701043e24143807e00f4a8b40cb9fe64bfc68a40c5979a08a454581df028606f45768247145600345ba93b72a562cdc5e4827304f603145e0927702ba032c0dd8731094d091e0b082a5058106f60de800d16e906f6a9581bc844b02a45ee41bd9516077c11483d1035a2cdc4688bdd04e609ec5e083d9264620043f8969505c20a620d3c2bb00b5049623d83c0811b017c0784083887219bc02f842d01e24b8202fc4f700bd01ae1e88da72b42541a02fc439086a19bc21a806b07a2017c21c808d106e04941388082824b10b4322808f09fe1704273872f044a0fec1a6408380d6023446e828f106e02a421684350c8a017c27e8439256a3034149841109ce13fc299874b0c2e020a046c125034e06f4273805f08724ad4297842d086a01ac1dd805f09fa10e427f83bd082202a404641bd834e049421a806b00be011c27e8439085a13fc2e084e7036e14bc3968349129e0a9c1de8411092a2074389927e834f0494035842d09ce14bc0d3881f054d069e02f843904e213f4035850309ce13fc21a83bd0e5a150c1fd947d1b42082423a8521166e49bc8a3412580d6017c02384390e9604940d38270824b01ac3a5805f0872011c09292b5034f13fc2818e16824b13fc035842d086a1d2c25182a709fa017c21c84e7077a023405482f7082102361e880472a0e31b439684108107164c41b406b8186017c27e8439085a10d4559806b09fe13dc273807d0c7e0aa4046808306061cb42a19003077a12bc25d8aa72c8a22dc264884f180d020e04183bd05a60cba046c2a9156601f431f872d25fe150c8ba916b08c24602035c4fd00d613dc396406b80be10e495a84fd109210d4061842d134210d402f8439256a13f44248ab3085a139c27f84f700fa10441de405f89ee10d4035805f085a2acc273807d8a6614c43a5808f255e1cba035c43500be10b421c84fd00aa066c03584f7283207a431f92ff00fa020e396854280fb0c1c06180dd0c02) (q (ReplayFast.packedGroup 6 0x211c14c95a7253641f49e642939296131c068815f05250a6626794b316a10a4e577827f05650a46568828d8a72152456786f1149e021c5f68ad309760a341cc8087149e248c492836115990a365f682dd15a50a2602f843c850b09741288e1084ef36ec49841d390ce0a120d4c98907ce2fec4c441a187ce09da06fc1d32369006e0ce81a1284e0f440d489c5015a006c8ef813700861b4406f41a9826e14040d08199016606a426d8149073d0a166f182851d310a0ea49936d0ad90a061409105065a024a140c31313ed09de1ec8bc084ab0e141bd838f17e1093606189b0839302bc0e44249802e26aa0c4c87b0311048600b8120848f005418a415f8b06057a101c0330405010602084228457077c16a40238042008a0fdc23d00b50766a3e816d0d260f220e8d3cd1c2d06ce0fd83048033000400c41918c86454a0afc58f2589057612783ae821b0c3c1938f4480130024049830d0631035e7f78cf4814b06fc0e58e84810f2d7c02ec0a516c612ec06b8ad500ba2d9c0438b49014a2d8c37283e103b606ca052c0d715aa021c5a4815d00ba2d9c1f0875d018618bc506408780ba035c0ec80c303a2283202ec05d1492021c0528b2b01ae2b540af83b90252511c4c4822b07520434b1483e516da3e1a0afc37917be22a452197170d9a1b2c28c40a580ba42aa043cb4900ba2d8c06b8ad5010e0294595408781ae2b540ae805d15e22d8c1eb8087141a12ec2a4869f2cbe0454115837911525f5407c801909c5021e02e8af101ae18bc56a405d81ae2b540618a0d0ed6021c3b580c3141a035c56a805d0de61ae45f689890aa20f945ac815f0c5d021e5a483d7010d035e02d80d7032106ce2a3965c83235b5c52440d7832202a45b380d7025a247a06bcb6712a25e141f381292842262417780d723be273a0c8c191097a28320c8c0c309762d8a0a9c86310c21e843768153036606420e8c05b01ba29244a8827b2766071ca36942303a25caa0eccb6316ce18940ec411b823653220eccb6315aa2d9c5af8a6f07da076425d9663123e0c045ac8d8b1152243c5a4422b94de2e4456a4227849a3812046c43501190816324946082c73d34337413994060b745a34049809204e209ac049026a04e602182ba826b016c1028605009204d411481e704d104d6006805b040a18141138b99039204d416881d90272012408a83a303de058c1344227840a010c4e642158a020152102c1390092405402d41f78bf2192a0d1c5bb0bdd031e22987f908a90256842915e808f0c6c12a4025801a00945408ba900b6079c30283790582276c5d8891f001a0de402d86050582276c5d88cb105a2123c9c580af144207945c783e724aa2624170839d00022e140a085450a8e088ca4d856e804b079c160805b0c0a02bc04a866d0eda00041ce800d040a4aa41638223045a00945c08a7d018e07dc1c189950512329c9299255272e0cdc2e14025801a016c04a839d03ce08149548223045a08ac16082c70c0a19b43b6874100020de41e88025034607dc1448cb105a2494c92a859f066e0bbc4578047082a0a1c64c804e808f011c2e1402580b6079c16086050cda1db40068025150508160f382c100b61814336876d0e820e741bc800d01b608540e38223057a0f3c53c81f7834607dc64e8b8083ef596c5bd83d9279d068e65c8baa812b079c1bc80af00b600341d182290fae072c04a81a317562dcc50e8a7d0d420f9c52288050fce0814170833103ee0474168420586ee1afc24541f7801a068c5b98a7d00b60e8c04a8bab148a200c44d8805114e0f9c05781e70fae0b0411482c506f2081417e925a834700341bc81f719620b44160805b074608a416280af03ce1f5c0e081c7044e08140d1422780b60dfc3eb41f780b60e8c04a81e70fae0b0411482c5015e003454193cf0b0207dc102c5030a8907de0e081c707a223cc0d141e7815e2e6405781f71d76079c04a81bc83ef003405783ef06f2016c1ce8001039207bc12480af001a07dc1468223276e12e20f7c00d03de284a0f3c0af07de00340f383fd14310726006907b14fd025602d942b03924edc0548379015e003475d84b907de0254168869510d62024a2e41c9996a016a057c05b058205840bd83a300b605ec02a86b9015d05ee160805b02c200340579555015205ec1d98d712c5a0b0402d8161001a02bcaaa849702f64dd410281c927990816a51805a83932bcc0bfc99f17a105ee160805b02c20034057955501524f34138817b02fe2724078417b8582016c13880af01524f340bf939a815f07240bd805b0582125c115822302c2030c00688e3040a09941d1805506821a6405782270d8e527c3b2952e844f00341688bad17622ea41f5924b196102be06783d12ae602bc0b584f92ed1081610280f113160b0402d8161001a072447193cd050605fc96e8bd0840b0b0402d8161001a072447193cd098e4a6c10280eb19ed081616093cd00b6058424b800d0392238c11580cf07a2510c6b8820500b605fca514205840a12b402d800d015e19040b581092ed213e41c88751213d0726006817b0582016c24b822302c255540e4898b14f612b4a5b87ed25c6505c53e41c995060b4443288050fd652dc53d417b801a0b0402d8161170a0034160805b02c22dfc00682c100b605845c08a7503be0e640618b830ec2) (ReplayFast.packedGroup 6 0x94c02c82c8820f041c02b80f1016239d406182b722aa06e48f282cfabc6097403d42b781860964181807b1e9a578a083c05701860824083826104c64554af19538820f015c6d280f080af015c15b40b78452555202bc05b00ae098c815826522aa39d416780af045210cca3b8107006e26ec05b834f17750b3e101816f8b5e479a083c2c1058e034c867805700b639d421991c900b20ffc0578263205600cc13291550c0a1edc3de888f006e47a40e4816f026a2a8c07b81071a7e47847889771231e36d48f142b3806e0d3a02bc05b047a003484582b7056640ac01b93111cea015c0198ec90ba60b2621991c8858b00dc24942b7856e479a159d2a723ce0adc13182b304c6099c30291550582125c038816f03910ade8f2866f04550aceafe8462855b077c0a0944105d90aae0c586a712d10a86150847b08f24602150cefd08ee3be213ad0b91db2120485e424784e2016a0fbc041040d043e33e810e83a30e6401c41c597a2023cb8f41439c0e0aac73d411b8092166203ec07d028d043600082ba81df050c7a5403789f2046c21c843b03a213a40fb86370ede09d41478247006e0a9c0e2841d0b1a16546dd9527059e03bc205830704121b3c086839d24c62bcc095847d02dd00de2198036848f046c27481f7087210ec31b8433048d09d62198439087602f4123d477054e091a0fbc439087618dc30281f700b5091e20e808f04e907de0fb843b087204b41238af284eb191439741f78236190ca8395590c0a10cc21c843b28ee234c0228155056a2bcc94d8793083907461e881d111d22fb20e8c11b087210ec31b843328ee0a9c20e92f32536265c05482c5017a0864b9841c5854e4bcc20e41478c7e4bfa08dc43b01e210cc21d947709f210ec21c84330236030c0a3841d25fe13a4559807c82ff499c747416f9cea05447d74147aeba00e41cc84f915e5044e27481128237046c15083d104ca17f42db81470b2a1b8a0a3c6b30b3d046e0618433087210ec2db936925ce36ec27c858b28c218dc979818902fe14041d383a90026584419b84d1023609dc27481c5028e01f4462854302de478a0bfc18901862bcc43f844682371ae41d44063a536133408d40058c0610ec0bf872d000a13ec06a40058b760aec38f892b259a05fc28b80050b7613849f69282800b16142dd817f0c6a16e40028d7f19ae018c5e8400586e62f7c002417f8e5a18d40fb85b90b76161ca8481d1056a4b34119827517be05fa13ad70f0092233a0fbc5bb2dbd04ce099800483cb107c74541af87a207da0c9c5bf067606da08dc2a7083903be266817d017a185430b895704160a3ca83858d25360a9c94f80ef047a349459b868324de152408640ef84ca2342066ca5f149d01ee03d80ef16ca2d746b5967280f729b40438b5d01de2d940668a0b07322d4c606807a81df29b45a980ef035e03345ae8c0d15e224bc05493e081df0c1c0668c0d010e1c046b580cd14162d74b3f8863108e07945a98f270a162154a6185a52e0221f4aa440cd81de0ab413a8ad3019a2d743b58067032612d459a40ef84ea2b4c06681df16ca1d7c5ae854b1a4259cc0c98861167a2cd437680ef16ae243c5a3869b0e9a0d6428785ab023503be690885f109a0fb43af81df01de4f2c23793d6855b14e45ae82ad0aa22d5c02d827515a61dac0668193166a4de435c87a707722d1a156c27515a62d7429c937910d620245b28d6b10c909d606683d101522d9402d88f101662cd413a93c716b9048eb2c80e102450aa617581128543099421d80f100aa134c21c82a109f21072150c433087210ec302800d09a6590419784c9016622dc1f2813685332ddc6e68b36852723ac59b4291aa7212ec801428d857210cc6c3415582aa091e302800f0c0a0ea41e88221056a09fc35981f68457197c0f1c00d0051075659b827d089907467d082fe82df0cbc1f488b680db0f0479f4029974e2eb44b9802900da1524168406d8152151c5d740299d9a016c036816f16ea079c0148b8304525d3a014ca7f03ce016c0148bac82df3b340b7929880db57845c680a907b22eba014d37910c6229c3f587a10ed60504b25978f2952527c014806d0062039463d416f9d9a02a41f1410da0924ffc8f1400986320024192810c827f091c8284137854230cc8d4845d2329019e0bb80a902ee04fc09b853903aa07442a38411045628240f183d102de0a3426283fb2e56019a146c1d10a8e0754504853902ee104411583d103c619bc0b7c8db010e05bc34285e503ee17e42ff86f906ba250c94d8b5128fa1b146b19488827f07540e885471412078c599813f0e6e0a3209fc1d103aa151c1488a610ebe28240f18087027e4c8c40083f30d8a2d42148c73b03a2151c59981d51412078c146c8fb010d08ae1158a0883a305dc208853903aa283c5b084bd076e2d9414681d105210a361468a70852340fc02d96d11aea323c59c41d194e20744146c399010d074650781e50ed615c43218863114e1fac34283d1207e016c05a8d751696021c1e98b39026e0bb41fd81d116824aa413f82b103f207dca1641d582ee5b5c02d4177949a14e4146829118b205dc50481d504570b745ae41d58de22fb20bbc05b14d6075404388db052605dc95193bf05324a6c425934510125bf4115417781862d743b48a6b02f205dcb7e83f9100a))) (q (ReplayFast.packedGroup 6 0x340412d40e9898e115a04bc06f015e10d445a861b057101be0a4806f012e02bc059805d010a0d5c1e880ab016203a427c80eb07520e8c4528d07174503ae21a81570251025e0a48435012e53b4009409789f201be0a480af01d202cc02e80eb023602ac04284350186025c0a7816102123efc8a28cdf2b661dbc0374109812202bc058805d086a049c084815118ee39b423394ed1cc5049e11e8259103a4e84113410981220f4405780eb01d2021402e80c3024e12ac09f8327056204248e295b5118a063c68191be824f02bc059808500ba12b40618a6515122a3c0d88a530602049c54341618ab24bc4009414f812e02bc0598085086a053c0abc0af016601740428d7506ad053e2ac8129a5e20fd468a409787a202bc059805d015602c4042839f114a274c04b8357029e04a204bc0af01620f44055805d073e22944e980e9016603ac08d8085086a055c29c85430a1205e404b801282af02bc02e80b107a202ac1cf88a513a6055c02a8379015e03a4059805d01d6046c04896e5013612b4061965f13da5a6c40387a9032a0b645684149815e5cc42ca8585015e03a402e88ab036d02160428243078a02bc02e83a307520f440b08229029234ca121c24300ba2f7c14e874f010a10d426384f91ad2345214ec08507a20a7446a84a4853b02bc1e8824300ba2f7c0d68085086a030c35a88d505e64fac12d92b5036e3fca12dc07b0806258a121c0af0486021413885bf0d5e0e1a121c037010b017404280af17be0de4152808500ba2eea042c4c7048602bc02e808525361cb415a855108a611542c2925e810b01742708243015e10d40428499086a498405781ad00ba1c7c8a293eb279a100c158824f087d090e1218055047a10d406e843b085e26cc8a28253137203743bb823884a746248af846722e1090e94d872d0aa202bc97f82b8829305241a1410b871a2422027d69d2112197c4db4049886a012402740d9806e015202ec05d0d72017439684fb01b210d412d84c70216090c15c929b24c1090e02e824304b6085c129898726064f32085c4c70486096c1298303087610d414e8d81004e042c36a8086853b10d4142cd8102b1096e129805a8487090c02e42538876094c10480ae84a7212402e84352de201743588387015d0176142805c823f19349f5405d815e0a7412d805d04a612b408f8a71072e4f3caee8cf510c604a43d087eb114e0ba41568b40823f02bc14e825b00ba094c256811f19ea0fb452783992bba218c09487a10fd6229c17482ad1591047e057829d04b6017412984ad279e293c658837914ce0adc08f82ce856f12b412d8253053a02bc02e93cf149e4cbc430889b0dda217c3f8854b19620adc3b384350dca0b449c39373167e4cc4181851b29910b46b7284ad00ba4f3c4778a4e859f29a49e7805c856f02bc14e80c300f6049c14e80c300f6096c12984ad15fa0adcb2f837512990ade061825315fa096c2569487279e22e214ec2cf05b2096c256829d056e597a167c2d9015e094c0618afd05934fac13d82f10756085cb6f42b7847a030c6b5429d85b2096c12980c3053a0b640618253015e27546ba8afd20d2096a027c0b1009d0a761ca8ac114b9096e12d82d904a6096c142829d11b62b44432880311360fb405784c7169a22f42a6875b16aa35d45a2429d85b22d82142c0c30ede02bc10480cf1032015401b82b504da0afc29186bb1155096e05780c3183a096c10480c304a62c3c1f68ab91836206402a839d006e501c361425b818630741298b0f157202bc03d839510ca201c40087a90ffe1fc42638c010a9a208c6098d7517ea506ca398b2e84a71a5c0574243a08a12d2108c93d2309060e02a819a83030a14a564159847205620bbc5a3252e112a0b7c945096d041e32f85a30421015e11e801700ae066c21c806580ca096412d8e8c80cb395412e917680af019400b402d9a1e09641214017802e10cc33795e323ca015c788802d23ca168c8f3402d820e05bc815802d04a505be11e95df0f761f6c16f80e11ce9015e02b816f231e0ac4815827b23ca578c083823d04a6479c2d1800d1cea09b48b680330406088c3dc83f710f217cc11e83790aee17242e3844b0e0e0f642008a9f18b62f8a0b7d1e500ae578c083825323ce168c01682b4820f01ec12e8e74805b098473a896b2115005e0bb825323ce005c133826123ca578c73a8f252115005e73a801723ca19bc1674017a39201640bb825300020ffc08393a11e9a0a7401b8017005a3c447d791e901c2060c4ff88e7048a422c0c08955221e05bc07d87e30efe01fc6c390ce830700dc8f4829d1f5e0cb48c7417782ee40ac8f385af0306455411e91c91cea10f410182650f6e513c845417782ee094e8aa818387ea463a0bbc05702ee3ebc0248e7523ce472481585af04061ee443c963723ca00dc8f4824f0f6e4a144a0908b0fba0f441d383a906a20d7c1198307221e4b340c141779cea479c8e4902b0b5e080c3dc88792c6e479401b91e9049e1edc942894121161f741d3816f86a20d7c3aa910e820f05dc11e81072056037473a816f00aa479c01b85af23ca080c3dd87db124105be0bb8e75020e40ac13880dd02de094a0bbc107205639d412780c300f6578c02b80f10166041c8158e75049e05dc8f182b70b6613e48f442b7820e40ac73a80dd04a7) (q (ReplayFast.packedGroup 6 0x43c78391c1008e120c8db84ed2375044e27f8108821f017c084d1c101ff46c42399192813b10b48ce4047813a011c735409d8b564702023c0fd020a464c07f8047013903fe08291930902470204ec09d2295011e8e0919301fe46c40239105030a254c8404105a382017c0928435236100fe02491c108fa46ec11c808f19b2024401f85ad001a026c08481052385042607f87472041041627791b701fa103c40b87c1021202a40824109817239ac0228203204104160be8d9b060e549c0eb40ff9e0e4704024850300e202440228699047211f40479635237602e466f947d01fe0c9c140914b030a059207fc049011e02e40be80910b620f4407f84a1059a22943a98d9b220a03f4a7e91b681ff05f4048803f25fe144c29380ff236d015e02b81130cde055469d4057820a044c02b840d0cde043c9f381090b760ac40b180450002046c06a821b0bb6190c08882c7154606440e381cb0551046e33780c300e20422089c10f28aa4f9c14780c30c86044c9688d712846017c08d80b919ea0114863411b822619bc0aa805f0c8635c40968bd10f6a04b422a855315e5037e0b780de82270424337410f844219ba084c6050212016a066c0cd072a0b2a084c4390519041601b866e8207003405b410189f618da07fc0fd2b52366a075c5cb0b9a421a074c5290ab102560069286810b1814137407d828a05c4079832906263fd203cc4732e0e11c46ca905508323d52037c135074101a613d8ced2da90196105820d04520752028c2c504d900b601b827080570124147805d016602ac0168e8f1566014470582b11cca38cc307806500d23a240468017070205fc66f83cf0a3a1c040158e9100de141c6fa406f9d1e00fc68c80372cb100ae024867d1236390cadc802b1be901a60328049005a01740288e0b1cca3a3c0598069002e13b427a84f31d1607943968df503063a4415583211ca901a602484e502fd0196016804900a2382c02e80b1047a003c72a806506064e82028c049005a0174059828f00a201a402f801680d3012474881fd0e8e4ffc6fa83072d8224da028c05d009200b402f8037002e363c746402d811a01bc01684eb09f60124559805d083a10cc024807c805b0214037806900ba0234055828f005a00dc0248017018610cc6dd8051049e41345818dc3085101460249311002e0374033805100f2540c58196331b2501e602480dd209258cc9004051abea370c7e4402d80de01a4024808d051e00b469d80370092005c09585ad01ba01e2016c06f006e012404283d100d201745598c63005a023400b803501ba0e9c1d48307055223140288d23209a413c8238625021d021604280690092023400b8095209a13ec21440958092023411e8017051e5502042c06f01b208f40348049011a005c06e828f010a4c4403cc433012a01e40a88f4f2c663ee203cc04901ba01e4a90878d1e9e413c40b878e810b00dc037c049011a005c0168069206a0a3c825954080d300b402e806900de003c024963b06062f7a037c04900ba00b4034806f04c258ec15283de80df2f1c137406980ba0ac404680b10b7601a410f826321c101a602e80b1037216ec0fa80490156030c104830317a236ec0e68433040a115a016c049018601a403d806f1a76019410c802c80df01bc061806900f60124046801700ba093c007904b1e9e2c0c8268dbb006e10a4978904f2a06144c3c79047101a20e495b406f818601a403d8049011a005c01a805d016602c4037825d049e021415895b9262e06e448e40858092005c061904b160641346dd80370b5a10a497884f10a2604148238c191ffa03fc9d6840e80df030c034807b009234ec0328ec5005901a6046806900ba012404280370162085411e80ab01860a3c0378117041234944a6822f120a0d1a037c049018601ba042c2150092030cb66806f89f654e45794069811a01bc02e80550092036421e8ab318c602ac0588bc704da01a404283370225021606c91d880df01740248ab318c6023405580b30162030c9dd806f006e10f4b66827104de01a42f0820d0996167ca2292772a72451a037c05d016602340248ab30156030c0378fed05620824a9c8bd115e6344c66f83cf24ed01be0428049011a4c4402e823d012a02ac05880c32a720c0c0379674812b012400b80dd2b36458a042c049011a4c4411e8017006a0374986807880df045c1a5822f06c6233a02ec0f1009310ec074805d009201bc3a780af27d603aa02ed6d7015d012605796d7009203a402a808500ba10d425680c302120404079810322b602548ae865f029a585a024c06f009202bc1068691070d040e042805d03e603a402a8109020203cc8a7914d1c9e011c876410180de0124057820b041a03a43a4874300aa070c084808500ba10d409d81030202274c17d83571dde4534240914282130154057805d054a2eea074c04900de1d3c3a1808500ba275a024c06f00ba0f2c042810900ba01bc024868901d24ad42fb86992dca1afc5ef957d010d04260a580ae809310d42e1808500ba12b406183a9126a17dc5f3805d015e012495c40eb80ba02141ab80c309c22f7c07540e987524ca41e5406f815e5b5c03740998b1e176cadf4097818646b40a6406f812e01bc042805d086a235c26380af00de360204bc06f086a22d403780af0572025c04c80e881d7) (ReplayFast.packedGroup 6 0x10ec56c4129804610f207ac661088614948e691fd08ce4822045c289098a12740cd808b025203d40114005800a10aa03cc00500f101961e88064833f00142ee419b800a504a031c00500c506561e88298831f00141f74185800a0e6a0c1c00503dd04e6002813882ff00140de417b800a0b8a035c00500d505e6002840882eb0014203417387a2477a060c005018105c6002879282df00140b94089800a0222030c00500c105ae002927e80e300140384169800a1eb20b3c0050515059600284be82c700145204161800a14420afc0051d05055e1e883a482a700142584151800a41d20a7c005078505360028a04829700142fa4149800a0a9a0a3c0051819051600285028277001420c4137800a2922098c00502cd04ae00296388253001441b412787a205aa08fc0052ae904760028b98821f0014b5e4109800a541a083c0052ab103e61e888d481e30f4445240bb800a02ea05cc005017102f600280bc81d300140f540dd800a289a06cc005145d03460028a24819f001451440c7800a278a061c00513f902ce0028a068163001450040af800a27c204bc005146902360028a3680bb00145014055800a28aa028c0051411012600289f4808f00145074039800a27e2015c0051461008e2668005809203c400281e90166025a002c0050072008c1ce80d900aa00ac02480c31566014402383c526962becac64047800a01440118039073a011c06c804907165632028c023000a00e41ce808d008e030c06e8c0b18362c3c31088fe807300e40238023000a015411e805d0092030c1d18465060e1aec35c86b307a2191c1c38ca726364c3c8118893232900e6061802b0046001402e88b7011a026c1bc8051073a00e4264876504250146011800501b20174057937d004600142328050811b011c06180051572008c52d80551576031c04680470046001402a80c301b22ae455d8a5b0b7e50b435a80b0818f1acc35780b195121af455e408d808e030c015975d0092008c00280d900ba0a24212891718ea191a023c023000a015434c83790056030c02384bb14ba076c2a48aad0ed60a0c55f4047811a011c01580c309763042046c0470046001402a808d06f200ac06184bb2ce608dc61086b91311023601580c309762c52023c023000a015434c80d906f200ac02480c3011a12ec6a78417008e2c22046c76303c2008c00280550d32017404d83790a9215b4141886302a6229c08e86d9000a00ac25d802301862f341ce86c8808f1d8c118400580460ea400282c900b5001601183a7019e003c1d4808d00ba00ac0238005030211cc02f8990800b008c1af804918c60f44061803704ee0014063404780b6008c1d380cf04660f44046805d118a02c406880e30092097402340d18046003c1d4803702620a8a067c0cf00922acc631802307520e9c046805d0142311407c84392cf605940588136818f030c6dd8c612fa902c601580c3148d0236033805b0056030c03d84bb0056030c42980d10092017403d808d02be02c404d802314d62b445b08769032e2ccc00089870b220ad430d95a3055e154439640b18e022934061807b0e02008c1bc802b00925b940588ab30976189456883ed137e1b84a368ac28163030c03d802b09760034593409d81c6097401f4023804605ea04bc02b018600342de8296811b12ec4a540238056008c04e805d0166023415880b1018e025c024805f1a25031e25d838b2a6102c6577802b018613241c6975c811b0274083805d0166008c0158049018602345e882b51a264a6c08f8a46815716ec303409d809203c405580b125360274024805f17a102c604e802300ba02cc01580490186017c57985592b6a02c2055c04901e2017c04e802b0092030c05596cd0512031c934807a818f4ad415881688157030c011809d0ede031c0248af317a2156407484510a5602ac0d190448163291c68940ab815602c4024820927761c946319477084e2964a6740c7809202cc555409d818e5b340248c63018e180c9dd809d0056043c25d81090d05043e0638603013a030c4a681098f4a10cc10240c78056030c43f4023818e041c01580c3013a21fc4c380490b22008c06883d102be5b34b518209075a180c462861b26b20abc37741078056030c14840c78056012406384b50aa2020c0e28c2317a1031e0d6802b0092020cb8f8af317a202c42a88147018e568c2138d130056030c0ba8afa820b0a848ba40e381c6397c21a810481c7038c0948dd681c7049c01f810501c63814736805f1cbe0fc409540e39cda038c731810508ce10d472f40e3820e038c7278045024e00fc08280492c6a023c05c865f103a04b403d83ad2a71041e08280490a05038e082804901c6140c71740e381c638640848e6d024e041c01f40e380020984071819f1302397c0878e2e8213049c084412b885e3982094c4811cd9049e21d8104823700dc06a41059cda046c7368e6500be0412092c66f00f5046e72f84731cc9044e18b80908213042411e819b000239b472f81fb021e38bc15884811bad043e73682730572119c0268e62821300fc1288e04820b11ec6eb40ff8b52168c81140af80920a2204ec02b01860744bae402b805602ba01fd1c1020a464c0238481007e3c1a023d1c11cd6011c81085af01fe46c40ae809c808f011c8e184fd0211011e08980910212)))) (q (q (ReplayFast.packedGroup 6 0xa3c02f842f0c9e019c00d82b5057a0504337842f0116009201ac02f051e0094009866f07520c1c1d38351001e10bc0ce805f0142334cb33804300c2013401a40618026019c0ea8404809b193c3e190970fb23faa021d6670c9e08e401a87c3008617ccaa480eb08ce424a021c8810f8208047f184671fc100d63278e1d11021f0410089271c0d00be009805a804b017c10d80250bb6179411197a90026003402d8643006e35c401a819104fe09ec158802f1152078421d81af252a015c9688109134e08740d480e50eae22fc0684035804a00d4009843b0266015a01ac05f0436004c11980250c8635c40f0819d0876015c4b68043006a093c0a64043808a233c7a64035a01211cc8094025833a004c9c5805b001a19bc256805f0436088cbd480251152013401a8b13228a0ac40214035a84600d2026c1e10026016c95a821104ba0ac411c80438322163497940359152021c0338d5b1ac6596c59d40258cde004c3218d712716016ca62805f04365ea411a823300de00d40219423004a4ad415a8cf5253602d40b98d151a520a7a012d38b284603cc0f0821b0466190c6b894c52f52004c0228c2f119e064c0268253065a2cc401287110421010e00982330c8635c4a628043008a233c02691448087003458940358026190c6b894c500be086c119806f2e5619bc25697a9013604b401a88db17be033406b92b50146336ca0182ce806b190c6b88045006900be0dd924c804b2a3c06c80731671004e012801300e24ec400dc01b008601c40cf4013804a017c01297a90c0a5cac321866d033a025404293b1008a004c272802f0ab2043c035402f805e02549d880250c860934302866d033a021400984f912b20184272817d025a154c0b981e101e64bfc07b8031228a094c1968d9b22ba07148ab4013804a09341048045028a088c0b4875727ce5ea430294c52e5612b4009812d015a51f47df80cb177e25bc342857102e64ca40d988631a06242c09f88e48027011411e81d7021e070c0094095804a18149f3842f033a190c336800d005e08f432780e703aa13a405380bd016e00041d6929b01ea110c009818b012902de01280bd2f521814b95802f047a193c0d1852f0026150c1ab81d701e9029e01286052e5605f41fd8d2725fe029c04ac443001a00bc11e864f000202543308d8f0a4a4742053c7d70745025601785a30886003411e864f060e000433080f51b1e069423591d6806b04b405c4025812a00d49f384ad004a181413092a90002528410681cb02ae07940734035812a074401a83df255500d60f081e5047a193c930819d253609d401a915d052a3bc201ac60527ce0784017823d0c9e3b2c01a842f014e24e477940a7806a1814765802f047a193c24080e12ca2459a04ad3b127ce12b415d802480ff3c7478684671e4100be9f3843500fe18149f3828f005e08f405b91f5018210bc0538095028a550482c4095847a0ad413080948183181403f819d050902de302807f033a08e494d82b9014f067494d807f285600bc97983ad2a4e039a03fc6050cde12b4012802f8c0a08f40ce80c104724a6c053809b090607ac05b84830136396485d969d22fe45f401780e103e201fc282850d0eea03f407940b7ad3a13b48bf40a7833a18140608239253602dc9d88209041608340f4817d035a07ac72c8efb217601c497980f3007e549c0189187038a029c8be811121e907ae09681e9833a18140608239253602dc9d8820b0572043e04780b8818302dc9d8820927ce18148c2942b021e3cfc060803f025a19b40eb8356821f02dc3028e9d230a4ec410480e1021d02de05b81e5886a4f9a05bc1e50c0a0034b4e80b70435079612693b0812b08e490690e9243a025485641e183c2395409d84351ca1049613892b50249078609d8e51095a017c1d8413b9cb604ec23e8e56827707940f0813b1e010796206908883c31034844840d03ca07a40f0847d1cae05140718e2d0536183c35685ad081e2044443975109f239720f4ce510902375423380751ca5079600680f31c0639444ee80e283c3193c32f82191cb1076e0478c2283af082c92b80b8819f47ec067416b85b205aa0eac4f7093904862d89700803f007c1244021804204820e8cbdb285101364c0804c838f003c151415b8976056a0e2c5ab1ded029e19680a68387147418441bd931a016a0ddc4ab1aa204d41248904828303d420240bf81420ad415d863d057a022ebd482cd01150076aee8863114e1fac3b183890282588405f833f00390676262833c81ff03fc03d403b813a00ea005c2c30dee072c005416b85ba014207fc2dd015d02ce098807b0256021c16e80ff02d602a40578621016503fe0ef83930cbe32ba01dc03b04f604e403d803f0cce197c33280e3057603fc811809b04061efc40a819d081a05ec054806702d61b9438e419d81c600fc4589194807701ec99582b12b1a00fc32f91951e1200ec07180e10fde541494d919f091a0d4a0ccc1a1044a49da06bc8a917be28b406b413391b612f40a54109806e10e4073843904360424080896d0265040621c8100821310e408086050872086c2fc804325a21d0c3a28109047635c41d041338086176c302819d033204cc4bf855b118e0e820bbc257259650d40bb41b1aef62c0a077c2bd115501060dd804101dd068ea9392f28337) (q (ReplayFast.packedGroup 6 0x2c4a026c1fd08bd012618e8048808f028401cc00d00e2030c01c804700a6021c1cc81df00c201fc0a7809300ce338a01cc0530072002c054807b0ed2019c02681970216027c0284039815201a4029807b010e016c0b5807b279e0b7401c83d707720172013c001069d003e000800e803b0a4c0ca40158bae029404c4001802a0004013802f048d005600a801d0002009c138401d80025b7c013807700aa014c0a58015256a02e4028805d095a4f3c1eb814f015202ba00ac001000f006c15d4001800e000400a801d017a016a00ec339000204d408a8117016e09f49db805700aa014c454808900ee078412280510162053400e4015800e04541118015041202dc00c808982d20154029877900ee02c416c802a80ef0b5c038c2dd00f500561118007022a016c1318169012e09ac04a8779009d001e27d84ff00e200540038ff301822f7a00ac0150015001e005801509f613fc03888b509d604d4044812f0752098400393b704f201da044c4fb09fe01c431b81350372002c280808d011222d431b849f01b64edc9e982611ee6074c3d7825d07b502f6013826e8167028413780b2811b140439640858412002a036c06d05ba052a03ec0010015008e217855100450096012843b001a016c1378223045200a403cc04f012e028c08c8094804b0094006807900b6098c03e955516f21e8c107824a80fb01f40424079801a00a403c8c392c7501e605f800d00f1021605e971e80fb0034014843900be10d403c8cbd02a213040914079ac7600a2012c05b04e200941344075827e00d2024c3230121010e1a2807d001500261a58009001500d606a800a801f12ac1a7800b801e032403a8079006a0124005808501ba0f5c0b0965e8017010c00540359312003c064807500f2031c9e780a90042036413d8034801f0b74007406184f60082021c0c906f22eec114806504d1003e03a80790086003401482d700f60184007903e80c30de40468060801f003c042c0850043008415c40c180ca0f7a011cbe5004502fe0068b7904d6555205dc23d2a8102e6b1d8124804f10ec01340158a02005205bc0030571003e00781988077003c01d40b3801e02ca055c00f015501ee007807a80c7003c03140ad801e08aa053c00f03c500a600780288147003c0c7409b801e061204bc00f0391025600781828127003c09c408f801e05fa046c00f0189022e0078178810b003c0ba407f801e059a03cc00f019d01d6007815e80df003c0a4406d801e35aa035c00f039901a6007814680c3003c1be4055801e04da029c00f0261013e007811c8097003c3b74045801e025a021c00f00a900ae007802a8063003c58b4015805e003c183800d00b6059400a975718ae0f7200ac00f001a059402d83070062005421d8a9516f25aca018d4a307b90056007800d02ca0b0400a8145023e01145514015801e26cc02d823d03c60034021822b00a600c4217804b127e005409d8efd01c2013a029c30709f62de47f94043860e4a44b4e4031ad22061c193971e805f003c0f3402180060ad2005c00f0255000e00180a9020e000c1588045154603e438f4003801e017c0058209008a01c40108091005e12b400182911a25000e0dc8261007e492c0718003008600c407285a3130900be005820d0562011401782f900c900be232800f005e008402f800b0412014c034862506fa0182034cbbb2299014e007802f0042017c0058209008a01a41be862523660ac45778022805f008402f800b04120114029802f04aa01a68a28fbf0aa6043a029c00b00d2098402940698042017c005820904aa01860ed914480a7008402f800b041200bc03a8255228900beb65800a8007000c92490828043003c02980ad001608241588045005e2bbc0108c27024e2efc0a4806908ea01840d083e707b20b7406e4061801e01841fa83d32f260b7406c40698aa6137c97a4061801e023416e8bf8805f014c005820d056205b40174053808a02e414380528017017c158800b036e3d342c18aef0046166a005c00f05622bbc02280710015008e00780228017085c005905b26fa04a202bc0f106dd014e0078153047a070a01cc04d001e0b6416b8038809b003c07f402f83b201a4a18822d1a19009e01380710201009e0808439006e2a84219802709f6359c330841d031200bc23b8052804f04d421c802709f6107404782b50175009e27d8439006e2a842198027009a014c02b84711d31015e0ae84712411014e73d815d23a1013621c811500f240c2013c439004e10e401b8aa108e610cc21c8477005f39dc0ae91cc804f11cc23b902c804b003c11185e50392078c08e8769045222fc0c140138622024a007c01300b600bc012800f00a610e4007c66f086a19bc147802f004a004c3278aeb02b209740b780e1001e3b0c3ec842f00fd003e0138013001d009e0178027009a009467b4027805e0094009805700c2097c03588b5010e1b5427c802680d710d4026406180ae013401780250026193c030843700da0964070816e80c3009421d815880af0094017804d086a2baa026c19d00ae00bc012801302e22bd2017c19d005e4a6c01282b8806b0f6406e4025804a055401a404388e641e201ac02f002619bc01283a7001e10bc02f803506ca010c4c8818108fa02fa021c66f033a0094009800f005e0e9c01a8cd306ca) (ReplayFast.packedGroup 5 0x2401c401783fa002402d800b000e0034013824f04a206040e78e490b5e00f407d82070f7e1e6c15d80d5002e264423e84f90c79005e6d4817a8027015c01b824f04a20132008c027156a01dc01b80710cbe004a004c001002207f4013802d00110046033808d00ce009c008801b01aa00dc00b807f1cf600cc11e8307001a07fc3dd87db011647d488b8fb501f61efc0f6802f075a10bc8e883ff00b215f43bf848d088a0202008c07f002e39ec033830703fa3c640708011006e09945508241211d004600b807f1cf63c640708033047a019c183800d03fe1eec3ed91f5011620ac00840178002024401f823d00ce0c1c0fe807f00825bd43dc88790f6e1f742d780271be638fc07d8017010e00dc73c80e3028602b432f83ad011239cc306844b0be615e41ec82e6811339e4a8295491ce1005e01f807f002e022423b84f91ced0246033808d860e08f4449403f801a02ec01f408980ce021e01380d4807f019c013811b010e019c03f802701aa022401f84f923dd00fe033807f004e445401f823d060e16bc0c58cee811701fc11e80172bc6039416f408980ce009c06a84f900fe08f4033830703fa0104b7a87b910f21eec3ed808901160034b1b808d085e4732046c65f0e2a05da045d6371349022603f823d002e0394490408780fe07f4048813d00ce009c06a86990b5e0de401b8fb303ba3eac11e830700825bd43dd87db12420394217801680ff000402f81fd087209b4111800d00ce0e741bc802701aa491434c80290ed2025c02796190129019e005802703fa019c00980370002147a009c02703fa23d401f8501002501de188811280e3009c88383291f05019e0fe85e52029013601386688027009c1958012804f009c02f804d03fa069a026c02700be009c21c81fd04e20aec0174049820a0a8407640278092009c02681fd006e0daa026c027009a002c000805786aa093c071404d80020134013805700150136013800b009a00040fe8355013a00fcbcb805d8cbe01ea026c027001a08f4000804c809307f40078027001a00040244027804e10cc21d9477060e003402e4027804e019c0fe823d00a201c404594fc80e307f40138991013a019c0c08337119a1c4419a8307001a2a840fb87bd111e048412782511d25019e0fe80692569009e01c8307001a009c0338265276e10ec02e4027804e019a034c0010565019e01c81fd04e200bc0fe8271066e170c1368335259a008415f80ef179e008e025872d0046154461189a880bb4ffc0378016809b01340054057801a00dc026d541009901461af8046801f00dc0074027806e07f4013404980160124079832903fa))) (q (ReplayFast.packedGroup 4 0x18403882bd057e006c011807509f23fca011c04d006603a40d6804a803710d4024401980120784042803900aa014c05082d904ba09140398765117e00ac00bc0190041004e000801305ea005c0018e130042006c984809a803713dc04184fd086a06ac0c6872d01be058c16e8030802f015c009c00100fa006c00980170042017401c83a703f20282009c07d003600ec02c8021259a00d4028801304da010c011805e808700d401081bf038203a416680b500ce010c031893b08a206d202fc01300be0afc15e856480bf01f4b6f405180a20e9a02ec0ef04d900ee02f8058802300ec010400983c200240088cff04e20172024c04909ee5c7a005c06900150056183801480e30c1c059403b860e00ea003c0070361019ebd3800a80b304340054057860e476200cc0190015013618391be808745a40054041860e2de201fc30717bd00f6135800a80670c1c2ea402d8f46002a013c8e10015006ea16800a802f1acc0054013873a002a008c007202100268098007800207f400380270085001e0008009006e10e4003802703fa066a004c009002601ec00380170a02004200bc0010012004c03d8007004e07f41ea4013800e009c0fe824f04a2004c280801b077e178c5e5843909023052003c00900b6009c0fe800b000e00b408d8016805b) (q (ReplayFast.packedGroup 3 0xb4069802704d1001e000826f04460034014803d00f1000e00080a9004900060008009006e0024003800f0b76000c0058075002600441d940138012001c03580ab00c20052007c009000e003a005c00b010a0024003800300da0eca005c009000e002a008c01d07bd001e00080110012099c21d82650576002421c9731276e4bcc003401185ea002401b807d087610cc01c81c7047e51dc037400980120de40088013007e08a4937401380120de40088013002e0f7a009d2b504e200e2004c0010011004613780468013004c00c800903c2018400d80650072014c00882d900e60f4c022401b8042004c00c80090006) (ReplayFast.packedGroup 2 0x30002016a001c001005e000400285e5012e003400384330876000c020804f28ee023c05186a1065e1bfa002c001005e0004053800d04de08a416e8004800f00040178001000e179400680290012013c001808f02b6028a004c001001a555408181bd003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38942 : (runProg 6 (evenMask 217) (s38942,get4 s38942 0) p38942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h68 h87 h88 h94 h96 h100 h102 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s38942 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,Z7224,(R u1 Z3 1)⟩,⟨Z886,Z4771,Z7778,Z886⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5832 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2686,(R Z6751 u68 68),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z201 1),Z3800,(R Z7350 u94 94),(R u1 Z201 1)⟩,⟨Z1057,(R (R Z4950 u76 76) u124 124),Z1057,Z1057⟩,⟨(R u38 Z1943 38),Z6104,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2926 49),(R Z6859 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4052 u76 76),(R Z7582 u94 94),(R u65 Z434 65)⟩,⟨Z1285,Z5137,Z1285,Z1285⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6348,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3177,(R Z6984 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z678,(R Z4400 u107 107),(R Z7683 u118 118),Z678⟩,⟨(R u32 Z1399 32),(R Z5348 u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2524 49),Z6604,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z7104,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7245 u94 94),(R u65 Z25 65)⟩,⟨Z915,(R Z4797 u124 124),(R Z7817 u118 118),Z915⟩,⟨(R Z1788 u36 36),(R Z5872 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u38 Z2761 38),(R Z6772 u68 68),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u38 Z263 38),Z3854,Z7379,(R u38 Z263 38)⟩,⟨(R u24 Z1088 24),(R (R Z5000 u76 76) u124 124),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2007,Z6156,Z2007,Z2007⟩,⟨Z2978,(R (R Z6883 u68 68) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z480,(R Z4120 u76 76),(R Z7603 u118 118),Z480⟩,⟨Z1301,Z5200,Z1301,Z1301⟩,⟨Z2317,Z6460,Z2317,Z2317⟩,⟨Z3209,(R Z7007 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z715,Z4496,(R Z7704 u94 94),Z715⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5407 u107 107),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2541,(R Z6647 u118 118),Z2541,Z2541⟩,⟨Z3434,(R Z7122 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3704,Z7269,(R u1 Z45 1)⟩,⟨Z973,(R Z4893 u107 107),(R Z7852 u118 118),Z973⟩,⟨(R u38 Z1873 38),(R Z5996 u68 68),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2840 127),(R Z6810 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z299 u102 102),Z3881,(R Z7436 u94 94),(R Z299 u102 102)⟩,⟨(R u87 Z1171 87),(R Z5055 u76 76),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2050,Z6207,Z2050,Z2050⟩,⟨(R u63 Z3019 63),Z6907,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4191,(R Z7632 u118 118),(R u15 Z518 15)⟩,⟨Z1330,Z5246,Z1330,Z1330⟩,⟨(R u38 Z2356 38),(R Z6523 u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3248 127),Z7035,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4680 u107 107) u112 112),(R (R Z7730 u94 94) u118 118),(R u79 Z744 79)⟩,⟨Z1490,Z5529,Z1490,Z1490⟩,⟨(R u113 Z2577 113),(R Z6703 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3496,Z7148,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7304,(R u65 Z126 65)⟩,⟨Z998,(R Z4920 u76 76),Z998,Z998⟩,⟨(R u38 Z1927 38),Z6056,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u24 Z2874 24),(R (R Z6830 u68 68) u94 94),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u24 Z365 24),Z3986,(R Z7472 u118 118),(R u24 Z365 24)⟩,⟨Z1235,(R Z5084 u112 112),Z1235,Z1235⟩,⟨(R u106 Z2119 106),Z6259,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3124,Z6945,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z631 15),Z4268,Z7652,(R u15 Z631 15)⟩,⟨Z1370,(R Z5309 u112 112),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6563 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),Z7072,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4735 u76 76),Z7748,(R u15 Z765 15)⟩,⟨Z1510,(R Z5592 u107 107),Z1510,Z1510⟩,⟨(R u113 Z2636 113),(R Z6725 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3559,Z7178,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3619,Z7228,(R u1 Z7 1)⟩,⟨Z901,(R Z4780 u112 112),(R Z7792 u118 118),Z901⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5853 u107 107) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6756 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z221 65),Z3814,Z7354,(R u65 Z221 65)⟩,⟨(R u87 Z1064 87),(R (R Z4975 u76 76) u112 112),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u38 Z1948 38),Z6124,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2940 113),(R Z6863 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4068 u76 76),(R Z7587 u94 94),(R u65 Z446 65)⟩,⟨Z1289,(R Z5180 u107 107),Z1289,Z1289⟩,⟨(R u106 Z2187 106),Z6412,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3187,(R (R Z6990 u94 94) u118 118),Z3187,Z3187⟩⟩,⟨⟨Z689,(R Z4414 u124 124),(R Z7687 u118 118),Z689⟩,⟨Z1404,Z5355,Z1404,Z1404⟩,⟨(R u113 Z2528 113),Z6619,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3355,Z7108,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z7249,(R u65 Z32 65)⟩,⟨(R u87 Z948 87),(R Z4822 u112 112),Z7827,(R u87 Z948 87)⟩,⟨(R Z1817 u107 107),(R Z5963 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u38 Z2770 38),(R (R Z6777 u68 68) u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z275,Z3861,Z7392,Z275⟩,⟨(R u24 Z1092 24),(R (R Z5034 u76 76) u124 124),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2028,Z6167,Z2028,Z2028⟩,⟨(R Z2989 u42 42),Z6891,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),Z4136,Z7612,(R Z484 u42 42)⟩,⟨Z1305,Z5205,Z1305,Z1305⟩,⟨Z2329,(R Z6488 u118 118),Z2329,Z2329⟩,⟨(R Z3226 u94 94),Z7013,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4508 u124 124),(R (R Z7710 u94 94) u118 118),(R Z721 u94 94)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R Z5413 u112 112) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2545 49),Z6660,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,(R Z7127 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,Z7274,(R u65 Z69 65)⟩,⟨Z978,(R Z4901 u124 124),Z978,Z978⟩,⟨Z1885,(R Z6008 u68 68),Z1885,Z1885⟩,⟨(R u127 Z2849 127),(R Z6815 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3886,(R (R Z7442 u94 94) u118 118),(R u15 Z318 15)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5060,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2066,Z6220,Z2066,Z2066⟩,⟨(R u63 Z3037 63),Z6914,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4236,(R Z7639 u94 94),(R u79 Z555 79)⟩,⟨(R Z1337 u94 94),(R Z5256 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u38 Z2363 38),Z6535,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3253 127),(R Z7042 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4696 u112 112),Z7734,(R u79 Z750 79)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5563,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2596 49),(R Z6712 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3503,Z7154,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R Z7330 u118 118),(R u65 Z130 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4925 u76 76),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u38 Z1931 38),Z6064,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2880,(R (R Z6835 u68 68) u94 94),Z2880,Z2880⟩⟩,⟨⟨Z383,Z3996,(R Z7486 u118 118),Z383⟩,⟨Z1262,Z5103,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6268,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3138 63),Z6968,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4296,Z7660,(R u79 Z645 79)⟩,⟨Z1381,Z5327,Z1381,Z1381⟩,⟨(R Z2475 u44 44),Z6572,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7076,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4747 u76 76) u112 112),Z7753,(R u79 Z786 79)⟩,⟨(R u32 Z1514 32),(R Z5640 u107 107),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2654,(R Z6730 u68 68),Z2654,Z2654⟩,⟨Z3572,Z7185,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,Z7235,(R u1 Z14 1)⟩,⟨Z905,Z4785,Z7800,Z905⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R Z5860 u107 107) u124 124),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u49 Z2717 49),(R (R Z6762 u68 68) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,Z7361,(R u65 Z232 65)⟩,⟨(R u24 Z1077 24),(R Z4979 u76 76),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1984,Z6135,Z1984,Z1984⟩,⟨(R u113 Z2953 113),(R Z6868 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4098 u76 76) u107 107),Z7591,(R u65 Z452 65)⟩,⟨Z1293,(R (R Z5188 u112 112) u124 124),Z1293,Z1293⟩,⟨(R Z2214 u44 44),Z6436,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3195,Z6994,Z3195,Z3195⟩⟩,⟨⟨Z693,(R Z4448 u107 107),(R Z7693 u94 94),Z693⟩,⟨Z1408,Z5362,Z1408,Z1408⟩,⟨(R u113 Z2532 113),Z6627,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,Z7114,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R Z7255 u118 118),(R u1 Z37 1)⟩,⟨Z953,Z4835,Z7831,Z953⟩,⟨(R u100 Z1850 100),(R Z5971 u68 68),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u63 Z2808 63),(R Z6783 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z285,Z3868,(R Z7397 u118 118),Z285⟩,⟨Z1108,(R (R Z5047 u76 76) u112 112),Z1108,Z1108⟩,⟨(R u38 Z2033 38),Z6184,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2998,Z6895,Z2998,Z2998⟩⟩,⟨⟨(R u106 Z495 106),(R Z4168 u107 107),Z7617,(R u106 Z495 106)⟩,⟨Z1311,Z5223,Z1311,Z1311⟩,⟨Z2343,(R Z6499 u94 94),Z2343,Z2343⟩,⟨(R u63 Z3232 63),Z7019,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4634 u112 112),(R Z7715 u94 94),(R u15 Z730 15)⟩,⟨Z1454,(R Z5417 u124 124),Z1454,Z1454⟩,⟨(R u49 Z2549 49),Z6671,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,Z7133,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3737,(R Z7281 u118 118),Z88⟩,⟨(R u24 Z983 24),(R Z4905 u76 76),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1911,(R (R Z6023 u68 68) u118 118),Z1911,Z1911⟩,⟨Z2860,(R Z6819 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z335 79),Z3918,Z7447,(R u79 Z335 79)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5069 u112 112),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2095,Z6231,Z2095,Z2095⟩,⟨Z3073,Z6922,Z3073,Z3073⟩⟩,⟨⟨Z579,(R Z4246 u124 124),Z7643,Z579⟩,⟨Z1341,(R (R Z5299 u107 107) u112 112),Z1341,Z1341⟩,⟨(R u106 Z2380 106),Z6543,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3258 127),Z7049,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4712 u112 112),(R Z7739 u118 118),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1499 u95 95),(R Z5579 u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2608 49),(R Z6716 u68 68),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3519,Z7159,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z152,Z3771,Z7336,Z152⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4936 u76 76),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R u38 Z1935 38),Z6087,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6839 u68 68),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4020,Z7570,(R (R Z402 u68 68) u88 88)⟩,⟨Z1268,Z5114,Z1268,Z1268⟩,⟨(R u106 Z2169 106),Z6283,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3153 127),Z6972,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4302,Z7666,(R u79 Z656 79)⟩,⟨(R Z1389 u95 95),Z5335,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2479 u44 44),Z6580,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3317,Z7081,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4751,(R Z7764 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1520,(R Z5652 u124 124),Z1520,Z1520⟩,⟨Z2669,(R (R Z6737 u68 68) u94 94),Z2669,Z2669⟩,⟨Z3589,Z7199,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7239 u94 94),(R u65 Z20 65)⟩,⟨Z911,(R Z4793 u107 107),Z7812,Z911⟩,⟨Z1782,Z5867,Z1782,Z1782⟩,⟨(R u113 Z2744 113),(R (R Z6768 u68 68) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3845,Z7369,(R u65 Z239 65)⟩,⟨Z1084,(R Z4994 u76 76),Z1084,Z1084⟩,⟨Z2001,Z6144,Z2001,Z2001⟩,⟨Z2965,(R (R Z6879 u68 68) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z462,(R (R Z4108 u76 76) u112 112),Z7596,Z462⟩,⟨Z1297,(R Z5192 u124 124),Z1297,Z1297⟩,⟨Z2302,(R Z6452 u94 94),Z2302,Z2302⟩,⟨Z3199,(R Z6999 u118 118),Z3199,Z3199⟩⟩,⟨⟨Z702,(R Z4464 u124 124),(R Z7699 u94 94),Z702⟩,⟨(R u32 Z1413 32),Z5396,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2536 113),Z6639,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R Z7118 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,Z7261,(R u1 Z41 1)⟩,⟨Z963,(R Z4879 u112 112),(R Z7842 u118 118),Z963⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5988 u68 68) u94 94),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2823 63),(R Z6792 u68 68),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3877,Z7424,(R Z295 u102 102)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5051 u76 76) u112 112),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2040,Z6196,Z2040,Z2040⟩,⟨(R u106 Z3010 106),Z6900,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4184 u124 124),(R Z7628 u118 118),(R u106 Z505 106)⟩,⟨Z1322,Z5234,Z1322,Z1322⟩,⟨Z2348,(R Z6511 u94 94),Z2348,Z2348⟩,⟨(R u63 Z3238 63),Z7031,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4644 u124 124),(R (R Z7721 u94 94) u118 118),(R u15 Z737 15)⟩,⟨(R Z1469 u31 31),Z5518,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2570 113),(R Z6695 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3489,Z7138,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,(R Z7290 u118 118),(R u1 Z92 1)⟩,⟨(R u24 Z987 24),(R Z4916 u76 76),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1922 u102 102),Z6032,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u24 Z2869 24),(R Z6826 u68 68),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3958 u112 112),Z7452,(R u79 Z344 79)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5074,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R Z2107 u42 42),Z6248,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3094 u44 44),Z6934,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4259,Z7648,(R u15 Z619 15)⟩,⟨(R Z1364 u31 31),(R Z5305 u124 124),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6555,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3265 63),(R Z7057 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4728,Z7744,(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 Z1504 32),(R Z5583 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2623 113),(R Z6721 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3546,Z7171,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3794,(R Z7343 u94 94),(R Z166 u36 36)⟩,⟨Z1048,(R Z4944 u76 76),Z1048,Z1048⟩,⟨(R u38 Z1939 38),(R Z6095 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2914 49),(R Z6845 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4038,Z7577,(R u1 Z411 1)⟩,⟨Z1277,Z5130,Z1277,Z1277⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6308 u94 94),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3164 127),Z6978,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4308 u124 124),(R Z7671 u118 118),(R u79 Z660 79)⟩,⟨Z1394,Z5339,Z1394,Z1394⟩,⟨(R u49 Z2515 49),(R Z6595 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3322,Z7099,Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4765,(R Z7768 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5706,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u100 Z2679 100),(R Z6745 u68 68),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3596,Z7217,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R Z7225 u118 118),(R u1 Z4 1)⟩,⟨Z887,Z4772,Z7779,Z887⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5833 u112 112) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2689 100),(R Z6752 u68 68),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3810,(R (R Z7351 u94 94) u118 118),(R u1 Z206 1)⟩,⟨Z1058,(R Z4951 u76 76),Z1058,Z1058⟩,⟨(R u38 Z1944 38),Z6107,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2929 49),(R Z6860 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4056 u76 76),(R Z7584 u94 94),(R u65 Z437 65)⟩,⟨Z1286,(R Z5168 u112 112),Z1286,Z1286⟩,⟨(R u106 Z2179 106),Z6404,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3182,(R Z6985 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z683,Z4404,Z7684,Z683⟩,⟨(R u32 Z1400 32),Z5349,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2525 113),Z6608,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R Z7105 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,(R (R Z7246 u94 94) u118 118),(R u65 Z26 65)⟩,⟨Z917,Z4798,Z7819,Z917⟩,⟨(R Z1789 u36 36),(R Z5956 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u38 Z2765 38),(R Z6773 u68 68),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u38 Z265 38),Z3858,Z7380,(R u38 Z265 38)⟩,⟨(R u24 Z1089 24),(R Z5001 u76 76),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2024,Z6159,Z2024,Z2024⟩,⟨(R Z2986 u42 42),Z6886,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),Z4121,Z7604,(R Z481 u42 42)⟩,⟨Z1302,(R Z5202 u107 107),Z1302,Z1302⟩,⟨Z2318,Z6467,Z2318,Z2318⟩,⟨Z3215,Z7008,Z3215,Z3215⟩⟩,⟨⟨(R Z718 u94 94),(R Z4500 u112 112),(R Z7705 u94 94),(R Z718 u94 94)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z5408 u112 112),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2542 49),(R Z6648 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R Z7124 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R Z7270 u118 118),(R u65 Z66 65)⟩,⟨(R u24 Z975 24),(R Z4898 u112 112),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1874 38),(R Z6000 u68 68),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z6811 u68 68),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨Z300,Z3882,(R Z7437 u94 94),Z300⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R Z5056 u76 76) u124 124),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R Z2055 u36 36),Z6208,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3023 63),Z6909,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4192,(R Z7633 u94 94),(R u15 Z519 15)⟩,⟨Z1334,(R Z5252 u107 107),Z1334,Z1334⟩,⟨(R u38 Z2357 38),(R (R Z6527 u94 94) u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3249 127),(R Z7036 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4684 u107 107),(R Z7731 u94 94),(R u79 Z746 79)⟩,⟨Z1491,(R Z5530 u124 124),Z1491,Z1491⟩,⟨(R Z2593 u118 118),(R Z6704 u118 118),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3498,Z7149,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R Z7305 u118 118),(R u65 Z127 65)⟩,⟨Z1000,(R Z4921 u76 76),Z1000,Z1000⟩,⟨(R u38 Z1928 38),(R Z6059 u94 94),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u24 Z2875 24),(R (R Z6831 u68 68) u94 94),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z366,Z3987,Z7473,Z366⟩,⟨Z1236,Z5085,Z1236,Z1236⟩,⟨(R Z2135 u107 107),Z6260,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3127 63),(R Z6960 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4282,Z7653,(R u15 Z632 15)⟩,⟨Z1371,(R Z5310 u124 124),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6564 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),Z7073,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4737 u76 76),Z7750,(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1511 32),Z5595,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2645,(R Z6727 u68 68),Z2645,Z2645⟩,⟨Z3560,Z7180,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z7230,(R u1 Z8 1)⟩,⟨Z902,Z4781,Z7793,Z902⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5857 u107 107) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),(R Z6757 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3816,Z7355,(R u65 Z225 65)⟩,⟨(R u87 Z1065 87),(R Z4976 u76 76),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R u38 Z1950 38),(R Z6128 u94 94),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2943 113),(R Z6865 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4072 u76 76),Z7588,(R u65 Z447 65)⟩,⟨Z1290,(R Z5183 u112 112),Z1290,Z1290⟩,⟨Z2203,Z6416,Z2203,Z2203⟩,⟨Z3188,(R Z6991 u94 94),Z3188,Z3188⟩⟩,⟨⟨Z690,(R Z4416 u124 124),(R Z7688 u94 94),Z690⟩,⟨(R u32 Z1405 32),(R Z5359 u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u113 Z2529 113),Z6620,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,Z7109,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7250,(R u65 Z34 65)⟩,⟨(R u87 Z949 87),Z4823,(R Z7828 u118 118),(R u87 Z949 87)⟩,⟨(R u100 Z1845 100),(R Z5964 u68 68),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u38 Z2773 38),(R Z6778 u68 68),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z276,Z3863,(R Z7393 u118 118),Z276⟩,⟨Z1094,(R (R (R Z5043 u76 76) u107 107) u112 112),Z1094,Z1094⟩,⟨Z2029,Z6168,Z2029,Z2029⟩,⟨(R Z2990 u42 42),Z6892,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z485 u42 42),Z4140,Z7614,(R Z485 u42 42)⟩,⟨Z1306,(R Z5206 u124 124),Z1306,Z1306⟩,⟨Z2330,Z6492,Z2330,Z2330⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7014 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z722 u94 94),Z4512,(R Z7711 u94 94),(R Z722 u94 94)⟩,⟨Z1447,(R Z5414 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z6663,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,Z7128,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,Z7275,(R u65 Z70 65)⟩,⟨Z980,Z4902,Z980,Z980⟩,⟨Z1886,(R Z6015 u68 68),Z1886,Z1886⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R Z6816 u68 68) u118 118),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3894,Z7444,(R u79 Z328 79)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5061,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u100 Z2075 100),Z6223,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3057 127),(R Z6915 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4238 u112 112),(R Z7640 u94 94),(R (R Z562 u76 76) u107 107)⟩,⟨Z1338,Z5257,Z1338,Z1338⟩,⟨Z2364,Z6536,Z2364,Z2364⟩,⟨(R u127 Z3254 127),Z7043,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4704 u124 124),Z7735,(R u79 Z751 79)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5564 u124 124),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2597 49),(R Z6713 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,Z7155,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3764,Z7331,(R Z139 u68 68)⟩,⟨(R Z1018 u88 88),(R (R Z4933 u76 76) u112 112),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z1932 38),Z6068,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2902,(R (R Z6836 u68 68) u94 94),Z2902,Z2902⟩⟩,⟨⟨Z394,Z4004,(R Z7488 u118 118),Z394⟩,⟨Z1264,(R Z5111 u112 112),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6271,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3140 63),(R Z6969 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4298 u112 112),Z7663,(R u79 Z646 79)⟩,⟨Z1382,Z5328,Z1382,Z1382⟩,⟨(R Z2476 u44 44),Z6575,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7078,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4748 u76 76),Z7756,(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u32 Z1515 32),(R Z5647 u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2656,(R Z6731 u68 68),Z2656,Z2656⟩,⟨Z3575,(R Z7186 u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R Z7236 u118 118),(R u1 Z15 1)⟩,⟨Z906,Z4786,(R Z7801 u118 118),Z906⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5863 u112 112),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u49 Z2719 49),(R Z6763 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,Z7362,(R u65 Z233 65)⟩,⟨(R u24 Z1078 24),(R (R Z4987 u76 76) u112 112),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1989,Z6136,Z1989,Z1989⟩,⟨(R u113 Z2956 113),(R Z6871 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,(R (R Z4100 u76 76) u107 107),Z7593,Z455⟩,⟨Z1294,(R Z5189 u112 112),Z1294,Z1294⟩,⟨Z2295,(R Z6444 u118 118),Z2295,Z2295⟩,⟨Z3196,Z6995,Z3196,Z3196⟩⟩,⟨⟨Z694,(R Z4456 u112 112),(R Z7694 u94 94),Z694⟩,⟨Z1410,(R Z5393 u112 112),Z1410,Z1410⟩,⟨(R u113 Z2533 113),Z6628,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7115,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,Z7256,(R u1 Z38 1)⟩,⟨(R u87 Z960 87),(R Z4836 u124 124),(R Z7832 u118 118),(R u87 Z960 87)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5980 u68 68),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u63 Z2811 63),(R Z6786 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z287,Z3873,Z7413,Z287⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5048 u76 76),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u38 Z2034 38),Z6188,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u106 Z3001 106),Z6897,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z502,Z4172,Z7620,Z502⟩,⟨Z1316,(R Z5231 u112 112),Z1316,Z1316⟩,⟨Z2344,(R Z6500 u94 94),Z2344,Z2344⟩,⟨(R u63 Z3233 63),(R Z7020 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4636 u112 112),(R (R Z7716 u94 94) u118 118),(R u15 Z731 15)⟩,⟨Z1456,Z5509,Z1456,Z1456⟩,⟨(R u49 Z2550 49),Z6672,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,Z7134,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,Z7287,(R u1 Z89 1)⟩,⟨Z984,(R Z4907 u76 76),Z984,Z984⟩,⟨(R Z1918 u102 102),(R (R Z6024 u68 68) u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u24 Z2863 24),(R Z6821 u68 68),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3922,Z7449,(R u87 (R u79 Z340 79) 87)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5070,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2096,Z6232,Z2096,Z2096⟩,⟨Z3082,Z6929,Z3082,Z3082⟩⟩,⟨⟨(R Z588 u44 44),(R Z4248 u124 124),Z7644,(R Z588 u44 44)⟩,⟨Z1355,(R Z5300 u107 107),Z1355,Z1355⟩,⟨(R u106 Z2381 106),Z6544,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3260 127),Z7050,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z758,(R (R Z4716 u112 112) u124 124),Z7740,Z758⟩,⟨(R u32 Z1501 32),Z5580,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2610 49),(R Z6718 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,(R Z7168 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3773,Z7340,Z158⟩,⟨Z1023,(R Z4938 u76 76),Z1023,Z1023⟩,⟨(R u38 Z1936 38),Z6088,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2910 u88 88),(R Z6840 u68 68),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4028 u107 107),Z7571,(R Z403 u88 88)⟩,⟨Z1271,Z5124,Z1271,Z1271⟩,⟨(R u106 Z2170 106),Z6284,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3154 127),Z6973,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4303,Z7667,(R u79 Z657 79)⟩,⟨(R Z1390 u95 95),(R Z5336 u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2509 49),Z6587,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z7095,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4752,Z7765,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1525,Z5701,Z1525,Z1525⟩,⟨(R Z2670 u36 36),(R Z6738 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3591,(R Z7200 u118 118),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z7240 u94 94),(R u65 Z21 65)⟩,⟨Z912,Z4794,(R Z7813 u118 118),Z912⟩,⟨Z1783,(R (R Z5869 u112 112) u124 124),Z1783,Z1783⟩,⟨(R u113 Z2745 113),(R Z6769 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z3847,Z7370,Z247⟩,⟨Z1085,(R Z4997 u76 76),Z1085,Z1085⟩,⟨Z2002,Z6147,Z2002,Z2002⟩,⟨Z2966,(R Z6880 u68 68),Z2966,Z2966⟩⟩,⟨⟨Z470,(R Z4110 u76 76),Z7597,Z470⟩,⟨Z1298,Z5194,Z1298,Z1298⟩,⟨Z2312,Z6455,Z2312,Z2312⟩,⟨Z3200,Z7000,Z3200,Z3200⟩⟩,⟨⟨Z706,Z4468,(R Z7701 u94 94),Z706⟩,⟨Z1414,(R (R Z5404 u107 107) u112 112),Z1414,Z1414⟩,⟨(R u113 Z2537 113),Z6640,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R Z7119 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3699,(R Z7263 u118 118),(R u1 Z42 1)⟩,⟨Z967,Z4880,(R Z7849 u118 118),Z967⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5991 u68 68),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R Z2829 u23 23),(R Z6806 u68 68),(R Z2829 u23 23),(R Z2829 u23 23)⟩⟩,⟨⟨(R Z296 u102 102),Z3878,Z7431,(R Z296 u102 102)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z5052 u76 76) u112 112) u124 124),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u38 Z2044 38),Z6199,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u106 Z3011 106),Z6902,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z506 u76 76),Z4188,Z7629,(R Z506 u76 76)⟩,⟨Z1323,Z5235,Z1323,Z1323⟩,⟨(R u38 Z2350 38),(R Z6512 u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3241 63),(R Z7032 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4648,(R Z7727 u94 94),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1470 u31 31),(R Z5519 u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2571 113),(R Z6696 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3491,(R Z7143 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3749,Z7291,(R u1 Z100 1)⟩,⟨(R u24 Z988 24),(R (R Z4917 u76 76) u112 112),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1923,Z6036,Z1923,Z1923⟩,⟨Z2870,(R (R Z6827 u68 68) u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3970,Z7457,(R u87 (R u79 Z346 79) 87)⟩,⟨(R u24 Z1201 24),Z5075,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2108 u42 42),(R Z6252 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3095 u44 44),(R Z6935 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z620 15),Z4261,Z7649,(R u15 Z620 15)⟩,⟨(R Z1366 u31 31),Z5306,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2401,Z6556,Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z7066 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4732 u124 124),Z7745,(R u15 Z762 15)⟩,⟨Z1506,(R Z5584 u124 124),Z1506,Z1506⟩,⟨(R u113 Z2624 113),(R Z6722 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3547,(R Z7172 u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3795,(R Z7345 u94 94),(R Z167 u36 36)⟩,⟨(R u87 Z1051 87),(R (R Z4946 u76 76) u107 107),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u38 Z1940 38),(R Z6096 u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2917 49),(R (R Z6846 u68 68) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4040,(R Z7578 u94 94),(R u1 Z414 1)⟩,⟨Z1280,(R Z5134 u112 112),Z1280,Z1280⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6316,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3165 127),Z6979,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,Z4311,Z7672,Z669⟩,⟨(R u32 Z1395 32),Z5340,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u49 Z2516 49),(R Z6596 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3323,Z7100,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4767,Z7769,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1659,(R Z5707 u124 124),Z1659,Z1659⟩,⟨Z2680,(R (R Z6746 u68 68) u118 118),Z2680,Z2680⟩,⟨Z3598,Z7218,Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,Z7226,(R u1 Z5 1)⟩,⟨Z888,Z4776,(R Z7780 u118 118),Z888⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5835 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2692 100),(R (R Z6753 u68 68) u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3811,(R Z7352 u94 94),(R u1 Z207 1)⟩,⟨Z1059,(R Z4966 u76 76),Z1059,Z1059⟩,⟨(R u38 Z1945 38),Z6108,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u49 Z2930 49),(R (R Z6861 u68 68) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4058 u76 76),(R Z7585 u94 94),(R u65 Z440 65)⟩,⟨Z1287,Z5169,Z1287,Z1287⟩,⟨(R u106 Z2180 106),(R Z6407 u94 94),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3184,(R Z6988 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z684,(R Z4408 u112 112),(R Z7685 u118 118),Z684⟩,⟨(R u32 Z1401 32),(R Z5350 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2526 113),Z6615,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,Z7106,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7247 u94 94),(R u65 Z28 65)⟩,⟨(R Z940 u23 23),Z4813,(R Z7821 u118 118),(R Z940 u23 23)⟩,⟨(R u100 Z1797 100),(R Z5959 u68 68),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u38 Z2767 38),(R Z6775 u68 68),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u38 Z267 38),Z3859,(R Z7381 u118 118),(R u38 Z267 38)⟩,⟨(R u24 Z1090 24),(R (R Z5032 u76 76) u112 112),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2025,(R Z6163 u118 118),Z2025,Z2025⟩,⟨Z2987,Z6888,Z2987,Z2987⟩⟩,⟨⟨(R Z482 u42 42),Z4123,(R Z7610 u118 118),(R Z482 u42 42)⟩,⟨Z1303,Z5203,Z1303,Z1303⟩,⟨Z2319,Z6472,Z2319,Z2319⟩,⟨(R Z3224 u118 118),Z7009,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z719,Z4502,(R Z7708 u94 94),Z719⟩,⟨(R (R Z1444 u76 76) u124 124),Z5409,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u49 Z2543 49),Z6651,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3439,(R Z7125 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,Z7271,(R u65 Z67 65)⟩,⟨(R u24 Z976 24),(R (R Z4899 u112 112) u124 124),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z1875 38),(R Z6003 u68 68),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2846 127),(R Z6812 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R Z7440 u94 94),(R u15 Z309 15)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5057,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u100 Z2062 100),Z6212,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3024 63),Z6910,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4208,(R Z7635 u94 94),(R u15 Z531 15)⟩,⟨(R Z1335 u94 94),(R Z5254 u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2358,(R (R Z6528 u94 94) u118 118),Z2358,Z2358⟩,⟨(R u127 Z3250 127),Z7040,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4688 u107 107) u124 124),(R (R Z7732 u94 94) u118 118),(R u79 Z747 79)⟩,⟨Z1492,Z5531,Z1492,Z1492⟩,⟨Z2594,Z6707,Z2594,Z2594⟩,⟨Z3500,(R Z7150 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7322,(R u65 Z128 65)⟩,⟨Z1005,(R Z4923 u76 76),Z1005,Z1005⟩,⟨(R u38 Z1929 38),(R Z6060 u94 94),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u24 Z2877 24),(R (R Z6832 u68 68) u94 94),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u24 Z372 24),Z3988,(R Z7477 u118 118),(R u24 Z372 24)⟩,⟨Z1259,(R Z5086 u124 124),Z1259,Z1259⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6264,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3128 63),Z6961,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4284,Z7656,(R u15 Z633 15)⟩,⟨Z1375,Z5311,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6567,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7074,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4738 u76 76),Z7751,(R u15 Z767 15)⟩,⟨(R u32 Z1512 32),Z5597,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2647,(R Z6728 u68 68),Z2647,Z2647⟩,⟨Z3561,Z7181,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z7231,(R u1 Z9 1)⟩,⟨Z903,(R Z4782 u124 124),(R Z7794 u118 118),Z903⟩,⟨Z1712,(R (R (R Z5858 u107 107) u112 112) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R Z6760 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3820,Z7359,(R u65 Z226 65)⟩,⟨Z1074,(R (R Z4977 u76 76) u124 124),Z1074,Z1074⟩,⟨Z1977,Z6131,Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z6866 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4076 u76 76),Z7589,(R u65 Z449 65)⟩,⟨Z1291,Z5186,Z1291,Z1291⟩,⟨Z2204,Z6420,Z2204,Z2204⟩,⟨Z3190,Z6992,Z3190,Z3190⟩⟩,⟨⟨Z691,Z4420,(R Z7689 u94 94),Z691⟩,⟨(R u32 Z1406 32),Z5360,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u113 Z2530 113),(R Z6623 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,Z7110,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3686,Z7253,Z35⟩,⟨(R u87 Z950 87),(R Z4824 u124 124),Z7829,(R u87 Z950 87)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5967 u68 68),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2775,(R Z6781 u68 68),Z2775,Z2775⟩⟩,⟨⟨Z281,Z3864,(R Z7395 u118 118),Z281⟩,⟨Z1095,(R (R Z5044 u76 76) u107 107),Z1095,Z1095⟩,⟨Z2030,Z6172,Z2030,Z2030⟩,⟨(R Z2991 u42 42),Z6893,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z491,Z4144,Z7615,Z491⟩,⟨Z1307,Z5207,Z1307,Z1307⟩,⟨Z2339,(R Z6495 u94 94),Z2339,Z2339⟩,⟨(R (R Z3228 u94 94) u118 118),Z7015,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4628 u107 107),(R Z7712 u94 94),(R Z723 u94 94)⟩,⟨Z1452,(R Z5415 u124 124),Z1452,Z1452⟩,⟨(R u49 Z2547 49),(R Z6667 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z7129,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R Z7276 u118 118),(R u65 Z71 65)⟩,⟨(R u24 Z981 24),(R Z4903 u124 124),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1887,(R Z6016 u68 68),Z1887,Z1887⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z6817 u68 68),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3898 u76 76),Z7445,(R u79 Z331 79)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5067 u107 107),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6227 u118 118),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3062 127),Z6916,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z567,(R Z4240 u112 112),(R (R Z7641 u94 94) u118 118),Z567⟩,⟨(R Z1339 u94 94),(R Z5288 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u38 Z2368 38),Z6539,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3255 127),Z7045,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4708,Z7737,(R u79 Z753 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5574 u107 107),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2598 49),(R Z6714 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R Z7156 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z146,Z3765,(R Z7332 u94 94),Z146⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4934 u76 76),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u38 Z1933 38),Z6076,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R (R Z6837 u68 68) u94 94) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4017,(R Z7567 u94 94),(R (R Z400 u68 68) u88 88)⟩,⟨Z1265,Z5112,Z1265,Z1265⟩,⟨(R u106 Z2167 106),Z6272,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3151 127),Z6970,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4300 u112 112),Z7664,(R u79 Z647 79)⟩,⟨Z1387,Z5332,Z1387,Z1387⟩,⟨(R Z2477 u44 44),Z6576,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3292 127),Z7079,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4749 u76 76) u124 124),Z7758,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u32 Z1516 32),(R (R Z5648 u112 112) u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2658,(R Z6735 u68 68),Z2658,Z2658⟩,⟨Z3578,Z7187,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7237,(R u1 Z18 1)⟩,⟨Z907,Z4787,Z7802,Z907⟩,⟨(R u100 Z1754 100),(R Z5865 u112 112),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2738 113),(R Z6764 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,Z7363,(R u65 Z237 65)⟩,⟨(R u24 Z1079 24),(R Z4988 u76 76),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1990,Z6140,Z1990,Z1990⟩,⟨(R u113 Z2958 113),(R Z6873 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,(R Z4104 u76 76),Z7594,Z459⟩,⟨Z1295,(R Z5190 u124 124),Z1295,Z1295⟩,⟨Z2300,Z6448,Z2300,Z2300⟩,⟨Z3197,Z6997,Z3197,Z3197⟩⟩,⟨⟨Z695,Z4458,(R (R Z7695 u94 94) u118 118),Z695⟩,⟨(R u32 Z1411 32),Z5394,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2534 113),Z6631,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R Z7116 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7257,(R u1 Z39 1)⟩,⟨(R u87 Z961 87),Z4846,Z7837,(R u87 Z961 87)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5984 u68 68),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u63 Z2814 63),(R Z6789 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z290,Z3874,(R Z7421 u118 118),Z290⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R Z5049 u76 76) u124 124),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2038,(R Z6192 u94 94),Z2038,Z2038⟩,⟨(R u106 Z3008 106),Z6898,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4176 u112 112),(R Z7621 u118 118),(R u106 Z503 106)⟩,⟨Z1317,Z5232,Z1317,Z1317⟩,⟨Z2345,(R Z6504 u94 94),Z2345,Z2345⟩,⟨(R u63 Z3235 63),Z7021,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4638,(R Z7717 u94 94),(R u15 Z732 15)⟩,⟨Z1465,(R Z5515 u107 107),Z1465,Z1465⟩,⟨(R u49 Z2551 49),Z6691,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R Z7135 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,(R Z7288 u118 118),(R u1 Z90 1)⟩,⟨Z985,(R Z4908 u76 76),Z985,Z985⟩,⟨(R Z1919 u102 102),(R Z6027 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2865,(R Z6822 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z341 79),(R Z3950 u107 107),Z7450,(R u79 Z341 79)⟩,⟨(R u24 Z1198 24),(R Z5071 u124 124),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2104 u42 42),Z6236,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3086,(R Z6930 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z590 u44 44),Z4252,Z7645,(R Z590 u44 44)⟩,⟨(R Z1362 u31 31),(R Z5303 u112 112),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2384,Z6547,Z2384,Z2384⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7051 u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4720 u112 112),Z7741,(R u15 Z759 15)⟩,⟨(R u32 Z1502 32),(R Z5581 u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2621 113),(R Z6719 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,Z7169,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3774,(R Z7341 u118 118),(R Z164 u36 36)⟩,⟨(R Z1045 u23 23),(R Z4939 u76 76),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R u38 Z1937 38),Z6091,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6841 u68 68),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4034 u112 112),Z7575,(R (R Z404 u68 68) u88 88)⟩,⟨Z1273,(R Z5125 u124 124),Z1273,Z1273⟩,⟨(R u106 Z2171 106),(R Z6288 u118 118),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3162 127),Z6974,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4304,Z7669,(R u79 Z658 79)⟩,⟨(R Z1392 u95 95),Z5337,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2511 49),Z6588,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R Z7096 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4754,(R Z7766 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5702 u112 112),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R Z2671 u36 36),(R Z6741 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3593,Z7215,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R Z7241 u94 94),(R u65 Z23 65)⟩,⟨Z913,(R Z4795 u112 112),(R Z7815 u118 118),Z913⟩,⟨(R Z1786 u36 36),(R Z5870 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2750 u118 118),(R Z6770 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u38 Z256 38),Z3848,Z7373,(R u38 Z256 38)⟩,⟨Z1086,(R (R Z4998 u76 76) u112 112),Z1086,Z1086⟩,⟨Z2004,Z6148,Z2004,Z2004⟩,⟨Z2972,(R (R Z6881 u68 68) u118 118),Z2972,Z2972⟩⟩,⟨⟨Z471,(R Z4112 u76 76),Z7599,Z471⟩,⟨Z1299,Z5195,Z1299,Z1299⟩,⟨Z2314,Z6456,Z2314,Z2314⟩,⟨Z3201,Z7001,Z3201,Z3201⟩⟩,⟨⟨Z708,Z4484,(R Z7702 u94 94),Z708⟩,⟨Z1422,(R Z5405 u107 107),Z1422,Z1422⟩,⟨(R u113 Z2538 113),Z6643,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R Z7120 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,Z7265,(R u1 Z43 1)⟩,⟨Z970,(R Z4881 u124 124),Z7850,Z970⟩,⟨(R u100 (R Z1867 u68 68) 100),(R Z5992 u68 68),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R u127 Z2834 127),(R (R Z6807 u68 68) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z297 u102 102),Z3879,(R Z7432 u118 118),(R Z297 u102 102)⟩,⟨(R u87 Z1167 87),(R (R Z5053 u76 76) u112 112),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u38 Z2045 38),Z6200,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3013 u124 124),Z6905,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z512,Z4189,(R Z7630 u118 118),Z512⟩,⟨Z1328,Z5244,Z1328,Z1328⟩,⟨Z2351,(R Z6519 u94 94),Z2351,Z2351⟩,⟨(R u63 Z3242 63),Z7033,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4676 u107 107),(R (R Z7728 u94 94) u118 118),(R u79 Z742 79)⟩,⟨(R Z1471 u31 31),Z5520,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2575 113),Z6699,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,Z7144,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R Z7292 u118 118),(R u1 Z101 1)⟩,⟨(R u24 Z989 24),(R Z4918 u76 76),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z1925 38),Z6040,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2871,(R Z6828 u68 68),Z2871,Z2871⟩⟩,⟨⟨Z353,(R Z3976 u76 76),Z7470,Z353⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5080,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u106 Z2115 106),Z6255,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3096 u44 44),Z6936,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4263,(R Z7650 u118 118),(R u15 Z621 15)⟩,⟨(R Z1367 u31 31),(R Z5307 u112 112),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6559,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),Z7069,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4733 u76 76),(R Z7746 u118 118),(R u15 Z763 15)⟩,⟨Z1507,Z5585,Z1507,Z1507⟩,⟨(R u113 Z2633 113),(R Z6723 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,Z7176,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z194,Z3797,(R Z7346 u94 94),Z194⟩,⟨(R u87 Z1052 87),(R (R Z4948 u76 76) u112 112),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R u38 Z1941 38),Z6099,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2920 49),(R Z6847 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4044 u124 124),(R Z7579 u94 94),(R u1 Z415 1)⟩,⟨Z1282,Z5135,Z1282,Z1282⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6336,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3166 127),(R Z6980 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,Z4312,Z7675,Z671⟩,⟨Z1397,Z5344,Z1397,Z1397⟩,⟨(R u49 Z2517 49),Z6599,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3324,Z7101,Z3324,Z3324⟩⟩,⟨⟨Z864,Z4768,Z7772,Z864⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5824 u107 107) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2683 100),(R Z6747 u68 68),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3603,Z7220,Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R Z7227 u94 94),(R u1 Z6 1)⟩,⟨Z889,(R Z4778 u107 107),Z7781,Z889⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5836,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2695 u124 124),(R Z6754 u68 68),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3813,Z7353,(R u1 Z213 1)⟩,⟨(R u87 Z1063 87),(R Z4967 u76 76),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u38 Z1946 38),Z6120,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u49 Z2932 49),(R Z6862 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4060 u76 76),(R (R Z7586 u94 94) u118 118),(R u65 Z441 65)⟩,⟨Z1288,(R (R Z5179 u107 107) u112 112),Z1288,Z1288⟩,⟨(R u106 Z2181 106),(R Z6408 u94 94),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3186,(R Z6989 u94 94),Z3186,Z3186⟩⟩,⟨⟨Z688,Z4412,Z7686,Z688⟩,⟨Z1402,Z5351,Z1402,Z1402⟩,⟨(R u113 Z2527 113),Z6616,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z7107 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,Z7248,(R u65 Z30 65)⟩,⟨Z941,Z4814,Z7822,Z941⟩,⟨(R u100 Z1798 100),(R Z5960 u68 68),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u38 Z2769 38),(R Z6776 u68 68),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z268,Z3860,Z7382,Z268⟩,⟨(R u24 Z1091 24),(R Z5033 u76 76),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2027,(R Z6164 u118 118),Z2027,Z2027⟩,⟨(R Z2988 u42 42),(R Z6890 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z483 u42 42),Z4124,Z7611,(R Z483 u42 42)⟩,⟨Z1304,(R Z5204 u112 112),Z1304,Z1304⟩,⟨Z2326,Z6480,Z2326,Z2326⟩,⟨(R (R Z3225 u94 94) u118 118),Z7012,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z720 u94 94),Z4504,(R Z7709 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z5412 u112 112),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2544 49),Z6652,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R (R Z7126 u94 94) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,Z7272,(R u65 Z68 65)⟩,⟨(R u24 Z977 24),(R Z4900 u112 112),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1879 38),(R Z6007 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z6814 u68 68),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,(R Z7441 u94 94),(R u15 Z315 15)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5059,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u100 Z2063 100),Z6219,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3025 63),Z6913,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4232 u107 107),(R Z7636 u94 94),(R u79 Z550 79)⟩,⟨(R Z1336 u94 94),Z5255,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u38 Z2362 38),(R Z6532 u94 94),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3251 127),Z7041,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4692 u107 107),Z7733,(R u79 Z748 79)⟩,⟨Z1493,(R Z5562 u112 112),Z1493,Z1493⟩,⟨(R u49 Z2595 49),(R Z6711 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3501,Z7151,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z7329,(R u65 Z129 65)⟩,⟨Z1011,(R Z4924 u76 76),Z1011,Z1011⟩,⟨(R u38 Z1930 38),Z6063,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u24 Z2878 24),(R (R Z6833 u68 68) u94 94),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z375,Z3993,Z7483,Z375⟩,⟨Z1260,Z5087,Z1260,Z1260⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6267,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3136 63),Z6962,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4292 u107 107),(R Z7658 u118 118),(R u15 Z634 15)⟩,⟨Z1376,(R Z5312 u124 124),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6568,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),Z7075,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4739 u76 76),(R Z7752 u118 118),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1513 32),Z5629,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2652,(R (R Z6729 u68 68) u118 118),Z2652,Z2652⟩,⟨Z3566,Z7184,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,Z7234,(R u1 Z12 1)⟩,⟨Z904,Z4783,Z7799,Z904⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5859 u107 107) u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2707 49),(R Z6761 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R Z7360 u118 118),(R u65 Z227 65)⟩,⟨Z1076,(R Z4978 u76 76),Z1076,Z1076⟩,⟨Z1983,Z6132,Z1983,Z1983⟩,⟨(R u113 Z2947 113),(R (R Z6867 u68 68) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4092 u76 76),Z7590,(R u65 Z450 65)⟩,⟨Z1292,(R Z5187 u112 112),Z1292,Z1292⟩,⟨(R Z2212 u44 44),Z6424,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3194,Z6993,Z3194,Z3194⟩⟩,⟨⟨Z692,Z4424,(R Z7690 u94 94),Z692⟩,⟨(R u32 Z1407 32),(R Z5361 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u113 Z2531 113),(R Z6624 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,Z7111,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,Z7254,(R u1 Z36 1)⟩,⟨Z951,Z4825,(R Z7830 u118 118),Z951⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5968 u68 68),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2806,(R (R Z6782 u68 68) u94 94),Z2806,Z2806⟩⟩,⟨⟨Z284,Z3866,Z7396,Z284⟩,⟨Z1096,(R (R (R Z5045 u76 76) u107 107) u124 124),Z1096,Z1096⟩,⟨(R u38 Z2032 38),Z6176,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u106 Z2997 106),Z6894,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4160,(R Z7616 u118 118),(R u106 Z492 106)⟩,⟨Z1308,Z5222,Z1308,Z1308⟩,⟨Z2342,(R Z6496 u94 94),Z2342,Z2342⟩,⟨(R (R Z3229 u94 94) u118 118),Z7018,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z726 15),Z4632,(R Z7714 u94 94),(R u15 Z726 15)⟩,⟨Z1453,Z5416,Z1453,Z1453⟩,⟨(R u49 Z2548 49),(R Z6668 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,Z7130,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3735,Z7277,(R Z87 u68 68)⟩,⟨(R u24 Z982 24),(R Z4904 u76 76),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1891,(R Z6019 u68 68),Z1891,Z1891⟩,⟨Z2859,(R (R Z6818 u68 68) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3902,Z7446,(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 Z1194 24),Z5068,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2083,(R Z6228 u118 118),Z2083,Z2083⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6921 u94 94),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z576,Z4244,(R Z7642 u94 94),Z576⟩,⟨(R Z1340 u94 94),Z5289,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2371 u42 42),Z6540,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3257 127),Z7046,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4710 u112 112),Z7738,(R u79 Z755 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5577 u112 112),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2606 49),(R Z6715 u68 68),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3517,Z7157,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z149,Z3767,Z7333,Z149⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z4935 u76 76) u124 124),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u38 Z1934 38),Z6080,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z6838 u68 68) u94 94),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R Z401 u68 68),Z4018,Z7568,(R Z401 u68 68)⟩,⟨Z1267,(R Z5113 u124 124),Z1267,Z1267⟩,⟨(R u106 Z2168 106),Z6280,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3152 127),(R Z6971 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4301,(R Z7665 u118 118),(R u79 Z648 79)⟩,⟨(R Z1388 u95 95),(R Z5334 u107 107),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2478,Z6579,Z2478,Z2478⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7080 u118 118),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4750 u76 76),Z7763,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1519,(R Z5650 u124 124),Z1519,Z1519⟩,⟨Z2665,(R Z6736 u68 68),Z2665,Z2665⟩,⟨Z3579,(R Z7191 u94 94),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7238 u94 94),(R u65 Z19 65)⟩,⟨Z908,Z4791,Z7805,Z908⟩,⟨Z1765,(R Z5866 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R Z6767 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3843,(R Z7368 u118 118),(R u65 Z238 65)⟩,⟨(R u24 Z1080 24),(R (R Z4989 u76 76) u124 124),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1998,Z6143,Z1998,Z1998⟩,⟨Z2961,(R Z6878 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z460,(R (R Z4106 u76 76) u112 112),(R Z7595 u118 118),Z460⟩,⟨Z1296,Z5191,Z1296,Z1296⟩,⟨Z2301,(R Z6451 u94 94),Z2301,Z2301⟩,⟨Z3198,Z6998,Z3198,Z3198⟩⟩,⟨⟨Z697,Z4460,(R Z7696 u94 94),Z697⟩,⟨(R u32 Z1412 32),(R Z5395 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2535 113),Z6632,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3413,Z7117,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,Z7259,(R u1 Z40 1)⟩,⟨(R u87 Z962 87),Z4848,(R Z7840 u118 118),(R u87 Z962 87)⟩,⟨(R u100 Z1856 100),(R (R Z5987 u68 68) u94 94),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u63 Z2820 63),(R (R Z6791 u68 68) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z294,Z3875,(R Z7423 u94 94),Z294⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5050 u76 76),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2039,Z6195,Z2039,Z2039⟩,⟨Z3009,(R Z6899 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u106 Z504 106),Z4180,Z7627,(R u106 Z504 106)⟩,⟨Z1318,(R Z5233 u124 124),Z1318,Z1318⟩,⟨Z2347,(R Z6507 u94 94),Z2347,Z2347⟩,⟨(R u63 Z3237 63),Z7024,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4640,(R Z7720 u94 94),(R u15 Z735 15)⟩,⟨(R Z1468 u31 31),(R Z5517 u112 112),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2569 113),Z6692,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3488,Z7136,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,Z7289,(R u1 Z91 1)⟩,⟨Z986,(R Z4909 u76 76),Z986,Z986⟩,⟨(R Z1920 u102 102),(R Z6028 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u24 Z2866 24),(R Z6825 u68 68),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3954,(R Z7451 u118 118),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5072,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R Z2105 u42 42),Z6244,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3093,Z6931,Z3093,Z3093⟩⟩,⟨⟨Z618,Z4257,Z7646,Z618⟩,⟨(R Z1363 u31 31),Z5304,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u106 Z2393 106),Z6548,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3264,Z7052,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z760 15),(R Z4724 u124 124),Z7742,(R u15 Z760 15)⟩,⟨(R u32 Z1503 32),(R (R Z5582 u112 112) u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2622 113),(R (R Z6720 u68 68) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3525,(R Z7170 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3793,Z7342,(R Z165 u36 36)⟩,⟨(R Z1046 u23 23),(R Z4940 u76 76),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u38 Z1938 38),Z6092,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2912,(R Z6844 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z406,(R Z4036 u112 112),(R Z7576 u118 118),Z406⟩,⟨Z1274,Z5126,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6292,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3163 127),Z6975,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4306 u124 124),Z7670,(R u79 Z659 79)⟩,⟨(R Z1393 u95 95),(R Z5338 u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2514 49),Z6591,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,Z7097,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4756,Z7767,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u32 (R u24 Z1621 24) 32),(R Z5704 u112 112),(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨(R Z2673 u36 36),(R Z6744 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3595,(R Z7216 u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R Z7244 u94 94),(R u65 Z24 65)⟩,⟨Z914,Z4796,Z7816,Z914⟩,⟨(R Z1787 u36 36),(R (R Z5871 u112 112) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2756 38),(R Z6771 u68 68),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u38 Z262 38),Z3849,(R Z7375 u118 118),(R u38 Z262 38)⟩,⟨(R u24 Z1087 24),(R Z4999 u76 76),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2006,Z6155,Z2006,Z2006⟩,⟨Z2976,(R Z6882 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z473,(R (R Z4116 u76 76) u124 124),Z7601,Z473⟩,⟨Z1300,Z5196,Z1300,Z1300⟩,⟨Z2316,Z6459,Z2316,Z2316⟩,⟨Z3203,Z7005,Z3203,Z3203⟩⟩,⟨⟨Z712,(R Z4492 u107 107),(R (R Z7703 u94 94) u118 118),Z712⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R Z5406 u107 107) u124 124),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u113 Z2540 113),Z6644,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,(R Z7121 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,Z7268,(R u1 Z44 1)⟩,⟨(R u24 Z971 24),(R (R Z4890 u107 107) u112 112),(R Z7851 u118 118),(R u24 Z971 24)⟩,⟨Z1871,(R Z5995 u68 68),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R Z6808 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3880,(R Z7434 u94 94),(R Z298 u102 102)⟩,⟨(R u87 Z1168 87),(R (R Z5054 u76 76) u124 124),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u38 Z2046 38),Z6204,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3018,(R Z6906 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z513 15),Z4190,Z7631,(R u15 Z513 15)⟩,⟨Z1329,(R Z5245 u124 124),Z1329,Z1329⟩,⟨Z2352,(R Z6520 u94 94),Z2352,Z2352⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7034 u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4678 u107 107) u112 112),(R Z7729 u94 94),(R u79 Z743 79)⟩,⟨(R Z1473 u31 31),(R Z5528 u112 112),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u113 Z2576 113),Z6700,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3495,Z7145,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R Z7296 u94 94),(R u1 Z104 1)⟩,⟨Z990,(R (R Z4919 u76 76) u124 124),Z990,Z990⟩,⟨(R u38 Z1926 38),Z6052,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u24 Z2872 24),(R (R Z6829 u68 68) u94 94),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z359 24),Z3980,Z7471,(R u24 Z359 24)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5082 u107 107),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨(R u106 Z2116 106),Z6256,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3097 u44 44),(R Z6944 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4264,Z7651,(R u15 Z622 15)⟩,⟨Z1369,(R (R Z5308 u112 112) u124 124),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6560,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7071 u94 94),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4734 u76 76),Z7747,(R u32 (R u15 Z764 15) 32)⟩,⟨Z1508,(R Z5586 u124 124),Z1508,Z1508⟩,⟨(R u113 Z2635 113),(R Z6724 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3557,(R Z7177 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3799,(R Z7349 u94 94),(R u1 Z200 1)⟩,⟨(R u87 Z1053 87),(R Z4949 u76 76),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u38 Z1942 38),Z6100,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2921 49),(R Z6856 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4048,(R Z7581 u94 94),(R u1 Z426 1)⟩,⟨Z1283,(R Z5136 u124 124),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6344 u118 118),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3175,(R Z6982 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z677,Z4392,Z7682,Z677⟩,⟨Z1398,(R Z5346 u107 107),Z1398,Z1398⟩,⟨(R u49 Z2518 49),Z6600,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,Z7103,Z3325,Z3325⟩⟩,⟨⟨Z885,Z4770,Z7775,Z885⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5828 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2685 100),(R Z6748 u68 68),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3613,Z7223,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38942 ok38942)
