import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s26779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 127005338427527) (lf 7896107275837910876200) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388921925) (lf 1004410480183771174) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608430249) (lf 9002839851673342902292) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624254603) (lf 13087653934) (lf 13624254603) (lf 13624254603)) (node (lf 7583686697) (lf 12885917760) (lf 7583686697) (lf 7583686697)) (node (lf 133605361361107) (lf 1004423676336767044) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 828753596807315494) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295474325) (lf 864786790262095888) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150620029098) (lf 116556554731596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973401685) (lf 801722100888010760) (lf 5973401685) (lf 5973401685)) (node (lf 16846315739) (lf 9002920938456868274236) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730829) (lf 119857237147676) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217785703672605851654) (lf 1004411577950584844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 1098989367538040840) (lf 843877) (lf 843877)) (lf 3391773))) (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 9150548923247225389096) (lf 57728185999399) (lf 57728185999399)) (node (lf 43435743043599) (lf 1004410480452206634) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960491) (lf 9002902902068126203924) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797112474035109892) (lf 16644595832) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 837769598262853778) (lf 14228095060) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045651) (lf 1004418179181199434) (lf 64327672045651) (lf 64327672045651)) (node (lf 1117027414004498644) (lf 8117396148228301717546) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14429905047) (lf 16107044880) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 1117012562677792858) (lf 516155) (lf 516155)) (node (lf 138003542139091) (lf 108856349065224) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 7674755369545411149892) (lf 2105535) (lf 2105535))) (node (node (lf 1826977) (lf 7896134290838605381660) (lf 1826977) (lf 1826977)) (node (lf 44535120453701) (lf 122605478903828) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 666609716570521612) (lf 1892547) (lf 1892547)) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 127555698237606) (lf 7822284274044454305838) (lf 127555698237606) (lf 127555698237606)) (node (lf 5436465229) (lf 1004413779524010034) (lf 5436465229) (lf 5436465229)) (node (lf 7449960495) (lf 1044926379994693668) (lf 7449960495) (lf 7449960495))) (node (node (lf 44531361882121) (lf 136352529055820) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 900825486912454720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400518164) (lf 990907379560972370) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781975) (lf 7674728341350577111096) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 1117002666804314128) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 122607492284424) (lf 565315) (lf 565315)) (node (lf 8389369947) (lf 93464394285064) (lf 8389369947) (lf 8389369947)) (node (lf 8658067521) (lf 9003056050843736145988) (lf 8658067521) (lf 8658067521))) (node (node (lf 270353) (lf 783718702461075496) (lf 270353) (lf 270353)) (node (lf 57730333810761) (lf 1098983322371915796) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443580645) (lf 7231970430594467725324) (lf 16443580645) (lf 16443580645)) (lf 3522875))) (node (node (node (lf 891803995751956615) (lf 13086851088) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1548429) (lf 117659958689846) (lf 1548429) (lf 1548429)) (node (lf 16107839694) (lf 1004411581171810364) (lf 16107839694) (lf 16107839694)) (node (lf 16175194345) (lf 1044942872669356068) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161207443) (lf 864776894657298448) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184553) (lf 9150512912042392404040) (lf 136902151184553) (lf 136902151184553)) (node (lf 1098999269653250196) (lf 1099005867393450088) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775456441) (lf 8560280143281303289912) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280084) (lf 6420223628153316507676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115943859833552900) (lf 127556167467016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 121510733455517) (lf 1098981670956531720) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178761) (lf 990906273405534288) (lf 3178761) (lf 3178761))) (node (node (lf 1315106069256880132) (lf 819747499480105000) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663051) (lf 114362027737124) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 7748569336651822268428) (lf 16577781959) (lf 16577781959)) (lf 3162443)))) (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 927833887450169384) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 945860936248999974) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474212521) (lf 7674692292762348781588) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624369291) (lf 13087752250) (lf 13624369291) (lf 13624369291)) (node (lf 4362412049) (lf 117661166649416) (lf 4362412049) (lf 4362412049)) (node (lf 133605092909203) (lf 1099000917779185732) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 7674692302657953431590) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 963865983540641808) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 119855089664076) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 909808493555515400) (lf 5973385289) (lf 5973385289)) (node (lf 16846119099) (lf 9002947960054632546364) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939724) (lf 864776895462899740) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113812943986823) (lf 1004417075508805644) (lf 113812943986823) (lf 113812943986823)) (node (lf 942183) (lf 1098992666072973320) (lf 942183) (lf 942183)) (lf 3490079))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 102266258800686) (lf 7046766629) (lf 7046766629)) (node (lf 131405666967755) (lf 945860936517435434) (lf 131405666967755) (lf 131405666967755)) (node (lf 1925323) (lf 945837291514511380) (lf 1925323) (lf 1925323))) (node (node (lf 1140973579) (lf 981891933633462330) (lf 1140973579) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 7379562420672666271798) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 1004423676739420234) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706416615636) (lf 7674737340853250474026) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10738647188) (lf 954865381221548048) (lf 10738647188) (lf 10738647188)) (node (lf 1564859) (lf 105012755791880) (lf 1564859) (lf 1564859)) (node (lf 138003542139035) (lf 5905874952) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056383) (lf 936856480538820676) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 8043744272225569259548) (lf 1826971) (lf 1826971)) (node (lf 48933703852103) (lf 1004406080929234964) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925283) (lf 882782497342259212) (lf 1925283) (lf 1925283)) (lf 3359023))) (node (node (node (lf 107762072780933) (lf 3506557) (lf 107762072780933) (lf 107762072780933)) (node (lf 10994520702000933650442) (lf 900815588086579246) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465169) (lf 1044957721042681906) (lf 5436465169) (lf 5436465169)) (node (lf 16175194343) (lf 1044936275599491108) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 963886881576763476) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 1080969471202000960) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470319301) (lf 1098993770618060882) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 8560172056890246201400) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 119852807847952) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 122608700391432) (lf 1614019) (lf 1614019)) (node (lf 68725718605901) (lf 882806686598234120) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249018097) (lf 8560226107782356140102) (lf 17249018097) (lf 17249018097))) (node (node (lf 1581217) (lf 109962437656616) (lf 1581217) (lf 1581217)) (node (lf 99135754527527676485877828) (lf 105014769303588) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 9002857861673805905932) (lf 16443547845) (lf 16443547845)) (lf 3506497))) (node (node (node (lf 9740205138888510980100) (lf 13087506460) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026049810471) (lf 12482871354) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618231379) (lf 1044940129527726140) (lf 50033618231379) (lf 50033618231379)) (node (lf 17248952529) (lf 1044943972181000228) (lf 17248952529) (lf 17248952529))) (node (node (lf 7748434236364146507923) (lf 819747494782369808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 954873080487510088) (lf 1531963) (lf 1531963)) (node (lf 48934106488855) (lf 846753699786227720) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185273) (lf 7748515319844572790844) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914386186389) (lf 7379454319987958022172) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026930679425286276) (lf 860268902083624972) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 121510666338460) (lf 107758045659144) (lf 121510666338460) (lf 121510666338460)) (node (lf 3178765) (lf 9003002014245277368400) (lf 3178765) (lf 3178765))) (node (node (lf 88858040197222780681601030) (lf 8855274917277769089064) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50032947060747) (lf 14965997604) (lf 50032947060747) (lf 50032947060747)) (node (lf 1908841) (lf 945832893468000268) (lf 1908841) (lf 1908841)) (lf 3391821)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 1080956277062467624) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140365) (lf 990896932522786854) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835670185) (lf 8560136008302017871892) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 15944059559947) (lf 13826023502) (lf 15944059559947) (lf 15944059559947)) (node (lf 1369155863667130408) (lf 14630469708) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 8929206032956583854226) (lf 108864469663814) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867093) (lf 882796792335859750) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237139) (lf 12482723856) (lf 1237139) (lf 1237139)) (node (lf 68723839311901) (lf 8855401038958056620110) (lf 68723839311901) (lf 68723839311901)) (node (lf 1794139) (lf 1044916484389896200) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 1044938474623008828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221199) (lf 8043681221830785957916) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 122604942458892) (lf 127008023109831) (lf 127008023109831)) (node (lf 106994141370981130044981282) (lf 127550328864776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3309941) (lf 1409359877) (lf 1409359877)) (node (lf 3825541129) (lf 113261375242286) (lf 3825541129) (lf 3825541129)) (node (lf 131405532717255) (lf 1004423674591936554) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 1044916484390453268) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706443) (lf 954873085252239432) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 7379562422871689527354) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610181) (lf 1099000918181838922) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147447) (lf 936846584934170674) (lf 8121147447) (lf 8121147447))) (node (node (lf 12349341844) (lf 963875879145439248) (lf 12349341844) (lf 12349341844)) (node (lf 4362575929) (lf 122605478772744) (lf 4362575929) (lf 4362575929)) (node (lf 9224371956933029675210) (lf 828753594659684360) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 945863679793578052) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 95668786282536) (lf 1564815) (lf 1564815)) (node (lf 48933166964745) (lf 1004413777510744084) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 1044912086343516172) (lf 1876069) (lf 1876069)) (lf 3195187))) (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 1080959575597350958) (lf 11745452171) (lf 11745452171)) (node (lf 5436448785) (lf 101160975851576) (lf 5436448785) (lf 5436448785)) (node (lf 16040943791) (lf 103359999082532) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570224147) (lf 1117010368419266646) (lf 5570224147) (lf 5570224147)) (node (lf 1405158271937331240) (lf 8855401031261475225664) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 121510330671253) (lf 127556167467096) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077753) (lf 936849883469054008) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8043618171440365453450) (lf 1080977167783411728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 114362027737096) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 1044936275599491080) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 9003056051943247773766) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 117659019165736) (lf 417827) (lf 417827)) (node (lf 128107132035271) (lf 105015708942372) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 8117450174931155845132) (lf 7047274535) (lf 7047274535)) (lf 3195205))) (node (node (node (lf 9740205152083120300036) (lf 11274616867) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131403384938639) (lf 109964048269376) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618214931) (lf 1004411581708681284) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 990906273405468708) (lf 7852679219) (lf 7852679219))) (node (node (lf 1243039678521843730) (lf 92364077334544) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 94905178124558541550600218) (lf 954876376337989708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12618104419557713690646) (lf 936825693675814920) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1121531563521933496) (lf 9002893916859104002108) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88521223348365) (lf 95667980976156) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834058006599) (lf 860278797688422412) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827023) (lf 945864778902454280) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 9003002015344788996178) (lf 3293453) (lf 3293453))) (node (node (lf 100617059377319) (lf 7822284270745919422504) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 134153237332004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751456828358694338600) (lf 1098955282677694476) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 7896161319033439420456) (lf 3825541159) (lf 3825541159)) (node (lf 12249052440094493409292) (lf 1098983323579875366) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9150634525732254580904) (lf 8117450179329202356244) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42332338626565) (lf 14631329882) (lf 42332338626565) (lf 42332338626565)) (node (lf 63225878470707) (lf 13825441870) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972369477) (lf 1044957722384859206) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724918087124272316500) (lf 8560226090190170095654) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159251) (lf 13825064976) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 9150566961834990714964) (lf 12953559197) (lf 12953559197)) (node (lf 67626072694859) (lf 97859890610184) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105595) (lf 9003056046445689634876) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 963856087936237596) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 1044957718492545036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 1099005860212703240) (lf 1876163) (lf 1876163)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160359) (lf 136351119769646) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297806) (lf 882810542271004722) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16108044516) (lf 828753594659684388) (lf 16108044516) (lf 16108044516))) (node (node (lf 927837190347636870) (lf 116561319460940) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 135802102669479) (lf 7822320312737077985344) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995510293) (lf 1004423677142073424) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 846777890921480248) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107144219) (lf 927851479636181008) (lf 6107144219) (lf 6107144219)) (node (lf 869299194305118368) (lf 122606686879752) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9224371956382669815962) (lf 1044926379994693640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 1044942872669519940) (lf 2105473) (lf 2105473))) (node (node (lf 2214830097) (lf 783718699239850024) (lf 2214830097) (lf 2214830097)) (node (lf 44535120437257) (lf 122605479329812) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 7674674273965792755724) (lf 7852564549) (lf 7852564549)) (lf 3522871))) (node (node (node (lf 13355835527) (lf 107213658325008) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 9150666020136072118318) (lf 102816082649227) (lf 102816082649227)) (node (lf 132505178595529) (lf 1098983324787834936) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855513644349823500462) (lf 909834881834975268) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 131954482577520) (lf 10403094675) (lf 10403094675)) (node (lf 12416639145) (lf 954873077803089992) (lf 12416639145) (lf 12416639145)) (node (lf 990909030104334484) (lf 1044956072647655516) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955258445950812216) (lf 9002956965054864048184) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237020685) (lf 1080981565829988368) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681115943860034904130) (lf 12818513928) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8389369885) (lf 936852081955274760) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 990902974870650954) (lf 3293443) (lf 3293443))) (node (node (lf 1315073083908046852) (lf 11275305000) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1044949476249747652) (lf 122608700391460) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257863) (lf 7674755338759085572108) (lf 15638257863) (lf 15638257863)) (lf 3162439))) (node (node (node (lf 5033517067) (lf 864783491727163427) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664227982) (lf 117660629778496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020455122562727954) (lf 1004417079266902084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 127550328864804) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312403) (lf 1080956277062172688) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 963886874261880908) (lf 102816351084699) (lf 102816351084699)) (node (lf 999917328870719638) (lf 1098955282677071880) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615723) (lf 8560181066288524214332) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719763613) (lf 109961632350236) (lf 121508719763613) (lf 121508719763613)) (node (lf 47834057990151) (lf 1004400582834143244) (lf 47834057990151) (lf 47834057990151)) (node (lf 1585317652275527712) (lf 1098987168514752520) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3195157)) (node (node (lf 127005875314855) (lf 9150449844055423057960) (lf 127005875314855) (lf 127005875314855)) (node (lf 981897982089117834) (lf 1004400584578973734) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132506789404873) (lf 1098959680723779604) (lf 132506789404873) (lf 132506789404873)) (lf 3162451))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 127005875298439) (lf 8855337967672552390696) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132727140427) (lf 1004411579695415334) (lf 51132727140427) (lf 51132727140427)) (node (lf 136905372803301) (lf 7231970434992514236436) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 1080971124630487086) (lf 11476787339) (lf 11476787339)) (node (lf 4362461201) (lf 13422395464) (lf 4362461201) (lf 4362461201)) (node (lf 120410819158163) (lf 1044942878508122180) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880243) (lf 8117396146029278461990) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408773) (lf 900815587817930768) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150620029082) (lf 981902372551442508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401673) (lf 828743699054886920) (lf 5973401673) (lf 5973401673)) (node (lf 16846315707) (lf 936852082492309564) (lf 16846315707) (lf 16846315707))) (node (node (lf 6936696433977169445004) (lf 136349911810076) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821732469624815622) (lf 909832137485139980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 114355115524104) (lf 876645) (lf 876645)) (lf 3490077))) (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 1080956277868068904) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920481182758551566) (lf 1004411579963850794) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7181262891) (lf 9002920916466635718676) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246859) (lf 1597564) (lf 10537246859) (lf 10537246859)) (node (lf 1089973376620322978) (lf 136354072559706) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995624981) (lf 111063492919370) (lf 51132995624981) (lf 51132995624981)) (node (lf 136355885498596) (lf 7674692304856976687146) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12416376981) (lf 16643981328) (lf 12416376981) (lf 12416376981)) (node (lf 516151) (lf 14965792804) (lf 516151) (lf 516151)) (node (lf 121510733439131) (lf 111055640756232) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 909834882774548548) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 9150512887853136592924) (lf 1269911) (lf 1269911)) (node (lf 48933166964805) (lf 860278798225293332) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 8117234002149041668108) (lf 1892515) (lf 1892515)) (lf 3244331))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 15570763945) (lf 7896071250339426730030) (lf 15570763945) (lf 15570763945)) (node (lf 5436465225) (lf 105015306551346) (lf 5436465225) (lf 5436465225)) (node (lf 7449927727) (lf 936842186350477348) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 13087244364) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 927847081589702720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330785989) (lf 1004423677276291154) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781943) (lf 7748515317645549535288) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 113254932774928) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 105015708942344) (lf 581699) (lf 581699)) (node (lf 6241869853) (lf 1098971775351734280) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 7674755370644922777670) (lf 1056889) (lf 1056889))) (node (node (lf 532513) (lf 100066832859176) (lf 532513) (lf 532513)) (node (lf 48933703852041) (lf 1099000914557960212) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241477) (lf 7674692288364302270476) (lf 15638241477) (lf 15638241477)) (lf 3350935))) (node (node (node (lf 40133315338247) (lf 131954482479120) (lf 40133315338247) (lf 40133315338247)) (node (lf 12617859212) (lf 12214829110) (lf 12617859212) (lf 12617859212)) (node (lf 131955422773448) (lf 105015977639996) (lf 131955422773448) (lf 131955422773448)) (node (lf 16175194321) (lf 1098986069003108388) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013756563) (lf 85767007469584) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 7896161336625625464904) (lf 16711688377) (lf 16711688377)) (node (lf 1761367) (lf 666609712007053320) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 7305793462074738245692) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280076) (lf 92369446043676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111478853765) (lf 127558314950664) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832845012) (lf 891820483057057800) (lf 14832845012) (lf 14832845012)) (node (lf 3211529) (lf 1044949469739286608) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 7084387486198430908456) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 115461539381284) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 936825694213242892) (lf 16577781927) (lf 16577781927)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 8486322021408760414342) (lf 954855485617045544) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688525) (lf 1004418176765280294) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905372803273) (lf 7748479269057321205780) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624500363) (lf 12886237248) (lf 13624500363) (lf 13624500363)) (node (lf 7583834153) (lf 131954818023496) (lf 7583834153) (lf 7583834153)) (node (lf 8929206034056162730178) (lf 1004413780866187334) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 8560136018197622521894) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659603) (lf 1080959575597105168) (lf 5838659603) (lf 5838659603)) (node (lf 35738222026781) (lf 136347764326476) (lf 35738222026781) (lf 35738222026781)) (node (lf 8120901717) (lf 936830091722391560) (lf 8120901717) (lf 8120901717)) (node (lf 1130536563082215610) (lf 945859281747066940) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 8117414155484147122316) (lf 864776898684125212) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023060679) (lf 945860934504169484) (lf 127008023060679) (lf 127008023060679)) (node (lf 843843) (lf 115454627168264) (lf 843843) (lf 843843)) (lf 3522847))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 105564793733166) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858300559) (lf 1004418177033715754) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925291) (lf 8117513229723985657876) (lf 1925291) (lf 1925291))) (node (node (lf 5301739535) (lf 1116999922454822970) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 864791189114060854) (lf 1499191) (lf 1499191)) (node (lf 51133264076869) (lf 1044946177043005514) (lf 51133264076869) (lf 51133264076869)) (node (lf 136355885383892) (lf 936842186887659562) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 101165808402580) (lf 900825483422728208) (lf 101165808402580) (lf 101165808402580)) (node (lf 1564855) (lf 122604941836296) (lf 1564855) (lf 1564855)) (node (lf 120410684874907) (lf 120952453365768) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 8117504248913009967172) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 963856090486456348) (lf 1237135) (lf 1237135)) (node (lf 57729796874311) (lf 882810540257738772) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 909804095509135372) (lf 1990851) (lf 1990851)) (lf 3211569))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 8855337970971087274030) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436448841) (lf 1098983324385181746) (lf 5436448841) (lf 5436448841)) (node (lf 16175194319) (lf 1098979471933243428) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 1080980471888609364) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023607) (lf 1116998268757835840) (lf 66524816023607) (lf 66524816023607)) (node (lf 117112149942421) (lf 1099000918718709842) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926621122665) (lf 9002893914660080746552) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550627467) (lf 131948912148496) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 108864469516296) (lf 1630403) (lf 1630403)) (node (lf 51133398229021) (lf 936849882931986440) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249018049) (lf 8560235114981610897478) (lf 17249018049) (lf 17249018049))) (node (node (lf 303139) (lf 11274911784) (lf 303139) (lf 303139)) (node (lf 99135754527527676485861384) (lf 122606955348004) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 7453367388276404027404) (lf 1892455) (lf 1892455)) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 107212853313564) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91277957943849737030778894) (lf 116560715481146) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 63227757764691) (lf 1044957721713770556) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153054011731804368) (lf 936859778536783908) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1220629) (lf 837761893560287248) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 9150548940839411433544) (lf 33539064487979) (lf 33539064487979)) (node (lf 65426781003847) (lf 882782497342062600) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284712) (lf 882808886963765308) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572230805) (lf 8855193845887406506012) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670170696942895236) (lf 1004384090159480844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832795804) (lf 990899676335603720) (lf 14832795804) (lf 14832795804)) (node (lf 3195149) (lf 9003056057440805912656) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120685952419553314) (lf 9150422822457658785832) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 58829979639883) (lf 122610311200804) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738633) (lf 8117513225325939146764) (lf 66527500738633) (lf 66527500738633)) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 1116985074618302504) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458639373) (lf 1004423674323501094) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052579048063176) (lf 9002857866071852417044) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 42332338626571) (lf 14227767363) (lf 42332338626571) (lf 42332338626571)) (node (lf 1369155862459121680) (lf 16107044940) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 8929206034056095482002) (lf 122608834773062) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329300565) (lf 891803991590617126) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1237127) (lf 12885426192) (lf 1237127) (lf 1237127)) (node (lf 12953559227) (lf 9150548944137946316878) (lf 12953559227) (lf 12953559227)) (node (lf 51133398278219) (lf 1098959680723648520) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227422780) (lf 1098981670956761148) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 188431) (lf 9150485866255372320796) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 990896930777956364) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892581) (lf 134148203937800) (lf 1892581) (lf 1892581)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3342709) (lf 2483101701) (lf 2483101701)) (node (lf 7046897705) (lf 116559910174766) (lf 7046897705) (lf 7046897705)) (node (lf 113813078204559) (lf 1044940128319766570) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 1098959680724205588) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222791) (lf 109964250021960) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 864793388137316410) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 1004418179583852624) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 8117504239017405317170) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 1080969471201902608) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 12818087944) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8191345281055680184474) (lf 846767993437601800) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958079) (lf 8117513256112264724548) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 6862972514117985091624) (lf 1826959) (lf 1826959)) (node (lf 57729259986953) (lf 945860935041040404) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 7231871351402665394188) (lf 7852597349) (lf 7852597349)) (lf 3227955))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (node (lf 15772016811) (lf 8855392014166615818286) (lf 15772016811) (lf 15772016811)) (node (lf 7583965257) (lf 105015709204536) (lf 7583965257) (lf 7583965257)) (node (lf 16040911055) (lf 990895278289027108) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 117660831416406) (lf 5570256915) (lf 5570256915)) (node (lf 106115288719529) (lf 9150548936441364922432) (lf 106115288719529) (lf 106115288719529)) (node (lf 134705007206549) (lf 127558314950744) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528305946681) (lf 8560226100085774745656) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1286173) (lf 1117005965339246608) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 122609505796104) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 1098979471933243400) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 936859779073704010) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 119858042454056) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 105015977410596) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 8560172032700990390284) (lf 6912794663) (lf 6912794663)) (lf 3260741))) (node (node (node (lf 1138699) (lf 11275624488) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 12885524544) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020456222141603906) (lf 909834889686761540) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896979) (lf 1044949469739221028) (lf 7986896979) (lf 7986896979))) (node (node (lf 1243039678052057092) (lf 927833887449874448) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 103916399648939) (lf 963883575726948428) (lf 103916399648939) (lf 103916399648939)) (node (lf 135804116164807) (lf 76971719622664) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315186360) (lf 7674737350748855124028) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 103914654638229) (lf 7084333436405832597532) (lf 103914654638229) (lf 103914654638229)) (node (lf 56630687899719) (lf 1004393985764278284) (lf 56630687899719) (lf 56630687899719)) (node (lf 6241853521) (lf 108857557303304) (lf 6241853521) (lf 6241853521)) (node (lf 3326221) (lf 1044956066809086040) (lf 3326221) (lf 3326221))) (node (node (lf 96218610196615) (lf 7896071247040891846696) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410416439435) (lf 134155384815652) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751488355205487591464) (lf 8560280119092047478796) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 8043735271623384268840) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 1099000915765919782) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 9002893894868871446548) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 42333143965709) (lf 16107462768) (lf 42333143965709) (lf 42333143965709)) (node (lf 11289920813158002606098) (lf 117661971955796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327403610195) (lf 1098987173548294214) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724936101522781798484) (lf 8560280133385698639910) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429642899) (lf 14227767312) (lf 14429642899) (lf 14429642899)) (node (lf 105565801365660) (lf 1117009264142909524) (lf 105565801365660) (lf 105565801365660)) (node (lf 12765696388745191374874) (lf 101158828146696) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105591) (lf 7674737355146901635140) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 981870486714155036) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 1098983321835044876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876131) (lf 666609713080860684) (lf 1876131) (lf 1876131)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 12349415590) (lf 11677958190) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092566125265038) (lf 1004410480989077554) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 846767993437601828) (lf 1957999) (lf 1957999))) (node (node (lf 1140973577) (lf 117653516156963) (lf 1140973577) (lf 1140973577)) (node (lf 135801968418983) (lf 7896107289032050409536) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045589) (lf 1044957723055947856) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 8117414170323392626744) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107127819) (lf 954873077803057168) (lf 6107127819) (lf 6107127819)) (node (lf 1153027620231151800) (lf 105014769303560) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810525) (lf 1098969576328445960) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 1098986069003272260) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346525) (lf 7822203205952626606120) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745221) (lf 1004423673115541524) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 828739303156154380) (lf 7852564517) (lf 7852564517)) (lf 3211577))) (node (node (node (lf 11208417415) (lf 107214061027344) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 105565330604086) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131955422773448) (lf 1099000916973879352) (lf 131955422773448) (lf 131955422773448)) (node (lf 1974385) (lf 936856480001851428) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 136352529088632) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297257) (lf 981894675969966152) (lf 136901614297257) (lf 136901614297257)) (node (lf 1098999269653364884) (lf 1044957723861254236) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445145505848) (lf 990893079266000952) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51131384569877) (lf 1117010363385823248) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926090784102505085681668) (lf 14965997576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68725718556749) (lf 103359999082504) (lf 68725718556749) (lf 68725718556749)) (node (lf 3318163) (lf 8560280153176907939914) (lf 3318163) (lf 3318163))) (node (node (lf 1315106069458231330) (lf 6863008542915004121128) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 127556839325892) (lf 108864469516324) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638257831) (lf 909804096448970764) (lf 15638257831) (lf 15638257831)) (lf 3260743))) (node (node (node (lf 9597722763) (lf 107213658619944) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 119859653066816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 945863686705791044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 1044956066809085988) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295408787) (lf 1116985074618007568) (lf 14295408787) (lf 14295408787)) (node (lf 138001260109995) (lf 981901273039798348) (lf 138001260109995) (lf 138001260109995)) (node (lf 1108007568553951382) (lf 81366276538376) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 7674755365147364638780) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386137229) (lf 10469605404) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687883271) (lf 860290892316508172) (lf 56630687883271) (lf 56630687883271)) (node (lf 1585337443753328672) (lf 936859778536783880) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3277077)) (node (node (lf 127004935774343) (lf 864783495753891880) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053955576127045770) (lf 860288695038050342) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789404841) (lf 9002758786880050085908) (lf 132506789404841) (lf 132506789404841)) (lf 3277139))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 9150485872852442087464) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388921869) (lf 909832139229970470) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835899593) (lf 7305757411287486660628) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624270987) (lf 1116999921649516590) (lf 13624270987) (lf 13624270987)) (node (lf 7583834159) (lf 113263120072776) (lf 7583834159) (lf 7583834159)) (node (lf 133604958691475) (lf 1044957722250641476) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315731) (lf 8560118003799113007142) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670533) (lf 95662612267024) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150619963546) (lf 1117010363385823308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901719) (lf 846758097832804360) (lf 8120901719) (lf 8120901719)) (node (lf 16846250203) (lf 8117504244514963456060) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 10469998620) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393167559) (lf 1004413776973873164) (lf 118211393167559) (lf 118211393167559)) (node (lf 942181) (lf 990906273405468680) (lf 942181) (lf 942181)) (lf 3522845))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 1116985074887098408) (lf 3825541157) (lf 3825541157)) (node (lf 12322920481182758518798) (lf 1004413778987139114) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1958123) (lf 936830092259754004) (lf 1958123) (lf 1958123))) (node (node (lf 10537246853) (lf 107214866579514) (lf 10537246853) (lf 10537246853)) (node (lf 1089971177395601554) (lf 136355548954736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135158341) (lf 122609103208522) (lf 64327135158341) (lf 64327135158341)) (node (lf 136355885498580) (lf 7674728333653995716650) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 12416458901) (lf 1015824) (lf 12416458901) (lf 12416458901)) (node (lf 516143) (lf 122608700391487) (lf 516143) (lf 516143)) (node (lf 138003542139083) (lf 114354578292744) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 8117477227315245695044) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 8043735265026314502172) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 860280997248581652) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 9002677717688710758412) (lf 1990891) (lf 1990891)) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8855301942174068244526) (lf 1400875) (lf 1400875)) (node (lf 44535523123217) (lf 1004423675128807474) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449731119) (lf 936849882931986468) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957257) (lf 1117005970372755534) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 954868679756578880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206611) (lf 1044950575089516626) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 882806687940509752) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 116553870311440) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 105015977410568) (lf 614467) (lf 614467)) (node (lf 51133398294605) (lf 97862440861704) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056881) (lf 936857580050448454) (lf 1056881) (lf 1056881))) (node (node (lf 1319069) (lf 102265856147496) (lf 1319069) (lf 1319069)) (node (lf 57729796874249) (lf 105014500835364) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007269) (lf 846753701665669132) (lf 2007269) (lf 2007269)) (lf 3375425))) (node (node (node (lf 40133315338245) (lf 136352529055760) (lf 40133315338245) (lf 40133315338245)) (node (lf 1433647) (lf 105565599039546) (lf 1433647) (lf 1433647)) (node (lf 16107839688) (lf 990896933999181884) (lf 16107839688) (lf 16107839688)) (node (lf 17248952553) (lf 936857579513495588) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161240211) (lf 783718697226534928) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 8043735289215570313288) (lf 16711622825) (lf 16711622825)) (node (lf 48934106587207) (lf 76968229961736) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283577) (lf 7453367414664683094076) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663781805736230924) (lf 6715371533333206204444) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026937276696404162) (lf 134153237331976) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 121510666338460) (lf 909834881834975240) (lf 121510666338460) (lf 121510666338460)) (node (lf 3293449) (lf 1098992666073038928) (lf 3293449) (lf 3293449))) (node (node (lf 30239724216359) (lf 7379535391378320605224) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829174317131) (lf 122609640030244) (lf 58829174317131) (lf 58829174317131)) (node (lf 15503777959) (lf 8117504218126684389388) (lf 15503777959) (lf 15503777959)) (lf 3260747)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 963862685006004264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140421) (lf 105014501244966) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803241) (lf 846758099712180244) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583637521) (lf 13422788680) (lf 7583637521) (lf 7583637521)) (node (lf 8043744303020015894674) (lf 936857586962661446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 7453367402570055188518) (lf 2007157) (lf 2007157))) (node (node (lf 5838659591) (lf 1116988373152940048) (lf 5838659591) (lf 5838659591)) (node (lf 68723839311931) (lf 7896161339924160348238) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901705) (lf 81369766199304) (lf 8120901705) (lf 8120901705)) (node (lf 68727329235005) (lf 9002956967253887303740) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615890572) (lf 900805692481929244) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118210990497927) (lf 1004418175020449804) (lf 118210990497927) (lf 118210990497927)) (node (lf 843811) (lf 1044950569250865160) (lf 843811) (lf 843811)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 109962840309806) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967751) (lf 105014769680426) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943819) (lf 9002956945263654748180) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 107214866972730) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 9150485880549023481910) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672078421) (lf 1044957722653294666) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147495) (lf 9003001993354556440618) (lf 8121147495) (lf 8121147495))) (node (node (lf 12349259924) (lf 105558217064464) (lf 12349259924) (lf 12349259924)) (node (lf 1564847) (lf 81368088477704) (lf 1564847) (lf 1564847)) (node (lf 138003407855771) (lf 127550328438792) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023647) (lf 8560226106682844512324) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 981870488995971100) (lf 1564823) (lf 1564823)) (node (lf 44535120453641) (lf 1004410478975811604) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990819) (lf 936825693676011532) (lf 1990819) (lf 1990819)) (lf 3244337))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 927837185985052718) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535388905489) (lf 1099000916571226162) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194287) (lf 882808885621522468) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 1117009268907638868) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 105561438388288) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704470319253) (lf 120959097602136) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926621122649) (lf 891813887195267128) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14698111115) (lf 8322121744) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 122608834625544) (lf 1663171) (lf 1663171)) (node (lf 68725718605853) (lf 101160975794184) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248952513) (lf 990900775847395398) (lf 17248952513) (lf 17248952513))) (node (node (lf 319523) (lf 113260972589096) (lf 319523) (lf 319523)) (node (lf 114912455614661) (lf 105015306240036) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 7674728317161321299980) (lf 7449944167) (lf 7449944167)) (lf 3547567))) (node (node (node (lf 9740205152082650513412) (lf 1116999920441557020) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 136351925076026) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834460741651) (lf 1098983325056270396) (lf 47834460741651) (lf 47834460741651)) (node (lf 1990771) (lf 990902974870536228) (lf 1990771) (lf 1990771))) (node (node (lf 1243008891726479364) (lf 864783491727163408) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 32439015923739) (lf 9150566955237920948296) (lf 32439015923739) (lf 32439015923739)) (node (lf 47834326425623) (lf 891789696731021320) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360888) (lf 8117450201319434911804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572230797) (lf 9150341751067296202780) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 105012755988492) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1827035) (lf 1044942872669356040) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 990907372917162066) (lf 3244301) (lf 3244301))) (node (node (lf 88859811084653856798556166) (lf 7379562412976084877352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 127556167467044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205487820840) (lf 990868890010189836) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 7822347321140702724136) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493458500) (lf 1044940128051331110) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9150666052579048063144) (lf 7748515297854340235284) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 42333143932939) (lf 14228676692) (lf 42333143932939) (lf 42333143932939)) (node (lf 1466419) (lf 16643981388) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1004423676470984774) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 7674755353052736733222) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1499287) (lf 13422362640) (lf 1499287) (lf 1499287)) (node (lf 106115557187741) (lf 8043744303011894837332) (lf 106115557187741) (lf 106115557187741)) (node (lf 67626206978123) (lf 91262015537160) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025498824769596) (lf 8560280145480326545468) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 516119) (lf 900805695703154716) (lf 516119) (lf 516119)) (node (lf 8486466157489772093634) (lf 1004423672578670604) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925349) (lf 1044956066809085960) (lf 1925349) (lf 1925349)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 7046766601) (lf 117659421818926) (lf 7046766601) (lf 7046766601)) (node (lf 8781650092566125297862) (lf 1044957720505810986) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974507) (lf 9003001981259928535060) (lf 1974507) (lf 1974507))) (node (node (lf 13892706439) (lf 113262784528460) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 954865381221695546) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610133) (lf 114362027802704) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130803) (lf 7231970454783723536440) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378251) (lf 1116998268757737488) (lf 1946378251) (lf 1946378251)) (node (lf 106115557171361) (lf 14965571592) (lf 106115557171361) (lf 106115557171361)) (node (lf 9224371956933029675162) (lf 936839987327189000) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1827007) (lf 9002956971651933814852) (lf 1827007) (lf 1827007))) (node (node (lf 8191210140627507527822) (lf 7084333443002902364200) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933703852101) (lf 1004418175557320724) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 7674593209172499939340) (lf 7047258181) (lf 7047258181)) (lf 3424567))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 12550758539) (lf 8855401021365870575662) (lf 12550758539) (lf 12550758539)) (node (lf 5436416017) (lf 122607895248952) (lf 5436416017) (lf 5436416017)) (node (lf 16040911023) (lf 1044938474622779428) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 1117012567442522202) (lf 5570453523) (lf 5570453523)) (node (lf 12953526455) (lf 9150666030031676768320) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 134153237332056) (lf 134704470204565) (lf 134704470204565)) (node (lf 66527500640313) (lf 9002947957855609290808) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129505521677) (lf 1080980466318344208) (lf 51129505521677) (lf 51129505521677)) (node (lf 42336097181701) (lf 115461539381256) (lf 42336097181701) (lf 42336097181701)) (node (lf 8389369933) (lf 882808885621522440) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 8117504252211544850506) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 131952670539816) (lf 1400995) (lf 1400995)) (node (lf 1044949476249747652) (lf 122608163455012) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040927463) (lf 7674737324360576057356) (lf 16040927463) (lf 16040927463)) (lf 3293509))) (node (node (node (lf 2885787659) (lf 11274838056) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 113262583201856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102157552558725185994768402) (lf 1004413780731969604) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332435) (lf 1098992666072973348) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182981046450943836164) (lf 954855485616750608) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 981897974504865868) (lf 103916399648923) (lf 103916399648923)) (node (lf 118211661586583) (lf 990868890009567240) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410180968632) (lf 891816086218522684) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 121506840682645) (lf 102265050841116) (lf 121506840682645) (lf 121506840682645)) (node (lf 47833655336967) (lf 860280996711710732) (lf 47833655336967) (lf 47833655336967)) (node (lf 8657805401) (lf 990900775847247880) (lf 8657805401) (lf 8657805401)) (node (lf 3457297) (lf 1098999263142838360) (lf 3457297) (lf 3457297))) (node (node (lf 127005338443943) (lf 8043645199630836695080) (lf 127005338443943) (lf 127005338443943)) (node (lf 129206509461643) (lf 1004396186532397094) (lf 129206509461643) (lf 129206509461643)) (node (lf 108807751488355205353373736) (lf 9003001976861882023948) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 9150539916047970631720) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139655) (lf 1004400584847409194) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052578913616040) (lf 891794095985967124) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9887580933094851559428) (lf 16107724912) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920815357025861650) (lf 119860995244116) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 48933972369429) (lf 1099000917913403462) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641320661) (lf 9003001991155533185062) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159239) (lf 14362001424) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 9150566962934502342742) (lf 1564735) (lf 1564735)) (node (lf 12765696388745191309338) (lf 103358119837704) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105583) (lf 891820484265033796) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 1116978477548535836) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 1099000914021089292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925351) (lf 6936642381429482881036) (lf 1925351) (lf 1925351)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 127555698237606) (lf 7379562416274619760686) (lf 127555698237606) (lf 127555698237606)) (node (lf 8781650092016033906830) (lf 891817741525762098) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211051) (lf 936839987327189028) (lf 7584211051) (lf 7584211051))) (node (node (lf 44531361898505) (lf 117653516156995) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 8855337980866691924032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 115461539430482) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 8560136028093227171896) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 963880277192015888) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231151776) (lf 122606955347976) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6241869909) (lf 882798990016725000) (lf 6241869909) (lf 6241869909)) (node (lf 8658067569) (lf 8560280149878373056580) (lf 8658067569) (lf 8658067569))) (node (node (lf 270365) (lf 8855220874082240544808) (lf 270365) (lf 270365)) (node (lf 48933166948361) (lf 1044940126843371540) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 8560117989505461846028) (lf 6778560549) (lf 6778560549)) (lf 3359035))) (node (node (node (lf 13355901063) (lf 1335312) (lf 13355901063) (lf 13355901063)) (node (lf 1548459) (lf 109963377180726) (lf 1548459) (lf 1548459)) (node (lf 14027440328) (lf 882810542942093372) (lf 14027440328) (lf 14027440328)) (node (lf 7584161873) (lf 107758045659172) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161191059) (lf 756690501989793808) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 1080973869248512072) (lf 16711622839) (lf 16711622839)) (node (lf 1098995421161226388) (lf 1099000919389798492) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775554793) (lf 1044936275599753272) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569869) (lf 119855089664016) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681079912863791333380) (lf 120959097602056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 51132995575837) (lf 990895278289027080) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326211) (lf 945870276863344720) (lf 3326211) (lf 3326211))) (node (node (lf 10773348921001831055364) (lf 7379517376979811090472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127557309112518) (lf 122608834625572) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040911047) (lf 8117477196528920117260) (lf 16040911047) (lf 16040911047)) (lf 3293511))) (node (node (node (lf 10403029131) (lf 1080956280485314600) (lf 10403029131) (lf 10403029131)) (node (lf 4362461225) (lf 131954281152576) (lf 4362461225) (lf 4362461225)) (node (lf 120410953392339) (lf 1004418178778546244) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 1098999263142838308) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 92367298560016) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109979) (lf 1080980466318344268) (lf 138001260109979) (lf 138001260109979)) (node (lf 1108007568553853078) (lf 747678904554258440) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 909830484728037436) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 113260167282716) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768226848834) (lf 882810539720867852) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1585337443753263136) (lf 111056580591624) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3293461)) (node (node (lf 100617059360903) (lf 900812289551695912) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173196812426) (lf 860290894061338662) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835915977) (lf 801722103438393364) (lf 136904835915977) (lf 136904835915977)) (lf 3293523))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 8486322024707362447522) (lf 900812292772921384) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132458688581) (lf 1004413778718703654) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835899561) (lf 7453331363877431509012) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 13087719478) (lf 11476885643) (lf 11476885643)) (node (lf 7583686673) (lf 116561655005256) (lf 7583686673) (lf 7583686673)) (node (lf 133605361377491) (lf 1098986074036666436) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 7231970444888118886438) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 954858784151683088) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 1117012562409111628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426882121) (lf 891794094777597960) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250171) (lf 8560226102284798001212) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939732) (lf 7379562406379015110684) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127007486189767) (lf 936853735249412108) (lf 127007486189767) (lf 127007486189767)) (node (lf 876647) (lf 1044949469739221000) (lf 876647) (lf 876647)) (lf 3359007))) (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 100067235512366) (lf 2751766537) (lf 2751766537)) (node (lf 114912858300615) (lf 1004417077522071594) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056427) (lf 9002947938064399990804) (lf 2056427) (lf 2056427))) (node (node (lf 85771370446980) (lf 927848738104918074) (lf 85771370446980) (lf 85771370446980)) (node (lf 1089973376418857106) (lf 16644014200) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 46734814781461) (lf 990902981514461258) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117027414004498644) (lf 882798991359115306) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 101165808402580) (lf 1116992771199516688) (lf 101165808402580) (lf 101165808402580)) (node (lf 1581247) (lf 127558314950719) (lf 1581247) (lf 1581247)) (node (lf 121510733373595) (lf 115454224138248) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056415) (lf 8560199085085080240196) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 954848891231698972) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 1004396185324437524) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 846753699786424332) (lf 1925315) (lf 1925315)) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 9150449847353957941294) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583965263) (lf 1044940128856637490) (lf 7583965263) (lf 7583965263)) (node (lf 16175194347) (lf 101160975794212) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907356971112272592904) (lf 113262784905294) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1515577) (lf 981890277923455040) (lf 1515577) (lf 1515577)) (node (lf 121510330785941) (lf 1044957723190165586) (lf 121510330785941) (lf 121510330785941)) (node (lf 9150697582724241866934) (lf 8117450199120411656248) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627475) (lf 117653516156944) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 107764957872136) (lf 680003) (lf 680003)) (node (lf 51133398294557) (lf 1098976173398310920) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056833) (lf 8117504250012521594950) (lf 1056833) (lf 1056833))) (node (node (lf 12953329821) (lf 105564391079976) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745161) (lf 122606686879780) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876165) (lf 8117414146134136815628) (lf 1876165) (lf 1876165)) (lf 3408193))) (node (node (node (lf 9740061023700435124228) (lf 13087244304) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 109963645616186) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1004423675799896124) (lf 1728595) (lf 1728595)) (node (lf 16175145169) (lf 108857557303332) (lf 16175145169) (lf 16175145169))) (node (node (lf 14161436819) (lf 11274616848) (lf 14161436819) (lf 14161436819)) (node (lf 1116998273120780456) (lf 9150539933640156676168) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 65426915254343) (lf 828739301008310280) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641238713) (lf 7674728343549600366652) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86322065875085) (lf 7084306414808068325404) (lf 86322065875085) (lf 86322065875085)) (node (lf 954873085387358340) (lf 134155384815624) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14832844956) (lf 936856480001851400) (lf 14832844956) (lf 14832844956)) (node (lf 3326217) (lf 8560280156475442823248) (lf 3326217) (lf 3326217))) (node (node (lf 56628540203047) (lf 7822257249148155150376) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 12818513956) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266164902) (lf 8560226075896518934540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 981877083783921704) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 122606687289382) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 8117414150532183326740) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1155085) (lf 13423370312) (lf 1155085) (lf 1155085)) (node (lf 7583834129) (lf 14227767372) (lf 7583834129) (lf 7583834129)) (node (lf 8929188018558074372242) (lf 1004417079401119814) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867109) (lf 7674728331454972461094) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838921751) (lf 12214255632) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 8043744299713359953998) (lf 68723570860061) (lf 68723570860061)) (node (lf 12691900403601495457864) (lf 990873288056143880) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 14020102025499227619420) (lf 990895278289256508) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 221207) (lf 7822320292945868685340) (lf 221207) (lf 221207)) (node (lf 127007083520135) (lf 105012756414476) (lf 127007083520135) (lf 127007083520135)) (node (lf 942187) (lf 120952453791752) (lf 942187) (lf 942187)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3277173) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 11677564974) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858267791) (lf 122606955724842) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250187) (lf 990873288056700948) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222795) (lf 109964249628744) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 1116992771199696950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076821) (lf 1098989372571549770) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 882803389405626418) (lf 8121147479) (lf 8121147479))) (node (node (lf 12349341846) (lf 954868679756480528) (lf 12349341846) (lf 12349341846)) (node (lf 1581121) (lf 105013292728328) (lf 1581121) (lf 1581121)) (node (lf 138003407790235) (lf 134148203511816) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023615) (lf 9002947964452679057476) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 1116978477817331740) (lf 1826967) (lf 1826967)) (node (lf 57730333745223) (lf 909832138022010900) (lf 57730333745223) (lf 57730333745223)) (node (lf 8929278100447367282850) (lf 990868890009763852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162419))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 12550791339) (lf 954858784151928878) (lf 12550791339) (lf 12550791339)) (node (lf 7583965261) (lf 1004413779926663224) (lf 7583965261) (lf 7583965261)) (node (lf 16040943823) (lf 936852081955274788) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 116561319788628) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023593) (lf 8855392024062220468288) (lf 66524816023593) (lf 66524816023593)) (node (lf 134705007206597) (lf 122610311200856) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077785) (lf 909828285704781880) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698373275) (lf 963883575726948368) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 122609103093768) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 990893079265738760) (lf 6241820749) (lf 6241820749)) (node (lf 141303889133760) (lf 1044943972181147718) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 352291) (lf 116559507521576) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 122607492284452) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 882782498684698636) (lf 7047274567) (lf 7047274567)) (lf 3178821))) (node (node (node (lf 9740205152083120300038) (lf 878297596123529256) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 131403384971431) (lf 12483264570) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026216531) (lf 891820491177246788) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 114355115524132) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046450943836164) (lf 900812289282998288) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 67623924949035) (lf 981894678251782216) (lf 67623924949035) (lf 67623924949035)) (node (lf 12618104419557713788950) (lf 909804095508938760) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153058410315284664) (lf 8560172059089269456956) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730843) (lf 756690507627036700) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630279) (lf 122604942032908) (lf 1630279) (lf 1630279)) (node (lf 1827031) (lf 936857579513495560) (lf 1827031) (lf 1827031)) (node (lf 3260685) (lf 1098993765584666706) (lf 3260685) (lf 3260685))) (node (node (lf 88859811120682653817520134) (lf 864783492532666408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233316286277107722) (lf 127558314950692) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807456308923179341512744) (lf 1044912086343942156) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 8855364989270316662824) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249052440094493458444) (lf 1044957720237375526) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8855486620552901755048) (lf 882786896731209748) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 15944059559941) (lf 14362894422) (lf 15944059559941) (lf 15944059559941)) (node (lf 32439284424723) (lf 1015884) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133264076883) (lf 1044943978019749958) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724936103172250681444) (lf 936839987864404006) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1761431) (lf 622608) (lf 1761431) (lf 1761431)) (node (lf 12685107357) (lf 9150548947436481200212) (lf 12685107357) (lf 12685107357)) (node (lf 51133398212635) (lf 93461307228168) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093889000144529899582) (lf 9003002003250161090620) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10551816850932691550222) (lf 954848888547278876) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7896134315035445444742) (lf 1044940126306500620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990885) (lf 1098999263142838280) (lf 1990885) (lf 1990885)) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 131953073193006) (lf 57728185999369) (lf 57728185999369)) (node (lf 8191291231262545068174) (lf 1099000916034355242) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974501) (lf 9003056024455457079316) (lf 1974501) (lf 1974501))) (node (node (lf 13892968591) (lf 116553870311459) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 900825483691229248) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045637) (lf 122609505861712) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 7453331383668640809016) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959660571) (lf 109956263641104) (lf 3959660571) (lf 3959660571)) (node (lf 141300197728441) (lf 105014500835336) (lf 141300197728441) (lf 141300197728441)) (node (lf 9224371956933029609626) (lf 91265370996744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 990899676335767620) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1318945) (lf 7379481348182792060968) (lf 1318945) (lf 1318945)) (node (lf 57729796874309) (lf 105013293285396) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 7674611223571009454092) (lf 7047258149) (lf 7047258149)) (lf 3506487))) (node (node (node (lf 11208351879) (lf 92369915805712) (lf 11208351879) (lf 11208351879)) (node (lf 15772115115) (lf 9150548926545760272430) (lf 15772115115) (lf 15772115115)) (node (lf 7583965201) (lf 1044940129259290680) (lf 7583965201) (lf 7583965201)) (node (lf 16040714415) (lf 891820483057057828) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 119859854671962) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 927851479636213832) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098999269653364932) (lf 134155384815704) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643749955258445950943320) (lf 945857082723811384) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 33537050976269) (lf 981902372551442448) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042086981) (lf 122609640030216) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241755165) (lf 891816085010481160) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 8560226109981379395658) (lf 3285391) (lf 3285391))) (node (node (lf 1466531) (lf 136350717116456) (lf 1466531) (lf 1466531)) (node (lf 114362699792580) (lf 107764957872164) (lf 114362699792580) (lf 114362699792580)) (node (lf 16577798375) (lf 8117459182130410602508) (lf 16577798375) (lf 16577798375)) (lf 3342661))) (node (node (node (lf 5033271307) (lf 13087604776) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260750) (lf 116561118134336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 936856480001851455) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 120952453791780) (lf 7718199347) (lf 7718199347))) (node (node (lf 1243039678521843716) (lf 963862685005709328) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 138001394393267) (lf 1080977167783411788) (lf 138001394393267) (lf 138001394393267)) (node (lf 1108007568553951430) (lf 1044912086343319560) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 8117459208518689669180) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682637) (lf 105563585773596) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687948871) (lf 860285394758287372) (lf 56630687948871) (lf 56630687948871)) (node (lf 6241853473) (lf 1044943972181000200) (lf 6241853473) (lf 6241853473)) (node (lf 3178773) (lf 9003056064037875679324) (lf 3178773) (lf 3178773))) (node (node (lf 100616656707719) (lf 8855301938875533361192) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173398212802) (lf 860285396503117862) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803303) (lf 846758097832935444) (lf 136905372803303) (lf 136905372803303)) (lf 3539279)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 8043744278822639026216) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556295) (lf 882810541734133802) (lf 61028197556295) (lf 61028197556295)) (node (lf 1925227) (lf 8560181044298291658772) (lf 1925227) (lf 1925227))) (node (node (lf 9887797105876965343236) (lf 16644333688) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133603213631667) (lf 131955623329876) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995625029) (lf 1004417079669555274) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205973) (lf 828755795830571050) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642887) (lf 14630469648) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 981902374833176662) (lf 532543) (lf 532543)) (node (lf 121510733439179) (lf 107756703219720) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 8560181070686570725444) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 85770229088284) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 105013292859412) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 7674512144379207122956) (lf 1990887) (lf 1990887)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 15570641062) (lf 864786791067549742) (lf 15570641062) (lf 15570641062)) (node (lf 1712209) (lf 1004411580500721714) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 91265370996772) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957193) (lf 131954482479180) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 9150485886046581620800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 122609640079442) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 9002857885863061717048) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 1080973869248479248) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119008) (lf 105015306240008) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6241869901) (lf 936842186350477320) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 9003002007648207601732) (lf 1056893) (lf 1056893))) (node (node (lf 4362346513) (lf 9150368779262130241576) (lf 4362346513) (lf 4362346513)) (node (lf 57729259970569) (lf 1044957719029415956) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908965) (lf 9002839847275296391180) (lf 1908965) (lf 1908965)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 1597456) (lf 13356032135) (lf 13356032135)) (node (lf 1400973) (lf 116560447045686) (lf 1400973) (lf 1400973)) (node (lf 131955422773448) (lf 1004410481660166204) (lf 131955422773448) (lf 131955422773448)) (node (lf 13577380161132323209296) (lf 990899676335603748) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013723795) (lf 10469212176) (lf 12013723795) (lf 12013723795)) (node (lf 12953526441) (lf 109959484899400) (lf 12953526441) (lf 12953526441)) (node (lf 9003002017000365523092) (lf 1099005865245966440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554745) (lf 1098979471933505592) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127537679366701088780) (lf 1117024657037197328) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681115941660810297348) (lf 122610311200776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68725718491165) (lf 1044938474622779400) (lf 68725718491165) (lf 68725718491165)) (node (lf 3350935) (lf 8117513262709334491216) (lf 3350935) (lf 3350935))) (node (node (lf 10773348921001831055364) (lf 819747496258879528) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127557309112516) (lf 122609103093796) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040911015) (lf 8560199054298754662412) (lf 16040911015) (lf 16040911015)) (lf 3424585))) (node (node (node (lf 11476770955) (lf 11678277678) (lf 11476770955) (lf 11476770955)) (node (lf 3154452497) (lf 136352327729216) (lf 3154452497) (lf 3154452497)) (node (lf 133605092925651) (lf 122608700555332) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662515) (lf 1099005860212703268) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 11677319184) (lf 10537312389) (lf 10537312389)) (node (lf 7010609527555859234970) (lf 1117009263874179148) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076798001593970114710) (lf 765693303332175880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 8117477222917199183932) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730837) (lf 116558702215196) (lf 121508719730837) (lf 121508719730837)) (node (lf 98530627489893313900199942) (lf 1004410478438940684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585337443484827680) (lf 990902974870536200) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3326229)) (node (node (lf 127005875364007) (lf 7822320299542938452008) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 882810541465698342) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835915945) (lf 828743701202665492) (lf 136904835915945) (lf 136904835915945)) (lf 3342675))))))
set_option maxRecDepth 524288 in
private def p26779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x418e687815719e941866828ce902b2357282fce1b1e76127479a505d9c6a3cfc2538f70a03f0d0401f80f3203e0d7a247c689091d416e0a080a3030541662b786c1071613f2247c0e7091d0c0e1948302a0af068c09347a78f861e9a82acfeb038a068c0c3505381ba1242245c56d0ade122a828c5e30bbe1cda14dc1d10535291e1438a46a09f0d3c06e848ea09b0d3c247504b8b9e013c824c5f100da20964128765901a1d92823c115058541160e985db040d0c161948304a087050c0c44279865a09e2820c327038e0ce281fc5b50be140f60e78075049140ee13a90398caa19442d7450f89ca143a1adc34106b540de0e78075049940d61ef83db085a0e72819d0331e720ecc78e5033877e0e9c7a75031877e16d41af4f258822103c2028f2499cf030c0628ce6a05f045c27d502d865219ec33f8306a05706640d18128a0530ca433d867f0601409e0e7807904991f5640687d4a04b06640d1812ea047033c01e84a91f7a3f2a3bec80d0ef940862e286a29fab0d0420981591fa63f5480fc7d70eff1f0c3bf501d8b3a167c3854f9b8bca3e6a13dc7290e4a1c8c0ff82c5035609ea80dc50b0af540663a08332a02f1d1422b857ca02b028c0b880570055404e3cf878ca0230d2c2b8856f07391b8637086e90e6d403e03c824a9203094412983fc8f5f20ec3d7413185020a2c480412d825a066c098500d81ce124a157c323055d402e3ad87d0a01300d41ae50078696016405b839ca00b0ac47cd500381020fe2800c457088e250a3d4c84f0f51057e2be815f1fff20443c0c8430f0108260e982089ffb02041fd4f9b83a63e6a19fc3270e960b5c19f4ffb864e0cfa21cc571016e10e27fcc08107f93fde38084810a693fd63e488179032205a7f6c11503920b540974fe786521c1c32387369fcb15b419487090e6d3f8602383689fbb1a2407382a4831b19e42d786b70d4d062e0c5819903193f5625e80cd01e9077e2db81de9f8b0854628cf8d0fb301ac3b1c78f0eb720f43b140bd817a16fc76e47558086029a05ec5c70179042e00c80a6817b3534723822f021616c47c68d4d1d8a0efc2e2810b017a3b3c1a28edf0b621e543ad87d506ba0d7c2048407092a12f46dd8edb1bfe05f42b5475388ce135a37ac2870bdd1bc637a871b0de1042e0198e46817b02f41a0810a817b02f4085c5c71d8902f67ea85990b2a0ff405e8edb0b8a3b7c7ee8fd51a9a0efc7f087cf0ea61f641a885e90b3216542c983fb1fca3b441ef840d15b2135c23e810b0096013c7f6410b8bd20d442e28edf1faa35341df8fe10f9e1d4c3ec8fe507be106c3e887550ec63ea46a685990b263b341cd805f1d02088c03640bd8b8a3b7c7ee8fd51a9a0efc7f087d10eaa1d8c3e787530ff21f641a885e90b3216546288fe70a22147c7e28ed71bfe19bc23c8473000e042c06983fb1fca3b441ef80bd081e36ec7f9c04302fa029a05ec53b15b215844c68adf0e7e3f1c05e80689fcf3f542cc859507f93f7625e84b7094a37fc76d8ed701ba3f727f0c5b10b3216541af84b7094a3f841fe4fd59a9a171476f85b1004202046dd802f0b8e3b141a083bf1fe63f541af8fe71fba3b6a7f9cd4d010236ec01785b10faa1d6c3ca8e471fe308bc7c64fe78826101c7f34fdd8b32165c24a84a51fb93fbe24a80f283c3072c0f04fed87363b327f5c1c502553f8e7f18ec49fd308a47c64fe79d9e02046dd4fe58836109c76685cf009e0e027f1c3bf1a993f8676d851f1dad3f7e362812105813f7676b851f09213f6e32d845e9fb3033c0794fd782b202820eec03b039e16f40ee4fd586820d7401a8d4c9fa716e401f84bd06c13f4633286610e6d3f3e3438709054d3f3625480cf01e93f2e2dd81e09f931b1409084fa9f8f06f40cb857b0f0e213c4074fc58a22147c76b8fc3868e19bc06784789f8303d47dfc7930ef720a43bd4fbd8f261d5e3ab877b01e51f863f0883b0ed11b7636e86e30e6d3eee02283689f7306740cd82790e560b0a7dbc64d04f103661a680d89f6b176c11c82b700b6082a7d9c1251f5b048c0da40d98c66022c1fd40d781b2035c0da47999f5a1e6221cc657087109de19682769f0715c432b843c82e3059c0b880a3036a035c0e980a70056059c0b88f829f2b075c7ca479d8ae210e23afc75f0f391f7640687dc9f6320ec3f04faf8ea61f627d6c83b10411fae41687ea9f4f0d247d3479f90761e7a7d5c11703691fee3ab87fa9f53173c1c048238eaa208a3d8c5c31f511e6e3cd883d0f613ea61a483d306d13e9e2e484d506d909ce19682728f431e6c41e87a08f6720ec3cc47a38f6620d43d14fa5902a1dd641687749f47046c08f802a9f43047408c802a9f3f044c088802a867b0c9c19e4f9d8b7e19aa7cdc05f04153e663de884f107d3e5e06d82a48d571c8438e825104ed1a9635585970d493e5606d867f05493e4e0e28115025d3e460a0814507f93e3e1d283bf077635ca7c6c1cb03b93e2e0e9859f053e08327c4c7210e3209541824f878e421c640a1830288a73e1c227845308ae24da7c3cf871296115456e4f878896114449f4f8580ae3e0e02d81b49f030a14147890c9eff0b6408a812c9efb142c2808b1c9ef701141b64d9b8086041a018c0311ef600bc0198d9a9ef700c467d803919c500c60188037007a33927bcc1c30665) (q (ReplayFast.packedGroup 6 0x93c38c871d060a069486950f3849e43c686987250609412e2ac86fd209540c637e82f09f5715bc7d55015a0624052877c74d0cd5429e389882f0f8d405680a8923214e29fc553831714da1bf43a381c106122a542aa90c8a1db03fc07c802aa1d7200c27850e988fa40ba825c7452096405a873c7970fad439637f83e30a39049e1638126a1c702b421250e18e9a433a86fc7090a71433e0e490cea1bb18dc2d750d18a7214dc23e856aa02b43445528983154e156439f81bd0612248c80a8a7f06362a54228809b0afa0a0c408881b14721e043e5864d02ca210c86980eb058e436e0ce81ab024d4366359810f09e140562ac873f037a0c241898a6d202a435e37e85590e7e412a868c983154e434454a50d5822a0b02868c5590e7e06f4184844f0afa204441787130dfa29b418990d0a1a7093c13b50d194fe0a3c49150cf85be3fea866c7130f0b1e1442550cb833a06ac09450a786322a9c8188983037a1cfc2ac90a70af94326825857ca18f176c10450c58b8e0d92861c5e50735430637d851c8f871f0c42450b9837a42e285fc1c50202061285ec14f0e1214da85dc72b09f942e680b8fff02c542de0758128a16b3fd42be50b3822a04aa858c1631ffe15f2857c7510f9d42b612790ab8c9a09da854c65704ed429e408882f06120c4c53690a58dfa1c4a849c6fb0a3541f62048e5aa0bf0404094504b8e26411e4178810a07720bc3895031a01e248a811c75d101d406e0cb881ca03316e484550158afa403e2288a94a013193413a47c18f82206a7f4c0e70d120a9a7eac00f0036041a7e5c04320293f162e286389f730cac8234fa9865a40ea7bcc3b32095057e0de815e920300cc7e2485583a641f2429d06d20bd21463a1901a909f0ca4849484d806a40c2098c28d0261210e18f90189083072c811483d8682402241dc03f1fa920e6311900e906b0d34480482d833e3ee240cc3431f51203601e8fca901716ec0f041df8396077a1f8c5b71fd107660e581d8849b073c126424b839e092a1f6c34507e10df61a1837c87070d0c1c141ef839a07ba0f5c1cd03d507b60e681ec83d307340f44325868a0fb2135c32504d5076e0e581da8493073c124429d83a20a723e6c31f1ef10cce18f833286bb0d041ae435986820d621b0c34106c111de1a3847686ff0d0c1bf438186860e02239c34708e511ee1a3847a88eb0d1c23a47878f9a1e1a3e5c7cd0f951f063e687c08f731f343dc41979032065a3c1c8190f051fb640c87ec8f872064405400d8f8600323cbc7c30f2d1dce3e187728ecf1f0c3b34759901a1d623b8c80d0ee11ff640687fc905720b441547f5905a1fd2400c8391001200e41c88028fbf20e43ef482f90862102404c84310111fa642187e88f17213c3c5475d909e1d72403c84f100d1fbe42787ee8f7b213c3de4829905220ba402c82910091f8e41a87e28f5b20d43d6476d906a1db23ddc83d0f751eae41e87aa8b2320ec2c8475190761d423fcc83b0ff11c5e42a8716903f214438b481d90a61c5a3c5c84d0e2d164640e85908f13207c2c841978f12065a3c3c78b032d1d763c38196801b1d7400647598eb200323a8c7510019428e02384d106d90bc619082f087df0d141f74479868e11e283dc34920f541be0e1906e9ef70d247bd502f8ade40ba829c34f20a540162f29004a02f070480b50278c46409a801c34d20054036344900c9ff30d347fc4fd386823f4a7e7c1d71f9d3ff61a68ffc9fc30d247f04fbb86923eea7fbc56d1fed3ede1968fb684eb0cb413a443d8ae210f21b5c34906d50da61a483688a6315b4298436786920d9a1b6c34906d90d961a4836487ff0d341ff43f9869a0fe21fbc34d07ed3e5e0eb8f96886f15c421b44358ae210d221dc57108750afe19582be85870cac16142c586560b12183c329060d0c06194830085ff0ca417f420b83a6082a103c1d3040d08360e9820c8543075c15042a583ae0a92249c34f092512361a7848c840b074c102439b86960e6a27fc56f09fd13f62b784fc89f715bc27d42bd86560af2160c32b05811aae05786aa8553075c15442a383ae0a8a153c1d7054d096e0ea825a873b0d2c1ce439986960e621cac34b07290e5e1a5839687f70d341fd43fd869a0ff2248c34f092113de2b784f689f315bc27c433b864e0cea19cc327067114e62b685388a6b15b429a45338ada14ca29bc56d0a6d3e461a68f90a0ef0d2c83b507185ba41c2245c34f09153f262b78fc89fbb075c7ee4fdf86563f7a850c0450f613ed60e98fb49f4f011c7d3509f8b821a8a84ec64d0cd5426e01f835ea133170430a90978b3e1a8a84ac11702511ed641c87b4a113422434c5093849e0bfa848c11505ce04b2847c1c5025142360a18182a1171a641af90898faa20c2843c1c7067942161448922a107072419e5081830605142b1507f8efa20c283ec05720ea082283dc5c706d941e602f83daa0ef017c2f2839ca0eb02cc057802a86bf0d041af50738b42007c104507186561aec08a82c0a0df1d1c2bd5001889e40027c4c14b1f1141b6836849b096a12c470a506da0da12a42528e16a0db38a425e8f30891f0d3c2475059822e4162835c4a91e6541a62df86188f0b1f343c250678bb61862832c6490c8e16ba831c32b022a0af2830c813106f20e441b4ce3a0c2418c0ad815d19c5) (ReplayFast.packedGroup 6 0x1a5e34b8bc496e305f459bc081014d2a7e3b687908d2f30145b88bff0d2e45ec8b98bf7035a0ca40cf83270252011c59b879310522a7c26a84d10202306460885bb0ce21a6c386831b17f92a7e2e1832d064e29dc519836b050a183c54f4b378d2e2cdc019820f03b130165b88bff22f612542e181ad033e0db4023812896e31a5c59b8033041e16f47c687950faa30341de835f16e20d725d1c5c10d4d2dc624a84b3093212ac2588ba31812304460c80dd0cfa414c28f8c0508122dc48c1c17d1b35460633e86a8a2ff060c0ab897592ee25d41868984a2fb1b3c491517b847e1a5a8bcc3b30b9e013c1c14c15807a30528bbc3a50b9e40fa8bac5d9073545ce34b820f06520cac15182a11fba446c33f80c918122e8c60c84a9007a16ec60acfbd1f191a5e1958697064e296c4e1832d182945be8b382e6982b09f45134bfb81d645a234bcbc5166e089c1958329033e0c9c8b681ad0252446c5fb8bfb166e45bc60a86e7183219c45e285bb0066303436489c5138e3e343c988290d321a5c256830d18222ff48b8c17f063545be5e28033181a0c9c19683c7045e077c4e389b10f2a1d941418070a2db06b40cf812ea2d719f48295169835a067c0944bfb86560c9c49182e717f60b2c16689c6a2cf1c8439786eaa2cb040418d516386421bf43c5516194e20c34533515f92f22a341878a66a2bb439c7c6515b83aa074c13a510f8d0e443a842c02b20ea42128acc09b0372058a8abc27704f2094c0fa85ae8daf1abc28386d6a2ab1ddc07951538c5618e28a8c74302bd44760e080ab223a15fa8a7c1c906714536019822b0b76452e03691498ec63e328a3c04d006a01b4805835a8f73053c3848534826b1cfc3dc4095812a04d40b1433d86320cf28a1c2e1228545163cb8788a2871d2c7fd50a9861e42a28a0d141046a089c72451419aa208a468d513f9f4613f289ec3210dfa18fc3c5513b824213fa89cc6fb2191039635786d881c3039407081b4a26f15542ab853f135911f623e84f6a26b15542ab854f134d254e228844112a544ce19481430369228605a864b114143360a183049273195c05b843a8f6f043c866461d879e090a30dc44108a2112c49c42af8c36164c30e4197821e1acc0cb87b7055d44c605981fd04f144be07d8103005544b623e84faa257097c1825129809a07ba893c261217d43ae32b90eaa24b04040c351238ab215544ce5121854e3f3c3448534a23b108c3fac7f51029446e06d82a0a233048427e47b98af6411c3884717855e1ee438b50c98e7e432288bd07504f144461a7834d0a6543ae05b8278a19b1acc15750b9825e04b40818f9e8fe743ac3f947f78f0e1fda82ac2d31ff61c6c38e90548f7f1e0c3df50a9826e1bf48668162a10b094413b451b8272146a82ac1f104f206ac161501588fa3f22807c31322353e7605b90a8954f027c51cc7730fad248e51c8922954b011483d4a958652444253fcf131c1a12f47754a6da08e15ea51cd00f05e1275e26a836a93073e7c09748a1871210ea404c8091021227e873835e85e3415453f892303820bc480a88a1113e260c842828f0506275c5528a39154e44647ce8a6d061a2a527cec64d028643d412783050cd63e7438187070bf616ba54aca7f05e22a9c3a08a95222e4054782816d04be42e437b86fd060a29b288cc2f1050628e45539015223229b418691079b8602fc6ac50b9a22e4322551c1c50305260e82a8a7f124607044c1828314722a9c85c808f21ee156455150b985e22a9c80a8311152a026c6e150559246415480a910d154a41041469106a0ab415480a90fb15494156491901513060a1c51c90b9011e446c536813720aa2a5288dd0f5049e0cf40cc819d21e142e61438a39202a44645368137152a026c82ac55721720c3c5534c67826e319a825c13f028200aa818c11709f9319e18790308fe320243f847bd838a0404815818285e32a9c80a904b223a443453f87471246070414489d7050628e454a91170afa204441788a1113e448c052912105e229b4879819d22350bc6825911d124640548868a7f0512275c1418a390e8e070454a91170afa2044417880f0f7a448c89080a50c9a0cb445086fd061a319c82a80b71f6e09dc0b88245038a061c09982f0a0ab4054825911d221a29fc3a3892303820a244eb828314722a5488b857d10361f2c18687cd058e204441791232242028c05288a1113e1174307824103e600ac07c9054a2432a5488b864d202a443453f88a1113e05b48908a6d049e09d418281f50e061c1c86e5123952a445c80a910d14fe446453691218e8e447e37e830d0e254476491904b202a2a94147828d14fe275c16f9040a237050c42790f3030e036c83a5119849e098a88bc555154d445635e8736a2270f8c3228422a2231c0c181910f8d061cda886c1c722171d3419e5109838a061a883c2df13ad44162f8910390461e3a880cf9108791f263e488170afd43ce0a190f2a1ff1c1c18250fd8ea243e63c681e0a097248c87c89d720960a2453f504ba096405487dc74d2105435e18790d6a1f32a544c185571246026c0dc904b21c229fc3a3857d050628e45538aa390221e040dc90150622435c0b18a6d026604e41278aa30e120c12825c98312462a942308aa7050e28e405b865721a629b4187904aa1ef156439f857ca1eb))) (q (q (ReplayFast.packedGroup 6 0x2f241788bd304ce0ca41968327145228ac1868a3a96d3099c51d4b3b8f6607b205dc295017616f42dd8c8681772cec8b38bab01762e6c5d59167167602ec5b48c0d1716010463d917681772ebc05d4bb384223e325d7cc0d175e129c25e919719912ebe0208c7b1f1a1e543be8baf02a603da5d7c32906560a845d2c0130042029a0cbc2151f1902ee194832b177a0a8c6068bb317fe465c5e0866f094a0a54178832d064e16947ec8ba501761374108826713762904483860d051e294a05dc5a51fb22e942cb859f00820bc40e6831d0422099c7c6878d0f2a1e443cf87b30ff21f543d6883906be2ebc1cf8ff90c26144432d847908e60a441498b2f000e034c0df80bb032e07a25cdd197173545de8bb8f8c870716fc1c14c7b84220bc25d5d16718f62eaa8bbc4a9019e3ef263dcc0d18f6210414a8c86a2cf0ca4195911a83cf079c12385908523099c1484fd986520cb48e04caf85e2078c11d4bf7809a01b259dc3290656446c8b38c0d16762ecc5fb8499176d2fde0208bf718530d7c3eb879707e12fde1dd8bb69677459c02082f1042e30340ef87950efa1f5459d84bd06be0eec7ec8cbc96770ca41958b3b17ee2e6a59dc04105e2085c0ef87950faa32bc59d832906560cb403f825b0b4a0a8a59dc341181a30a4253884d167532be02082f1042e077c6068329065632bc5fb8cc8995f0bc42e883290656033c25382a30cda19fc1a082f1039a1e343fc859108f2188c288918b195d459e6068c7b068e2df417885d1042e0a540e6832906560cb4150911b0546321c0648021175619b42d2803d0952096c0ef8c1f0f1a1fe42c884790c4614448c58c72a2cb0ca4196862b2381453628983ee99a3173c1d58cc58cba17ba64dcc9b006a00bc5be4c9b968e00ec5944b8396ea46dc5c14c978b9e17ba641c7691f620c92637cc6f19220f0c6464c6f875a0ec465a469786520cb45fd42f18d2e46641784c4b8cfa16ba61ec03506be402c0354bfb84c618ac12d43838cce184a178c2f107062fc65f885b70b6a2f5a5f8cc830b7a2fb21c1c2f107061a5a5f1c59d0c712f6e2d28638973f0a3c1438a40967f18a47fe43838e421cbc59f8bf1173e1bcc5eb81ad033e0e0c0944b9f924617148c88bdb17ae2fb41d291c5179a2f8c5cf838317a21b545f34be3819a407c24a84a70d4e19f45f14bf197da2fc48b389230d9e2f9a59fd1910e421cbc59f8bfb192e326c375919112461b3c6484bfb86560cb419391d117f6337c8b38c3d041e0814173804b16c2315c1d3914c987b01047c687950faa46f41af84b119a12fee390872f17f61bac1d2804106560c9c49182e7041e3e343ca8765238e2d943678b5897f71c8439786ed18a6248a59fcbfb232231bc59f8c3d074e45945de81ad0e5e13f41ed8cd1151213946258cc4a2cb0e9c0278041045e452a61ec041068217148c88c97045e3e343ca87d5109a12548b285c506560cb435482430b3e081a59fd19116c22d2c3468c6f167e4644194832b065a0e948bb820f187a081410380190b3a096c1ed8b3b05d6299a637d19118de47466418b47045e00cc1d9804f2295473e2d286a2870717141c14c4b8cfa0374266904c87072f9c8c88bdb1666013c01a8bed074a173c8b28c4b0f9e13347d78be309ca0e0a8e6c49506bd45968c88c4b092a0d7c1de903298970cac19686a90d4a167c1728206987b0cac196820f040e164c2cf8c3d19be08bc5b24c3d86520c9c1148c69177a45943544b3fa38a46446258c3d188e45dc1178b3ea2ef01047c683a50f2a1e3c3ea882306be45dc24a86c90d49472e195832722dd472644f8f8ca38f013c03651c586520cac19691c385460a842cf801b041930f6194832b1879321e194832b190e2fdc61c4c3d987a2fdc64d51c180fe096a8dfc075013d46f61d18cd0a377083c7c651b9a2ba0d728d9c04f236546de194832d236b18cc045825aa3671f5c3b3806c85e3171c17851b1a32611da8d7c03303bd46b688185eea35700cc8a551a9899604a27bcc0331ef10bc68d482f10d2d46a634b9199835a067c195832d233241128d3c00f06d146963118324a3470a3c1438a3ea343004c1b6519f925a2414142894aa33b16741fd519b8a26266a8ccc239025d0bc68c881ad033e04a40238fe106da0f7421f82f0a32f0ca41958bf68fb71fec3ed51058b6e44140ef42f18e5e46440d68721033e0cac193812f02523e9c26586eb05ce083c8cc82f116c2466c5ac42f18e421cbc375839f009e0bc46688be70066465a178d19d00662fb41788bf0a33b013c036875b0f1e467466f8bed0b763e328cec04f00da1d847d785cf232a0e0c2728cc8a3331c8439786eb233232428cdc2f116c9466664b8c9b05e31b3c178519783be1d8c03651958b661b3c7bc4fdb88363f6a40cc78d1f5e20628c9c7fd0f291d663ac8794a3230cac1968c598bca017c1064c5398a6316466a86d119a1316636a86d319bd314e6298c570d9e31628c7c60b0dd5463600c820ca31718a47fc51898b86428a8c3c077230b1e543b880a0a2f7109c06c51738a3e3fe27bdcfbd03c1306636784b50d3130462e484cf1ef53036194832b01ce1a241544c098c5218e2602c1d9153e027a001c003000a09343d1829c97ff06b40cf812697fb29f41418a3697ef19fc1514a6f861629ba5e2c0750141) (ReplayFast.packedGroup 6 0x7be39d86f90b961ecc5968d0d0d9e34442ed8cfd042207b40f786410d621c5a004c3770cde02741b184950b8e011c016800f068e187c2ce8629048e002c00480cf19f62cbc5988d090b76202c3c687931f6216444148d0d0d321b2436786d31a22340c30c823919fa174c683839908360c9420283831a15091e04e83770c5219bc1b18495008e00b4007842b19f634240e585bb00ee43e42ce861f068e1fe42c8875108ee138c1bd8246885702741bb88410b3a19bc24a802d175e0df2214c077081645321bec363092a003c23b8d2909c613941cd8d2086ef0ddc6c08d2f008e344c067809d092a00b400980110c520ff4288837d0f3e1fe423c8a5f0b1e16143368d471f82358412e8d43206e0ba4153437d813a011c68980cf005a1ddc7f74377808e344c0678d2f013a0d8c24a802d001e10a46c98d9922aa01dc0e580cf068e1fe43a88377085616141be442b819e3dea214c0cf1f7a0fc21c1c6670c72167431386250dc20e0a1bec47709c6139464343778bb6176469d80551af10aa62ec8398848f0e6c683409d808e0aa46898047236219bc0238cfb0b76171c1b2802d0022003c233809d19fe01d41be837708ea144432183fb08523e7430e8a4f0d5a091c3dc8ab4885300440238cff0c860fec2e3836508ea144403a8cfb073e00b430e86ad1a1e104468583cd07a610ac2148d071a2234341f884e508f61e52356cf9d19fe18e422c8d0b0186241c1238929062e15aa30ec04719fe33ec016800f1f3a18743c68f8d07e2083c1088d11218e33f230ec04719f6072c00783470f3e1fe42c8824b14be11cc2e582671a0233f4104820d0562187468384e51a19190e00880470b8e0d9423a851119f6072c01683471a12188c28c84051a160f341e98d071a22173c8a283f08a33188c03a83ef0fce1e9c3b987970496027c13f8f8c88eb0ff4684856308e90dde03a861f0b3a189c3148d090fb60ddc28c8aa086ef342433785bb0396144487c83471f621fe42c883ed08e6106c1bb84e3073a341a28cc3090cde16ec0e58b2d068e2a7428c81e10f1a1e4c3cf85911052092c34c86430e761ab481d881e8fb7119c29d87da86fb0114131409d808e33ec2dd85c706ca00b4008862b06fa34241fd83fd0a2202743ff879703c1027633784790012362431585bb03c21e543c9877110521a6c38686391a1e116404e8d0a86fb19bc02385c7008a0df40a9825d0ad6338a23ac4751a1d0df61be83649b130974682437d80ee011c67d85bb005a0df40f084050f26342c41483d30d3234443678d0c86fb16ec8c281e085530aa46c4837d0ac612a433780cf005a144423c87ff0efe3f326c4cd8906f90276061809d1b13054c2b549a782ae3f321bec8410952033c2e38365008a011c01680111a5605641be47db8a6211d6289840b15f50df6695866f08ce0df412e8d1708ea1f6c31386291a4614c42898afa8fb72f143b487f908f2144428983fd1a4511d6208840b1a4a348c31483fb08b218e21becd2b1a3a062c38689a685530aa424e8d9285531f6c6cc8d2f019e171c1b2839f005a00540098011069236241e68d791b26139423a8d790b9e16dc0e580cf068e119c30f85a50c56350c1f8878d0f3e0df42c8903715f219dc1748b930552351a23acd790b9e16dc11491771b2635e427284670ff20df423b8af90cda13dc36085ae86fb3ebc3fc837d08ea106c1f191bb1b0136262db8d8923a2464c6bc822907e2440c66851d19b1218a46c0840523a1464e6c480cf23a210146c083fb07fa0e1c28885af0cda11e48c983f09f83055c7e081e0a3a336240618944a37718a41fd47db9a5e033c2e38365073e00b4008800f08ce0f4c1e78d931b1235e424e84e523a210146c0862907f60ff420d89390a221f6c23a85cb0b02174c3ff8d3b0f2e46ec10451d18fba2be28e0c63307f946f68818f8ca363126c68651998ac605142b551918ac615ac0a28538a2ef1e347c65167845e19bc06a91b1235d44ee2e783b3009e0e02894c2b104153fe62e89128990f0e6c6bc47db86fa1f6c23a4baf975e1ffa3eec11709f111ee3fe87dd083610f41bf837d07fa001c2c4851108f52e4e362913a971716542c98427073200641fd4b83808207825bdc039006633aa5bbc25502960bfa3cdc0d5053a1e6c0f04b2996522dda5bac5bd00823e32594cb75171e12542de804103c21e543ea835f077a2ca25bacb7516f62e1c5c98b8b17063fe42558b8e97172e4c39481a707c214dc8b58b8b1737127c6434b8786520c9c8b84b758b7a01040f0878d0f2a1ebc3ea8b9b16ea2e3c24c8bff17152dd602085bd03c21e343d787950faa2e6c1a081e7008216f41af836116ea2e0c2008b870b8a18ac31c8667172e0eec5c74b9b892a1334269836117162e4c33b80d5080e0a741758b828f371ebc3c6429b97361e347c685850b020a6c3cd81ea97371ecc3d78b9a9ff316f402083411ff1297e06a8a5e9ff307840f3878c94bf19dc23c42998b8a1aa20f3c2f1039a0ca4195832d14be29ac519829903cd3f6614381ec99932ecc1784bff8b8a46025e6c2eb19912f261948bff17a602ec5e68b6d22ca2f2417582f1065a33261338a28990f144c54e4bff84c22db25d7c77f01e52eae3af87d6973707ac2c4829a817702ec5b6832906560a84151802104c20ca42d2832d04b6)) (q (ReplayFast.packedGroup 6 0x6847d38128801706bc0d080ef001602445bc8c848123025c66981af034204a400580ef092a190c65680910ade15c426984cd19b6331c2038bef09ca326483b8947182d002e0058b990ada03cc66d895719c203cc66d84df190a16e407784950ade15b45df876f069e40346248cd3019a268480f476f81e6336c26f84dd01dd137e5b189a881e706bc0d0812901e632142e3800b17323eec6698643195a02445938cc70a2613945b58c9908060f3465d40f38a7603bc3218cad0ada0d4420380f302020d6e4bd8543152103ce6428ce1092a15bc2b68bbf09be00fc7e9834f201a1f5c624877f019a03ca077c56f0ada03bc66387ff091a122c40f8bbf0026032400d859f0b2e33848088c990c3e336c25d8643195a02442b8836d190a16e4203901f06e22bc2077c643195a02442b6861f19b6144c669849709ca32642b9850319762b941e68afb080e3212005c643195a15b4005876f19b6102c3f18c8501de207c6638513093e2bea077c7e3190a00ec3218cad0ede336c205856f0ada12545d78cc7069e40342668c49177e334c066815901de1dec3e989a106b52ebe3b784950fc6321401d8643195a336c2058091035e15bc39685710a262ebc66984e5193241dc4d0835b0f9e1fe452f8c491f2a19fc16182dd20412ebe23384d88fc706bc0d087e316f3135409447e38ede17143218cad19b6102c047856f034206a42b6836d1f4e004c5df8185091a05648cd8cc68edf26a43b6c56d09a6158a005c643195a01dc670800b19b626a43b787ff198e1f8c5b18c85094a00ec2dc8b2f0f9e1db46694b638b8e428a597c40906c11f8e3ff8cc7012211b4238856d0e3e1cb466986eb0a0a2c623b7c9a919c2190c656807701221c7c396856d092a13442638c85198e334c3758409007616e41b087cf0eda11c4597476d8ae215bc04884e5193241dc60b81cd0c8632b41a28751009a2d8a005cce10c8632b403b840b0eda30d45d78b79177e056425d80a10ede1dc43bd879501de002c3f14b79975e190c656840b19c201dc5bc8c850b7212dc4a787d70ee602840ae825d18d52ebe01b803b177e32145bcc643195a102c0488b27198e144c5b5c71f0e5a334c375856d165f14145834b2789961ffa3b6cce1039e190c656876d0f221f8c5df8b2700722fba593c40b164e331c5f785130b7614623f1c80d17dd1db6311840b00ee1db43f18429198e2c9c5df80371fad2c9e3ff84cb092a32145f7803b0b722c3e1b08b0da1ce2e0a319c56d0ae2022c31983fe956b03ac4d44a9d8ada159a4d0c3bd16c51a5641486948ffb15bc2b687fc928f251c5b14999808245741b0494f88260d824a3c215228d22f683f869a917706bc0d0812e812f2d8c1de8cd2812306bc0d08091025215bc2b88af30ada2c3c29f8cdb128e2cb466980970ffe2c34663849b09322a74670409781d615b42b8856f161e14fc38f872d0202134c4d086eb0272026c8a88b128123251c0e08571165a32ec22e839f164e1c7c2b7872d0ada02ac4a788bd160622ec5b189a901d62ad457c81011332150c09c8cdb09a6134426386eb190a0f6c6638b0520ee1d0c60b857d02be203c048875d01a2025c1ad804d215d2ad6669871f0ade1cb424a850b0ffe2c1466386eb09322a767d38c84935306bc0d08128929f06bc0d08129129e336c29f89a8929f15b44a78c850c8632b42048b9912af05f42b3494f8ada15c455a90a307c616541fb8cac928f15c42b7856d128e253c54e8956965b15bc2b88b2d128e11044a74b2d8ade15c4224845115e526a62b7856d0a9e155c58a810113512ad6669856f0ada2c0c38f872d1f4e1bac7be8b15020213444d4855719b52a761f186431959293e01780bf134f452403848518a1a0e7c2b7857119a62d6c3d2c3bf076631fc6498397072a003c2c983688c3b15bc2b88b990b6a18745c888510f4a269c527835f0fae1d9c59591b3170241dc5fb8b72949f00d459549a7892a12643ff8b8c8f4b1e945cc492981ba124a428cb9916d600fc30e85b5172212cc1af87d70efe2dac079856f0ada032406780cd171a2de434484928fff15bc2b687fe903f19f424547ff81ba12323fec34f20191e961148b6e8e2f17bc7ec806a8d5b2e0483b8b728c8715b42b886418c520fda30fc56d0ac518761df8b2a8ba71cfc38a45858e12053c182447b83920b8c7fd423d83a608f21bec05f21850dde2a8869110a2418436c41ef8e921bca04ec2d9058500260f78377013a00240238cfb019e19bc24a802d00220df469183fd0a222ebc23c437d88f620c40238cfb019e19bc24a802d1a52161468e89a70eee1fe423b837d09ca34842ec8d2d0b6630622c2cd290f4a011c67d80cf0cde1254016825d1a2e073c41c82671a2a2ebc0238cfb019e125423b837d09ca1794690447b808e33ec067866f092a00b43be87fd1f9a11e40a981590a22159c69541ef86ee21040f783770b7619bc04e8363092a011c016800f03c21e343c987f9105211dc34c84e31a1a13943678d0722ea34420f7c377005a07bc23ac78d101510ae30b86190c961b82123c5db225107be1bb809d0012011c06780d51a022cc459780d1000e16ec0e5866f092a171c016801506920d1c0f0879310521a6431c8d0d0d9e34443308665221e16bc2e585910b7612543c988290d361a640f786d31a19) (ReplayFast.packedGroup 6 0x31fc6528cd7197e129459741b38ada133c2b1415d8ade15c48d3839682ab023c0d081a9036605545dd8bb1030a102c5e1800b0e3e1cb45dc86eb0d9e145c28a4155836607740e884e902aa102c593871f0e5a15b4375815d0ae615d42898497163115d666584ad15fd15ce28a81010a2f150c4ce45158ada2c1a0aec40b0ada32fc2898b0682ab07740d981d109d2102c593800b0ada145428b85730d9e1b2c65f851302aa15d40ae857e8aeb15b42b88af5083a110c649857515b5057640d87cb0ada0554163810113362d6c0ae8333158e0b7c507822f17d105560aa8101133515d62b683cd16b632dc06089488ae7335c66585130ade15b42828b028a2f15bc2b6851719ae332c24b86948a2f002c39386cf197e12843ed45158a2a1b443678c548a2b335c36a8c5a89d3002c658851509d21b3c65245158e3e1cb437544e999622c9c65084a1001632945938ca109ce13a428a83c7169d14562b68aed15ce150c080899289d315bc2b683cd1916139458e853f1609139e6528573193d108e2b785710ba2173c6039077191510863fb8422883f15bc2b885d10b9e300483b8c7083a307740d981d118ea002c6448c7f0d9e2c94396871f0dd615bc2b68571169200bc1e38717180241dc63883db15c22bb45758421083e15dc2ba85170a2a13a4273901a8e2f31fc1e38c890d9e16cc2e887e28853013482441d18e5a06cc38f86eb03ba002c2b885b5007610a44a787cf0fa23ebc411871703a21b3c3fd85d116b6088c02687e510a230f4060845d196d1f9600585b5073e1f941ef47fb801615bc2b88c0f20ee0f6c3a98ca516b644ec20e8cb707d715c422e41d187d607423a9c56f0ae2303c83b8c928e2f002c38b85d10b9e0de238bc00b19ae0eec01d85b50852253c3e78cb10fa2208c3eb87670e5a1c7c37581d10ea611c42cf871717e62d9c11791c68e2f1ecc0058379193a40440258b6704461c5a3a9ccd70ade15b426b8ccb0d2b144c2828b14885312dc2558cd687d700ec2da856d0b1217442e7837907d612dc26b894f16321f4c2a0869487d700ec3ff84952112253a1bcc56f0ae2306c83b8c9c83a3104c01d85b5068215bc2b683791962335c255894f0f9e3ec42148753069e40343ff8c4d03a21644583857107d6150c08089a28ea715b426b8ccb0a262c62238c56f0ada24a2214c56f0ada163c33684291252332a1bcc03b0b6a15b425b894f0fa620a41bc84d71632150458d4379896e16d42b7856d01ba124c336869883bb06cc005856f0ada32a466e85b303ba1254238837919021d4c661834f201a3114667867107761b3c8454753995206cc0ee847106f21d4a3f2c57108e717bc32d846086f3002c66e85b30e3e1cb45938cc30dd6333c3678379078e2d7a1bcc3790ade15c423984e5192a41dc6098b5f0fc70134111904888e715bc2b68571163a2c4c1f18b0483bb0774238c02f16bd077666e87ff198619bc00585b3195201dc23987a719021294204856f0ada15c457c8afb15e20d8423883eb03ba1f3a3d3c04720f511ce0e58bea86f315bc2b885d10b9e0c966099077192906ce0d984731f4e1f8c3d38379190107767d8834503ba0c921bcc4090076002c2da881f198601dc1a2856f0ada15c43f28af915f62bc445b836108de11c41f587cf03bb1d442c8804b06f207723f2c81f1986126466747a78fc61c9c3f287fb0f4e207c2558cbe8f4f102c3d347fb893e1f6a3f2c40b103e1c9c2b68c7d0a261f6c2a88b088fc7207c6508ca918ea104c24f87a78ada146657d8541160111ce40f808f034206a42b68bbb176206145da851308e6269424b8bb888e72ec45dd881f176a1c9c2a987da8367002c24a81b317762ec423984c9175a16d401d894f0fae1e5c1f88ba088e72eec04781a103520614205856d176a144c5d085b708e62ea40ae899a88e700e412e8519174d0bce2898a5e8367002c24a84d5099a0bcc2398075039e06cc6678cc3195232041a386230b6a00ec20483610f9e1f5c3cf87f9117a260462280d50cee11dc006859109ca012c0eec5cb202232520d9c00b092a135426682f308e601d40e7808f035206cc046871f0e5a1e9c6508ca518ea16d401d841306c21f3c3eb87f90f2e1f942c787fb188219fc8108bdf0de6077416382170fc51fee2668ca1068e329424a80d508ee0034272804b191640441a585a3225d1f963fc879f068e01d40e788bd1302310406a867708ee00342c884e50096172c8088c8a8f4f188c4d08c7d0a2610a43f387e50f4e1fec52f8c3b117a26024d0c623081616d401d83610f9e1f5c7d8879708520fc45f249818cfe255e06d82a6917b0ba481b44738ade15c46108c25185630bc61885b50076144c1dd8b2f0f9e1f447d887f9104610a452f85870b1e3074239867f09ca308c810907717961b245fa8217207d0bce26684d5092a002c45e8bd917d62f945ef85b50076104c4a7851300ee1f3c3eb87f90ee6297c5e7867f01b60a9c1798bd5128f057405048bd8016097424a84d5099a023c0d081a90ada062445e8c7d18ea320462f851302ba260245ec0390b6e22f41af894f0776333a45ec5b716191f8e6038c4f18821dfe1588f948edf16f45c144df8ada15c4801448d8cde22f47e6448ba0c21b6a079c1af03422c9c09440ef891a122c2cb91a0812f132440f4091835e)))) (q (q (ReplayFast.packedGroup 6 0xdda5bfcd911f1e35a2379c71d0e561bca5bdcfb503692de66d680bf1a4907b63d081ec856f0adc10547c983861f225b9c3a71cc92dae0e1850d0f912cbe3cf8838965341bc7fa87cc8f931d1c3e487cc904b20940354b258cae1182590c0e1092520ae38e872b0dd5122e245857e8cbf2054415865e827f04fc0744b1d83a63f2a3f1c0330fc51236254848c8f3719dc3cd4b1ba2b6421258cd03922ad1db605d876c928f01d44a34361807e0d82527c227149d0dde39d8376962b150489c4b1388924472548c4b1152124062ea89008ebf038c3af45f18b7a17c2587c0391f192c3601d8b2e8b1316d42c44b07815a444a582c31721e504f609e90e495cb16f45724b03898a2ffa57fc74d1ff520a608e88288b9f12542e745178066145a57cc2231ff1027608a809c95eb01045bd4af1837a43da426c341109920e60e788388f9b1d1c3e64aed899a45aa450c45911412b96020835c95c316f425c85f08467450411282331a592b1e2248a08952316e41de835e9473147c1fe4a1f81ae041a50cc6c52231283e2ea85d70e6d268e2e18fba867b071c19e43778a160dda4d0c24f0b0926762be87f50849264e0a285349303071482f494f8e561c943459064925324a41dc83ad1e3924a66b983a11ad1240631285bf0b5d22f62ee8398916f01640da4851889611542218942905307dc161481f84624502406c80d018a030c679480d9b0602fc6f147ff90521ffc40f83b310191ffe41487ff1ace0eac6b6482990a2207c414880c90a31ffc6b14829903e0f1478d480d901a3cb240fc3b9077e0e9c7a4480d878a0eb478f47ff8ffe361c1d28d6e8fff0edc1d08d768ff70bc410b821318ad1f964e48509139d1f8e10a914900cd1db65948b7c8ebf06a40d38717a21e0a9a2c5c5050b151ab632785ae8a4f022429383fc8be30104587447b8e9611ea2e7c49d096a12cc644881f18f916360de816082c706f40b1458b8e860392077c56f0ada333c26180ee87cb3ebc2c883e5227516261d2909a8853144c205899a812302442144565a006329223ac505143110a60d781a1216e012c38b85e905e5108e33f86a286f3072c40690131071012e02581dd8ade15c40ee404b80960de41e3875286f3012c01985b71fe210a41bc804b045e16dc001878f1046108c2f844298bd22ad40258753078e0bca211c6cf0ea5107e06d810686c3129c59740038ba2173c02581af034204bc0d781a1216e0d841e385e900050d660be8564809715bc2b88b4d20ee2ce2001c1eb05e626a40aa800b0ada172c2c6858b0b0217442e7835906f210a48c584230006300c5fc9011009608a459c8033235e1e343ca87d504be2fd403c875101aa302c59387ff239a107a001c00b0ade15c483b825f0b9e30fc2b6918b084616242c38c2300f2098463082eb049a000c3cf8474885315bc2b886ac83d70554005856f0ae210a42e885cf0d5a002c21485d10b9e172c0f589a904be09842db872703520c1488d82b118064044025822923562ce2214c00b03d626a4179815508522e743af8c1b042e16dc5b380330fed1d7e2b6918b19621ff46658347001616dc0e581e30562097c1bc8f97186e19b4311859116ce1d841178033238d10a60f582f30e3e1cb421486eb13520ac488d85710ade41dc39381a90eda0c14130815500162cac3af8b808edb15c42b7907702aa002c12f8b810eda1d7e1178033232a2e42214c1eb05e60554005871f0e5a1bac3af84288edb45f45ad44298b6e2dcc5c88b2b042e1b3c214475f801615b48c58229047e15b42b889cb1246274c4e686cf07c63292274c041239107ae4d487fd05e605540058b6f17e62f942d9866f03d50d662b7857109d107ae2b6918b17be1ff45f283470e4e06a4130825f060a2f2c88d81cf0c460aac1588bc70ba2087413387890ebe07aa179c9a902aa002c39381a90ada1f8c3f28be516de462c7d3876d17be2f645f585b5080e127c1ac87cf0ff20bcc5e7898104c244aa3f2c9a900161f947d3876d190201043f18cc30b6e333c24c8c288fcb002c2db89a902aa15b4048861d23161f943fd8c750082127c61447e58ada462c29d800b0b6e1f8c63e87e500820d743eb87970fc6002c28b8b568ff7024428987fb001615bc2b6857107b641dc11f8229141e287c2038c7f0a0a16dc20f8b49180208a4214c03308511fee2b68adb0aaa2bba0edc79703b51fde026914a8fcb330c2038ca08fc713343ff461d8c3a2dfa3edc22900151f462e38fba8f9716dc1148cc48e2f0ebc1d28c7e8d970a94183461f8a7e2c820aac64302a90d862e885cf0ea50746026890082ab05544d483610c3e2d8c01c800b0b6e145424a84d30d96196c11483f10f2a1e3c3ea882303a21c5c20f8c890d9e17b2365cb63007216dc28a86cb0e2e1f5c3cb83f180720fc238bc35f07760742365c0390b6e15c420f8c8918fe08a43678f8d0f1e208c2f8839f0782116c63c436182aa26a41b0803b005e2d8c5a4469588c2327a2bbc0d505390d860aa89a906c215dc2048bde8aef2d8c5ec436182aa26a45b18bd917be055400585770b6601dc1b04577935205540058b630eda32c464480770b6a10241b0c56d0ac6159c24a815306c228e405045758ba2013411181ec8ae715c423045178b6e3fc228ac4c70ffd13a62e885cf03bb2f1c83b8bdc83a3) (q (ReplayFast.packedGroup 6 0xf8483283210d62112408b8a2714ee142c2bf880f0fde1e2c87186ff06de121c53d4a279976334a1bbcbfd050607043958881144e28ec8328377197628ca4cec1c10e8618ec3958a75015626746018976933b1c9431d872b038a0c5c8218143060614ec7ee8c8b13390f860e087430c961c9431d8a7914b629d458985050d5e043c19180ab07c2340c5398813101e0f8c401875d14f613bc0998b0681cb192c44080e51461300e2ac8c0313393b4e3958925121e217c1bb891b197628c631b906481cb0a0c51a8a31144e11240724b1394ea29e42828b129b73248c489891d01ca243a6bcc1a3035602347cf4d0b8e3a433c52547c38382342a09ec741061a04f43e190a49a17026c2ab90b091032204141888c99cf339c6dc80bf1a9531860ea8262984b342c6334b9f9c7e3092567c73b2151294e5cf8acf0506294a4aac955125d2b5676986cf1da92b0e7688c611ec925564aa8285120d29362288449149a0a0c561417195aa3e940e280a50e661cc46bc823f003e044c02b817102513e960858d788e1f20bc3874c17982e15f256acad50c1e18247c0c6250c71122e3a186af0a0a122a670c0e709210dc64918913122a23fc48c891d0e860dc25fec2830596289a56ac66119c12b4648989230596243a564c61b10a224da52cca8106ee29da52ac9250622237a525ca4b11fd29465fe828f050e28aa525c921050a244a523ca5105062b221bcc26706f1290e7d28a4a92bf24ac4af893e92b3290c4ac89089487290c143828315a1290e521828f14a92566498828512b10076282850d0a1624f400e893a92bf0a144814935926a257c56a828314b1257e7c08a46926b257c7c089349f7b34a41d68e669f4b0a3c1438a3c8047005401180a69f33353405f8dba8217003c0854a4b94960a0c55e45778ce215da135c0ad04d53df61d28c969ef7101c2098dde94db15645364c298e661cc406f8c289ec709540464f4f808200f470b461fa2462c2c891861e9e93371477e84091dd53d162ee839c9e3b1ecc57c44838a7214dc241856a9d33013c628c03318a13a4e027804d1d2535ce74c8f1d078a0eac6b94f1d9b220eb47a74e999b063d141d98f629c7f38fc1dd83c71aa938fe77783bd1abd30967888eeb077e356a494c929184a360a71ecd831e520efc7b14e318bba0e5270ecf4d1ee60ecc6c74cc5998a44fa5cdcf531e523d745cd8f609b1340d42ee83da957714342828aba82cb06f40b24ce18b7e3382530c6af14c135e639987250e621c746bc4d3b8e661c94398871d1a75360631683fa9af3090c11f82d91a750dc60e18370958f01f403d81b491e72b1c479844111e10bd607182f50541351e02c83989a87140c5104d3ba0a20832243c48709fd34d6325845c917b141408788bc9a471364270867d0d45345e1df8cf29a173e648524c8b86de13fa45ec54302723f1a414c1c106ed057e2ab815e852b158414a41218e5620a47ef8121117a1ed427f47f58e3a1cac8c744439a6a089c71e437188860dc42bf87f521c50076324864b0e5632ec08b8cc509fa419400e83988f6f1edc11a8c8a9a13074c11d4d07890e1a2a681c1c1089215fa680c2271a6d047616082bf023a082267fc47f09f533f60e981d7057d338e7f48fc899c3175430947d980661f6428b46ad8ca61ab2072c1c30e8e0b2c282857f01ca204a66dc73b0d221b6214ac4811325039641b82950d1a0392669ccc50b5d331e83b83dc823f13ec27b811f073133161a7834b09ed20b609082c51f921ed60eb834f0d1216ba169c2d320aa07c441642958d66043c392872b10061ed414a4c6b9cd20e9c73047b798d6322a14ac4ef0f6e119c14a868a997711fc817481f8b5e11fc7e44233903e08ca658c2d904191e1617281ee8a0f141c3c24cad82024252601c1171805328605c81b4993b045c4c0416382c615e2583c4670a711fce09e87f1160d1e1608787f282c31bec09c87110f0a058264cc691139d29b653690a48fe70dc435987f2991734a41148d90990f08a41088d38990b34ac1148d9498c31b447b1421d843a3182635c2271cf1318673982111d310876114821d1c79317e11a821b044e390238ac73b0d221c5262dc55b18af0d4c20c4c5582420b12563c451158d313e21f83de989b043c27741639ffe058a624c82f0ba51fce3f98424965315641888b289883385c70e83a51c6130fe73082271ad930f661e82350452349261ece73044e361a3e6c747216a1f3261bc8bd0ffd2dfe8198b7e986b0efc1d98e568e2b156c38a4c2981c606d24d3c033134d30967a283a71e511e863d08838983b053c0a38490965f2cbc7c64c1b8066145c1d9804f0fb10b0e09082c296772cec3c64c19808246e2597cb2f0f19305e7d280c6981f0c444214c0b807246fc54fca9f1f19301e01e8f8c98070dbc27e41658ab22bc47ff816497f312f42f84bf7898e460a5fad077200e09ca5f7c399016609ca5d8cbaf00be195c45e4a179762285a5eec05b04152f565e58d51043a34c25e5c23504363a1210cc231043234525dfcbbf17960f0c1da8d1e9797396c1de8d24977f34a473783b91cb92ed60a78306976311045084baf80be08225d4cd15043a34b25d3d00b00e10ade02d82b6973334a410d8e3e970708d43ccc5d10aea1e642f7495192a211044a54b739a4a2dcc72d43778d62) (ReplayFast.packedGroup 6 0x101465c83d308b918ce19287690ed61d443ad8ed700d62eec1cf804713ad05761138325007215bc2b890771826057465486331862284e133858682bb089c0ae8c8106d716f48068a1282bb01dc1a285710ade41dc609834b017e089c19280390396172404b8cc302ba027c3b4876b0f3e1d443ad8ad71dae03540358c3117760554622839f0c5613542ec867f06d50576202815d079a32e2192c56f0ae201340278324a02313948bc500d873e15bc2b883bf074e002c7fa8c94a017089c5af4ed7819e033462287fd198537fe05e8edf1dae12942548ec5214637fa7bcc5c71811161e03a81ed8b0e160c2c081ed0495161e7c685470f1a161c3cf824a967716dc1178f788a8f2cec7c6451b8a8e146a803c19b1ff51a7e34f869d0b5d3ffe19686550e6d3fe6832866a9feb17641ca4149829a05227f8c31922153fbe2d286a89fb3045c8474cdb828a07140c24bdb8b2e2f6a422c845106e336a7ebc67b0cfa264a7e9c14f0e120c0a7e5c2e306750dae2e4836b002a16ba7e3c5c906c93f0667d867d0cf206b427d4fbf808e0db20a4c14900552aae55585ae8667429c1994fa5887602147c2c62907f91c160a790de8e031c0438285ae9eef192c3ce4f598b761284386869a9dff011c1b54ed581120ff2769c5d70d7a16ba60ac0c918292cde0228b369d17189c31485309cff131c8294e7d8d7240ba5b8c04316e139061758267207938c624f85f0976716f45d94ad780ea302c133858304951f360e187cc959317145ed90208c372b2430d844915ad38ae19586bb0e6d376631a90dc9b73193407b4d8d81164702635c05f1b1930d630185f70b5d10a67c2820c82b3056421443a5874a30d46354dad8abe06e45674d8d8bca0e621d2cd2d1a3e0e946904d898d8213f26a3d10f0545319e10582b90e6d1efe09b8c670f7e45626a1ca8d1a662a1a5bdcb7b1f6d34e6059820a9a671a4449146818d0a1a0439b4d2f8d7a1cdc34284fe9a33171c1b44d15a376036405782769a17130c8624d03855217646a3805f1f6d33fe2ed820a99f719ec33c873699c7097413a4ce18472419a082c0fd020a41d2669c5bf0c25294e35b86b50b5d294676b8edf094a3b12525c60b03dd27de1f9843c89eb023c0c1407189ea01741cd406f8d7213f2000c071000201ba4dec5c306d50a1614289bd11f20a0c4fb495594a62552521c5e10e6d26d6815818492bf290c4af48e594a2292a142c9b5051e0a1447249b5936a0a1c4764cc786fa09e432b8e30997703fc07c832d20ea06d40a090ec81db00f47c68fbf01d9322e2cf8d46990f0e6c02c879c9763011c1b34baf99c63f7a575c7190e461baa573c11505891d8e048800a81ef1834078c7490cd5019e05f876300cd001607b800501e12b8e2df859d0c4e1b8430a475983960854026875903b12b2e2e38638955f259c4fd830f13c52ab635e8cfe952300d454842958e020a52555c6bd19750b0e36282c2912717945d743838b7e0e0a215c5710855079e44981e693bf0ddc6c4499d95c62b9c2808aea8593277c164899d15950b2616482cf155d26761668aaa8e8b1d1455682cd059e2aa22efc5df1761243e487899c955b2ab41648abe8bab19842ea4c5f9e6e37b42048f58980b093c0a84ae78a162b8e573850515c5300e501844f13f92ff6429906d096612647164bcb880e376250bcdad080236aa10bcf771cfa085c74e4a09942e113c50449dd8bbe081a3a2c9ed140a0b2c4ee465f8e8a197c2be4a13881230624efca1313de0b2c4ef4a09888e282232cc5dd085a196241dc83b1a552ea603c91a4893b12742578f70974f12d4256849b1c5520ee6978d1f19ca33ec41d8d18913f317c6438ba88ec71d8c0ec476f8ede16f4020889e962721046c64b078b7239fa572c76f21ce2b9252ccb0714b234b468a82211a35296652c822d042634e252cca591aa12c1e5e58237043e08ac7204afb8bbe082252cc2171a61293610b9104946700d480c469b8cde1a6a518ca311abe347410b8d32946328c472a82231c7528c610a822f1d1517562ea8a018b7e185a3f1c04d0fc5267650285051401243e2868d429103281428589fe8fdf1fbc6af8d55076e35623f7c7ef078a0efc77347ef9dde0ee478347c1907a00d45d346898d12338237fc075180918ee2a18afa890f38ac2528e18890716f460c43e187c210342018ee487c33bfc2008eec86ef0d2c1a483da86e30d2c1a483d68643093c0a18317060908f657887c118cd05c6896856681cb052424140ad94e20a0c516401d890e198400e82d90485007600e848702e2248c38e90cf0cc202b45fe8a81058e08f431b864b149a192c38e90cf07c20c8408b899c815b18dc31281c10c921c74867872b015a0f8452d8a591116289a056c71d219e0a0c43f837701c90276240856a803b121c31b86630cc2192c32486250e56007405682d9013a43543da8fc9198d04863d383de815b1c748678ad11246121c31b864b10ba244c48c885f122e070c22090651da636e200ec4870c6e192c32486250e3a433c31d8923003a02b416c812106e102b649184870e3a433c568864b1592192c38e90cf0c76217448980ad03863b4a283c5c50845121e38e90cf14a2342a056c919121e23fc48e8915015a141a190c7430382192c32486470e3a433c31d872b1102299452d8a751456))) (q (q (ReplayFast.packedGroup 6 0x207c70184b11c25207e25984b51de11fc619680af011206d23e2c50b0a0228823cdcec309363b2a3b9ce1b095a38623b4ca4712951d763ae827f04fa24ba3aeca410512241a072c0e50acd188603b809e863b169418e458f86960e2c40f4131826218842c7475b86960e2c555470d851209f4482462184fe09f4499458f92160a24522451f9d02099c74f411b86960e2c08d84fb091216ba28dce490d9e392a00ec64d003913a647682cb11d1131638d872b0cd50fd61fa879c86bb16f4274424b807601d404f87690ee61e7c3eb824b0b060d72222c64b1e89109635c84fa88430b3452d43ef822a2f721b0c6c518a90d063838306863b094c7d442ad809a0ab2177c75b20ed0bb616c8c58855b087c036429b8c5e14941fe4291884e31aa134c60314a509262cf85970c25079e105904500ae09da0f0c6cf1675076e5c5842706d2003c008919d0731073616f914e82b7192c1c9843a81431d2c7e540558b2a3fba028c22f183500de5f3803718c60bc41308211171e00e4028804d16b1014e0c38c11030500de0508053176e0c2401b80bb0652067c0d3832702b6304402a415b80a62edc1848329033e069c1938ccd030e056c4ba40a180a62edc66a8be7007a16ec0508cc90f2a1df401b80bb06520c9c55281cd0e1a33342618cbd1f9a0c441878a64839b459461682f1065a2da2050c053176e0c24194819f034e0c9c02ad17f171d014e5f3803701763e9c01b80bb19aa014c65e84cb00aa33343868aa10a9e2a5a02ac03716c602ea029ccd5065600dc05d82f1065a014c5b18ccc80a716ec3868f5914c628ec41981e503b50146178825d142630b201bc03700a209845c74051806e09746168be7008216f40f087950ee201446668413178a054c5eb405197ce00dc12e8c2d0b7a01040f087910f5a1e543ea87710f1a3ec43cf807503ce2fac621834105e207345c38bb7019a1d4402a805300a232440508623161a1024813883917520d841f791bf06ba2f141778269088a10943f8851a81432e1c5db80cd04ba30b403a830905e20c7465186291f8a196c108826705220a4c125829b049206fc0618621055a0bb43ae8cb508421f142138843153100de0f38be717d6310c02085bd06520cb46318ae1128e07843ca87710faa131461691b50c56096c651801100e600845868409092a00dc0508bb702a6041a262c1e10f1a1ebc3cf807505d609343cd90270b1e32f4651829d0cfa131428f80c909212b865f38beb1886318c0f385c5008216f45c7916904be30b4175879b197a19f426686a8928f33345f381e7008216f439481a7082607847188ae10f2a32f45db877115da251c29b91b71859079e0f38cd48be316fc333863883cf2f9c5f58c4305e20ca4196916903ce2e3c12f8c2d04c22f3463141e786520c9c0f384b7199a17c48b88c628be3079c2528cbd01ba12545f58c4300820ca4196880b0f1a1e543cf87710be230b48da862b04b6328c00880730812041c0a980a08be3390417841e797d6310c02085bd181a318c40585f10f1a10242098ca3199a46dc61682eb03ce1e6c2638cbc981b0ca419385f1082645c46664beb981a32f48cb8cd506520cac88d8841176d2f5e194832706352eee3b18cfa972b15bc88a4b7d838e3fc251cc4e1147213725b6c44f16292026178821b166514762be88090a3922f63a188bc96bf1d3419d47c388a21f0a5a3c5930b3e1aa2588ca8f1a662a5a583cb0720fa39aa583c405081e3962580c5ff0c0e16ba3b6c76d16d92bce39184fe95af16f42db8ec8954f16d458346158b7e18e42ce85950c29166e2d1859b0c29275e2d4859b0c711f6e2d385990c711d7e2ce85950c251d6e7e48f9a852f1aec1604037806e055c05040bb81761d6c12f8b7d17ae00e41788211168e013403341e98ba217ba05dcbd70ebe0ca419680bb183e46d4315825f18e6096c5be834500ee2df401c802105e208443ed8c39052e076414d878d000e1ecc0f447db86520cac150429796fa0ca41968a2905e200e414b8759168d02ee1848329065a0914131808f017630e41758a288ebf0bc462e825d183e1d6c5a3804d043609845be8c9b0b0e2f5a3adc2f104ce307a1b5c11506561cdc16282fd0ebd0c963a682ae82bb265c2ac8b00812f2fac192800b0b6e1f6c0ae839f0eb6025c32e8cb8812f025c2b9415d82ba0dac3e88c808c6715bc2b883cf1fe90c961b58c8102ba428465c809709be32a40d781a10fa22a941e78c95199e107419284e52352330a192c56f0ae22bcc2278b10812f05741b58c810ade0c942dd85b719ba002c3e88667012e0f3c3078b5f1972330c6678c95044e031427288f6864b196c0ae836b1902402c319875b0016428465c8b5f00660c947c687950eca0314035475b800617bc41387970a2e2d7a319c15d06d632041cf87d086d705742de8b5f201a1d6c4eb863306d6199c65c49d78eb6196c5af900d0b7a002c3ed80030ed746b428b475b82ba15c43ad836b08c232e23adcb5f201a16f4319c22718310dae2b685710802400c654415d96be05743218ca886872a9c41e415d82ba33742dd8b95044e01dc1a283250072072c7c6836b0f1a1e5464087510eca3b5c5dd81550b8602fc035839f1fc105765ca8039039615c411380bf02ba32541a18c1b001617043218ca900ee0dac6408633013e) (ReplayFast.packedGroup 6 0x19a467d44758a1611d22c5c6b70bcd129e836885317fa129a2bdc9290b1615ec1da83a31add166600b87030e0e30d22c6c58d07620f0c7a3458d9b0a0ea46ba458b8af6358c1d48d668af70ec41e183bd1e35150e258849b1e65125e25684ab092e3cd227fc64b01e113661878a80850b06f42ab84510136305a011c02318c104c60988284888315ac29943e395420c444bf43778b7e18e21b8d0d3034a213a1a7c749231d0d3639f857a869713bc0c790928693211438a41819e7a374c2058f2682c7447c823906e82c31cac27f413388820f8a014c39f08c90096163858a802f005c1b8401f8e1e204200bcbe3112e007c2d5859906920d3c2808505002e233435184d6802f00a443480170cbe228a00bc8970a06007c1a4834f0266060426b84d90d1a03ac0b088b30266007c1a783490302135c34684d901d605842a181390b1a1e044088029004a005c1a5834d11b2182c1ea8867087e116405388c302c6231a1a6d01710cd05862a181bd0e7e05820c0c133037a225c28185011162224444488cb16da22e2099c18102661d1c39d4181912e140400f8349069e135c44a4133803e16ac2cc8349069e1aa426c889902661564451413381d61a341a6834f222214c409986f70b1a1e0c4248711114500a60c088970a0200a428188b111121f6a0c0c029114e212c014c01f06920d3c42f401f97c6007c44b8503111d007e014889d17c6225c282801f03022fac23d85a710b106065f1885b112d00a60148025002e029c3cd818102fa05b40bb910b06ee223242dc50510c90dde4c0837722d204b40d781ab0c1e2dec42d479b97c6225c1a4834b110e212a33bc79b0962126476c429d8cee0a72430c1c520ae060a425c5010a0a233231fc3bd1aad169e145888c827b0b94096402990ee140c44785990b4e18e41a4834b07b621dc28285010c7e14ec30586670cca2334014886512a62314425809b10da158408081c5067a236c46a8ae1111a04f4455484b86960d3c6f084e51ba9197e18483111095007e1478287003e223423d8884888f06f4223463f90ee141428188c1115e0ddc3058611117e21ec1468860888f111c31f865e9153102478048a79192142c46848a59e1a126477848918a02233a444c3490696221e30583da91071c142b3487797c6225a3f3c50512451e8e0d48736853b0354175829d0f46409a18fc14305fd0b46191831f05a10fb600687e707d921be0e5803900ee43f2431c5bd1331217e08084d890970284446473d96b229ba39dc47b1119168662f85a11e46102c6e745878072161a1b8c34906961cec4948b7f0cce0d2c1a4873b12520dc4232473b86e2223a2d0c4070826376a19dc74b06750dc62d0820f06e2007c839865797320844680437186e20d2c1a483db0b42195c333828b10c5195e2d0834b06920f6c1b88289051a09fc00f8667110516861a5834907b621dc30787da894f38cc2538f6e87c714fc3f9413782fe1372014c34b069a2f5a00fc88d07c6217c00f8029026e21a444e85a1051a21da2d0c85f113a071c29d91431146248c358873d0cae224431f900f1112458c4079016862b0c545e2413796fa21a2014c0291119043e15c820a805316ac014900f021d007e44683e310be195c00f80ab1121007e807885f0a76007c2d58029021f0a9c44381c905aa045450982c0803f403c00f85a1069a0d3c155810f026604e409b88a90a721c6439290cf2106082c671410fa01e043c23d88891146212c491873b10dd043e19181b90f0e0424087889706960d3c27c43e390be22341f18b7d0fb50f8e4468025002e029c1f1486b861e24ca1f1cc0f10d61f6c80788a506120f8c43448a58e9a1934807832d0b56007c2d385a122162d7c0cc819d034244447db870b18cd0f8e0dc865708a20f8c45688a7162a058c454813322210f8e32b83e3118e11f637e8a6287c704dc0b1c09b03720d241a5834d069e155c3e18ddd1bd637446eb81630e861cfc1f184e50932236c46b88d3119e1ae423e486b8cae22d443588c3201e229437e830f0892298a607d0e10fb52bc686b8af0981b37d405f8d9697d718441bb486f861e429232bc65706960d3405b843c90b721bc144827d10b521be42c828310dd2f9e7b68f37094a3dd25f1c34b069e1f725ebc64b08692f3605b8f82978b3e1c84342d785ae0cea5dbc2d70d760b040cd833e971f0b748594b8b9f3643aa093c117024d2da60e2913296b30c444ba4a6f94de25d2594c1c90e9a0b547fd4881910214342848a1c961b261c560823d156105c60b8856a947f17144a3492d884e46ea386c70d147e09fc4964aed8d0212424dbc9ed050626da4dcc9b911e12b8618b908c9557280c14389b69533052c7b14a7f9e523d9425e8e24934b14fc2ab854f134929f6868856694c715640de90c8948f104c2048ca68f8f1564607831118921f1a212c34b0716312c21249ef8c4a189c39b49b993de0a0c4dc4a4596522372520cac7194128864e388e7050626c2416c59317c51b161c586c51059210e5108a7d10862482510ca2112260a344e34a2185160a3c4734a138e363fea4a3d0390b5e18ac13b49338e7e1564612492f88720bba483d0eb1b02241a485c595239d039e0738fc8920f036413a43f581620fd2482c319208123a6228892090870a244ea412b838a32ec095481f94fe)) (q (ReplayFast.packedGroup 6 0x91e1dd82f283bb134c09440d3877a0d72068c03b06bd01b611c824680d32cd454887d3100a1f5c3b387cf0ff23ebc1de8035094a01b4591866f009607741fb804f0a1e11dc1bf80690d9a034406980ab08920704811857c82ab012c04b856d13520554269835916dd073e0259189012d01b60f1804d039e01b222dc04b153a025a1fbcbe509ca07721f2c3e516b60eb465b43e587620ea45a943438ade15c47fa42f398fe0f1c5a4424d81820d0a0e7c1cf166a084459c41cf8436089c5e341a98cde19c45f287fd179d061e1148223166900f601e8a4c8097061c025853b034206a42b6835b224a073a0c3c187039e14ec0d4912683d725342a08948839f012c2b685190aa214f45844187809615b41ad40f381e6154c31d40f3933614f44cb404b8ae203cc321818705e6061c0258643039e0f4c27341cf830e012c32180f30ae2116c4d1824d193d061e07985710806102c203818708b6073a0c3c407080603cc2b883e500960f4c2018cb70c66323c201840b171214ec0d081a90ada09842898cb3164e061c89b404b8c8603cc2b881eb0806101c02583e588c231e2025c64303d6102c201800b01e60f9402585731712002c5a9825f184e099c3d0857487cb0dbc2e380f30ae226a47f0846107b907ae079857103d60bce63a840d0d2907ae079857103d6116c64f87d1049b10445c241eb83d603cc5a78c9f001615bc2b883dd06de41dc0258223047e28220f5c57301e707ac398871f0cd607ac07985710ada16a41fb865b08ba2d3c1cf800b046a000c2b8856d07ee2f7c2db876a83d703cc2b8856d0b520fdc0f5824d18ea10343338c9e849b15bc5a789a32142183c3058c9f194a03145ef82270cbd07ae5c286670822327a0e7c1cf18f103ce07984070816100c2b881cf03c3117463c41cf8ae21f4422e8b8881e7101c205865b119a199c0e7800b01e60784114823516690786005839f0e621cb40f0804b03c6179c1e6825f16922f6461085b704ce1e620f0c59f0016000c1a287350e621c9c38f872d06de179c45888c90bde20843cf81e1166a2d9c0e5825f167a188c03c8591049a19c417489a912ae2d020f0c00b000623242f788270f2e20847d7800b03c2145c5f441e1801640444d48471199607845f240f38016000c1cf87350e621c9c38f872d0c3a2cac1e682351722179c5c088b1173a16cc2f788211f5e40440798b8c839f2334333800b000621741cf840b0b52196c0e7861d0b8e0f342d78b2b170219b411a8b6f068a072c2db85ef07ca20820e7c8cd0cce002c42e8407039e012c0f1839f0b5206bc0d0889f03d642dc17941eb8016000c1cf865b035e068446485ef104e1e5c094812f01d607ac4678b490a2e2f62467c7270e5a171c445868b0b5d232e64983cd18fd073e466866710ba16a41b783db0b8e16bc12f866d06de002c001834501e6232c46881cf0c46144c5f488cf16b52346001834511962d5c5f281cf0c46233e2db91450a2d2336203840b08061cc40d7871f034231e45c4866b154a18cc6478cb70252132c2898cb28b5316742d285a91109144e2b7856d0a25232e2b7856d185e308c61585138a2613942aa8b1e919316cc2db8bf2918f19bc3388c7d0ffa30ea462c6b70d6a22123fdc637112217ec44242218ff60882359c6b31899230e2aa87cc91830c9c3a68680917f224c50c489b816202d4432488b89961e9a42ec88b057e09fc42e488b90e60afc42e8283050e226c870888a9173071485f810120ad22de4258128916b2a242808a869167017445b48b183c641442ed8762915f0ae436348ad816a00aa2cdc5610b3522ae449843918d5209611485b70066013c062882519a1229e31485c70bb20f3c1b4800f00220e6c1fe88950e023f447bc46a78b82133433e86e70d4d1e2e06784788c8b3a5c69b83b91d2109ae322826a8dc71bec2a0878b101e0d322fac4c7209d17ce2ed81d30b821b8c36e8cfb0c6216ba000c65d018a00043b388270bbb17d42c085f2825717745214017802e04aa451c017128d227600b8a3e9133005c88b4269802e09a218ec0170639225e00b8b008d3f005c34f4701802e1c0244ac0171da5052600b81489123005c7fc4105802e0412447c0172095223600b8a529113005c65d4887802e30d2442c0171bb121fe00b898290fb005c6bc46ad802e1ab243dc017129d21de00b890090db005c58d4869802e2c62433c01721d9219600b912e90bf005c81c485b802e42e242ac01710a9216600b906490af005c7d44853802e2c720c6c0170319214600b8fa09097005c7cf4845802e3e8a015c017005516be00b85ae90131a14290849284430bc45f6822117a11e8e392866a8eb3069c3d141638e82058a39ec1bd0eb1150e2568542865f0cbc39e47db85e22eea3ecc56f1f811e6e0208bb28c37214430d42d78e960b5a3c2cc7b1011056e05a815a8c9f16f455343f58c9e0fd20edc3cd03b51e0e00b8265057e41d23acc73f14d91bfe01c86fe8e8f08bc3ec449d896a127239dc60d0f091c567ce8bf48e2300cc3ac402380460afc141885c8047008c445470f828a158485f459b828a07148924023839a1c3c01181d30142166c44f470f80460afc42b828710f9008e3a6833d00450afe43f81d303aa40244eb42bd857e0af438d90068cbf23ec28288f68b5702043aa45a78cc6) (ReplayFast.packedGroup 6 0xafc1968749111a06ba460c343041522f625c84869177121c25e905c916b189c459c7030b5d0a165ca86c10b5d06460c88284864729dc55088c3151d02ae52d8a75124625dc53c8a7b064602ac45e48b187b60f7c22c9076914f06ac0ce812e911f1c0468348899b761b3c6de4853897a12ec79b44af896612d42578f3e90671b0c35f85ae90534004414465584ca0afc32a86510d3e20aa317c62f035d20a62288950904f1b7c37281ae901718ac2d74805835e0c1c1ad86c68ffb237c53189248fe30e1423040b9810602e2368c7f10da23c643698f108da31b4436a8f1287571ff46af83ab1ab11ff63fe8ef9075a3c1a3fec7fd07570eac1e28d568ffb0ecc77947f79bde345c6e747f19d7e3af43678eb88faf1c64181410f8bc6043a3e7c1e305e20d6c15d85130b5d1dae75a8eb7080e3aea1f0c3e10ed63b9a3e2c9f90a0a27ca0bbc17702da06823d2cfe50ac51e8600380f48f333e742304797838a3eaa3b7c3df18d51dae1f0876a8bbb440c2ee476b9e0a101c77d4767887a11823b1c0c519d11d4e1588c588e6f3e9c1ef47358e921bcc3354731868608320f7c1ef0de21714446472d911e0682393c0db00551c7e2e484c923011c5e4258fea8e23052429a46e1811a00aa36ec7010a611b3618d8bfa8d2b09fc1448a2a8d031ca429b45838d2a160c3404695818600e454f86208d03030c03b8c830c4300e4310403d807a248a03cc69f00f119c623d81308c87240c495827d11dd18ee1ad82a48a5b14b43ac429d807a3d747588eab1e060a747a946338e0214da311c3290b3206ba01ec50d0079051e0a58147005518766ad83a71de904662df8c0881d304640744605939e20a44e145f3865604540d0425984b2052c878405b80b6015c0d0424d806a103c12645ef86f6059c0d045cf89a6460a243c4870b9e38b425b8e148b9f127c2508e1a890f121c71a45a99126316416d8fde8b4f021c0d04573899a2ffa2b8c9c312460b2c4e34003800623022b7c003116515b600185f28257000c09545658006229a2a0c0030b4d14f60018d468a33000c3f8451580062902289c00313dd143e0018aec89cf000c5b440178006005a26fc0031ffd0dae001836a88e7000c697447180061c5a22dc003111110a60018ac687ef000c34043eb800633ea1f2c00308510e0e0018ae286ff000c715437b8006287a1b7c003141d0d7e001838286b7000c8874359800644ca070c00301c10d1e0018a948687000c82842478006214a0f0c0030dc1077600186dc839f000c7e841cb80063f9a0dac0031f6506ce0018fac81af000c06b41af80061cda0d0c003036905563e28a1c81df09f413f8930812f35fc6b2841319dd02460018681164101e644686ee80d344dc1ad404b86221f3201ec5051511002e2818b16800700f40aa8003001631fc65b806916b62fa403c8b910096190c652404b8182024402580970ae206cc4a18cd7083a16ec0e8875280f30554001800b18fe32dc5ad8be90096025c26f8aa518222cb40778ca509a2335c65f8bb90cde033c2dd83450066072c03c40918066072c0258097165a06cc0778cd7197e16ec1a3866f01222e4426f8aa5194a13445dc80cf00f3097c617862300f2202c3c687110b221d441bd8752812315b42b884050c823292005ccb700d22d6c5f483510b7a0f5c1b78753042a074424180c101222e42001c15500d22d6c5f485710342000c005866708c1000e2de8571000608bc28b878f104611ca0d0c57118fe232c1e9800b08c208bc28b85b70cb6061e3c78823192d05561f585710c3632da048c56d0ae210042b2406996b615bc2b8839f00d21e940054069873e0d0c1f583e5192500f645d8069039e06845b3803d073e061c7e38b48807b06845b38155166a1b24373800b0ec602440019105007a01045988247169106860d781a102521a340e7804b012e14545ab866f093607741238b49030e0782123c04b16c6025a0f0cb35169201041ac41dd8096025c28a8b57093607820e7c1af1302116a0c3c3510746091a048c00b030e1d8a034c8bb06be0774048806902ab012c04b81af0342248c094850b03c2134c2688bf30ede3222034c8bb03ba02440258097035e068449186cf001604a48c488bb06be077404889230d9e002c34681cf0ade06bc0d0812900d216ec179837f02aa089c4e8437f841e08e41ae8c0082ab22ec0ee80910fcd01a602580970a2a03ac0aa806917b107862b781a98a0a2a6a0aac04b012e2f9428a8ba081231b241af80910dce18140aa80330352073c0f085bb06fe231c34c88330f2e089c7c641e186fe32220e7c04b012e173c0e78c891786126428a8cca839f173c02580970962126c5d6851518f906a60d781a10252012c851809682ab0d7c025809717e606a455a8ba10a2a2f9424d8a33039e2f62048c6c906be06bc38f81a10e5a002c37580030122061c0f090b702a90786019910483bb0d7c0258097035e1c7c0d0872d08e22a1c0f083f703ba1baa238c56f092a22d20f0c35f03c202fc48a41e18ae211c430d857109ce268c0f044e787d62e22238c8bb06be0fdc37386c9006a11c45f981a9203111c61af837e87ef15bc3f38a8886ff089c1ae435f8ae20e7c1e383b10786002c1a1845d191d0d665a4901916cd091e1cf824700160d0c5a683bd18e10bce01982150fed))))) (q (q (q (ReplayFast.packedGroup 6 0x2852243c8bb090e12ec45e46bb8d761baa59cc7c9138d2cce59989c485f32fec17c8262966b2a34533823d12f125b618c818a8a5b08a41ae40e18a5a0382071c0e301be25b4151462d8c5a0ff24eac993063518be4ea8e6e8c5b18b43174b3393b21cf44b14af79b9a102c790494b9e5e120c73a4449a002252c2248af691f3114422788f8966316dc8de48c79e5a231c7ab4b2d80aa3f1251bd15304c527562418f2885030a044d8c9d511ce0a1c4d84281850209fc1468a368503248414088fe96570cac35d851288af2a4c22b891691331b9444c4473a17611ca593cde31ea6102c7b04b218aae265258fcb2106ed233e19588ce920f241c58f48c78812379a29bc1490a6e02344634b23971624e242cc8591b6a102474a49f184a627c2590c59d0b2a185a2a9c5530aa2265258fcd8d1fa646d224fc49f1edd288e131862b06ed27a679b8ae51ced25ae4b58a230e7a27a2249c49309ad298e356843a9423284422b88f0947b44c443649f183fe16ba4ddc8930bca1c52187c97b14d22a5c18788a2937308a488249b581de28d22f3c2b106b6179a451c97b14c62a5a44ec89d1146397c2058da89147101c2048dae913b36ac72c84131cd9226636f85130d3d1b0e35f86c31109060e0cd81828b0710142c141978066065a311c7490c4509361dc824c800308d4000486990ba228a429c85d1139116e0e2845a80cf089c0334403887e100a25ac4b510a5191e3248646904b0f144124857a2b6226218ec59506391efe2af87be884b217443443ed90ba215a12cc0af04b10d0e0f18342868b0d141f6406f884a01ba437c34510dd019e01980668f8f06f43e346c58d8a28623dfc30f0f7d253e0e289b4870718941c148599d1e3a342028db288033b1476784011da1179e31b885d110a21642f3470d8e1a26e247acfdf03fe1ed23b9c4ab11e912be4a784af0ee5253e79b8f3b0976385a47ac4b1129d1d763ae89f111ea0a0c4dd46438c8609fc1448a3c96330cbc58c4b1d959a15644c44851858233f44284b1b8046219c5514b19a2c22b0258bc5390a6e130c2b54b09882210346e04b079c9e08a4783490188063d546f284091e55100e2018900917b128c45e8f349603352c1138e4493e71d240eb866113e52bfe33086650bb60472576ce4506ba3b022fac5390bea18ca51fc539098618ca4d1c9a30485286e1fb84fa942b038c0d049e7947e1f344f6413393ce286c50a813313752b8e03487cc94cb25a4503831113d91b2e010814b0d9527ae31a81ee93b7045c818872f08e50b2e4f189db059627aa3a0c2e10635025e205809686671d04199497d8e021a2a294c5290acd136626c8a6486470c8c1f1c3e314ed09ae4b8826b12f92a7e54f8d5c958f0fdc36e4a7d9ee639dc7a680511b1d148e2918a7d09c1046e043825a804f009c08d48bba0ba22ec835848682bb44d40ae4509864e0b9a005c5090a1a002a404c80909c12ad64bc8a7106222a32557c32f155d2a9e2b5852109b92a7e78a8e5316763bda070c0e10a1d05760ae899f8aa2154c4cf4a9d844e39ea4c5c5550aae262a521c73f003e15f2480ca431e4a2402142c285035d1cf6187873c953730a41504a959512346c10d8e38952319344ee4a898422089c1128d3094f7363c1138e7686f33a8c77d8e891c9e3c241bc8e0894f30bdc23848db828a236a53acd4d044e391a537c5f310660daa167c2cf1245236e0d387590286236a536cd5f075e355a10fc2f1168a08545e9421385e229b410f8213166529b61788b43042a2f4252dce4704523b72529c1e3040e0d0e1788342917f04ac23a4361917e0d82526c3dd00ba04a2521cf2b1e4a3742520c069146528fe503855912d11a060d386809467394c6ae822f1e291db63b69168942f2c1c50b8da8945710046ef4a258ab2263a201c411080610346e5452389c213740b785230acd269608b85c71fc204a2079c9a501e51a861f586a0939b272c4e289cd136204cc4e9447388e636242d74a1f8d82179a09bc567026e158a50bcb07142d2876446862292db0ca40d0496592da2594165896680bb017408b839c81af035c07084dc87ff02240a483fe87530ea47328e6f07623492509ca1307720f0c7534a139a7a0ed46a0495392a61ee21d4cfbd07860ea469043a187420ea41da8e56823b0cac2d7883306b60472507c019040915c61b08c6b143108de73c82371a5110862b88923059e10824f0c9e113f60b2c512480990121372504c5d70d8d27ce1ad888693df047c0d5879c9353072457f499b90664352302c60513b126660d58fb504f1265e0d590aa930702bc42d497f9fc204b24bbc4f3035d027604e856692a73f7447b4951916a0c1a351c5c107d61a8a4a7c4af1c69251e2ed83e492870fac1fb84dc92671cac38e86ee8e0f1c0c383889681cf039c7ef48b38bb236220e5c329035e072c45949318e5e06b427e49298e060c1a1d0ce5d0742399a481c88d0dd524062008ddc91ef1c245da48db8a261c2a1a7c88d069d1aa62e285410d511fd61f590208c8f191c34f87f491b3425436348d787ee41323d1c7190f4523565d7907688eb15bc1cd415588ea0552469c05b04090b1639182f7058923461a183e4919f20cc0d748c1865a09d413b80571181233602b820a919702cc432812891933e6c1ed48c781ca00aa15fc64d04ca) (q (ReplayFast.packedGroup 6 0x395471d8e4d1a3a2be45d580d0967b2bd42ad8b3c94632b942bd4975912608144ee8057087913660af8ab514610cbe19784d912e9163e7cd858f20ed2ece0248adc975b22b421e46e1871203ec080886502061b840a68566971721940a681b2915b02c445646598a2619640d745299302159c2948aa7024a06825c4c05708752d5e1ae8f2885970b2c24f4b3d9f1a0d743c68eef1d0e3c746aa4b099b4e0d746e047c795721f1c5744add90fa04a255bcab715ba0a3c49b4ae795ce0b9a44ec35d1139287e1c88a1e95fb02ec01b83bd07762d82454c8a91b912b962df896c87830f0c1da83c11ad92b5e7888e511ab62cec77a417582ea05ac0d04aab955623ba4bbce7f0a4225dc2a1476b8ed634b2562c0bb06ba2f4a532ca1706ba2cf24f5c4b118d91b861c4842f084e1b824f0cf27080a374a2a3c5d10a8d26b629381a08abb16844f044ad895a27aa17ed11b1f2e1a1c86640df83420bf406f455b8c9e16ec2db8f408a8b057424f42cb85962c242098ee68a870fdc827449f9466394c1ae8eec88af115c2a144978ab615742a289ac88af125c24f84b708ad127e24b849f1e7512b653284ab095a3bc2532cf13096e3baa52cce7d1f920b9a4fac11709f626de38d89b68d13078c7cd82f109fa1c6c23943018b0a1a24180454397ce150c79f84991ee127ae7878f1709623bb24cfc54f133d0c0618082ff0d0a30724f3cf3d1be610247ad49e195fa2b141478944936f1c8c395828492cb41e410248e99f2e0a9408881288017002c4ce40d18c9e03421c1c38306ed2386391872b0e5e0a12444c6291da9038e07182a488af1284798444f88ae113c474476b95ca35b238bc1011fd51bbe08a80168d87219c7f5416f82de15aa2ebc5930b3a167c4ab899a89d31c5c430407f89d201fc42e89ea89d301fc3a4885d0bee198431a888504d213a4377451b86a61c32274d16d07d50cc6380853880ff01fc4d485d7048204b407c80ff14b22dbc51042cb9b82370c2068dc68593070447041b992ce026c476407f8bae09044d481b9084201fc2eb89b6837321743618fb880ff01fc4d485d7048221740dc407f8596198c33482c90bae09044d4807f22da229c7db8bad0fea22241988f9914890cc65c5851b0d9e2b5c5278d5285970b242eb8241135201fc2628fb905960f7c3a242cb8482339c1ef88ee8593175c12089a910ba2f540dcc6350c6e2e64210415f94ca279a09cc45511e101fe2eb8a5900fe023c42e89a9048218d431b876b173227844b2812d059203ac2d5855f09d206e439f84512152057c0b282cb02720cc44fa476b84be402413085d7048226a452c807f0cb61c345ab812d0b561dac55790bd00d12d5e7708ec71a9e0efc5c449f5a17a27d203fc5d7025a09044d48a5904c21d5403f856b0ace134c2c28aaf0da2248a1a3cba51b35095e1a3825716ad2eb611888fa9743042c8ba45d78cce175a5cec56f0342020c0154763a20e030c3b145d79352086411d85d708422e7467388e68baf21747dc86bf0bae22125cec23b043226a412f900914412e664198fb8972b115452a4717814a028c38b45a78106169a5abc34716ad2e4606d84708fef1fdc5c88cf7077633aa5c8c3bd078e374a5c6cff50736006405a8f850f39296e05f8d6a949324dc55b828314910d3635b8a5a803f1cfc00f834c8c630bec31846238e9221743118470971735447248b8b1b7a02fc56b8c50920f237447e873d11d5022e045890697132e2474182671d4129164768a4511f9295652a8912971735440268e84810b02140d048b5871622d414249c18e7a27025c4cec71dc2353c74185b517052e160d280609703042c10449b7936e3f8c76e4a518f9a23b24dbc9b71d920f1c6a449b787760ef46a844298852029a321c643136d19de33b8a50943722cc2d78895143527e63268a3c937f3c4c77584a51e15095e12b85ae936f26dc477461d8c3a3baa118c9f9050626fa112c225046234925bdc8f70acd2dbe326885688ff11fc26e42cf859e27225b6cc871fe92da6491850b03512d9e76284831c8d2d7e2e38fe0952b3e9c096415180360542501c8ef13da0a3c5014a89808e21f2318c6310e1528364ef8a0c8123024426b4a11878e358a506c12b07b5282e08b8a191b12082a280ca0d0a02282a47cc8f914210f461e8876689d313a447d47e78fce274223ac5d908e9139669084e51a4d0b3e1678a7094eb33fc10c41a98352248a4eaca7513aa08c453a4219952a2a2410c4b5b93fa2d6622888ee969f20cc0e54a5b8d720e6a11bce3d046e36441db8d68846f0f141dc8f3881830304477422d94b608dc1168b4e96af43fc2d741e78bb6079a095c1af02561b1a0a8c01902a2016a5a9c8bd07b922264448dbe969f08ac6c84b4d82d2016a5a4c5c9099e0d9257bcfc91f3613dc27c85e317b927561128d2892db176430b40df81be0a9a31dc63b1fba036c26d46ad8d5a10d2413d08112d91b9637283eb104d263e3dc89d48ee71dcc2574901861a27923e3c7c7131d100e8b08a8c8307100c480818315ed2d162898376968729cc4bd8311152d209e3858826893712c424d8ee89457103c5154b41896612647054b3d9dca3b9c2028dc0942b3f143a785128307104c5e541798346060a0b7c17902de0682497c1490a7122f649788929177164c84b40df81be) (ReplayFast.packedGroup 6 0xe3429e86e905ca0e3401185bf073e1d7c31c46e9873e28c2370ca6f05cd148e7ce85228c67331c05980b7072d18161978b9e8a7b00a401145238dc231ac2c98bee871b008c1cf8465046d03ce196813081232254818402381220e34079825f01220ddc31385bf1f02008c37482e505ba2304472402384c2008c1bb86150472129618e88e4871b0c9c1c6421f81762b1401b89eb043d0e3616f838281e703cc1938091071a0e0a248c657120d0f0649288df0e7a24421c6c2df01e5092e06280c319ca120c675421b8436084469240f3812203cc0aac131065a0e0a079c09101e61b9c56440f3812208e4079861110ba0ddc18e895e81e721741e0825d012208e42df8377105a2f6c604831d01e607145d9816901f205fc31981010922115c4aa40f386ee1d7c31385bf18122f6c3a7885d04720c6c1948b4505b21b2c504811701e6148c7cb8865060e0e345c240f38ad6055485e8b1101e63ab412582671d3905562b581550b410f0651180908713364c2528d8a870b02ec1ae8bc8866b09743cc4155926a142c4aa4067809a019a057d1c30a7a09c454d40918122313c229409181220b7c05789c908ca30f2057c09105be0b5405788c9113d02be04882df05aa0b8c45489d706320cd419b831304ba0c9c16383db1f3602bc1ef83db105a2f6c4ce8461070a0f041c481550d8e283406b85130e162e2c40440af92d6241c30280af050e24aa23ec96313b211f44e246058c0a248a139c78304e527a64e788e713b232642a88c0c8a5b14b46b584831a5527060f9802a8ed71dac11a82291a551dae54e876a9153024445481cd13672454545828d1391267e37088929153024416a81cd07b60f7c7cd846121d602440e688a892ef245c5498287145d258606c8262925726cc4e089608a5b02fc6d78df30a5a3742454c89f136121ae49288df10d62442452cde5017e36123e3c0a5116d126e24d88a48e670fdc4bb44e183c60bc409180430fe210a2249c2350452347a165cd0f017e368a159c8a91de10a2e4168b8083130624821811a84df207c54341a994061f1c49f828b125503967ce8d8d17990246072895f01ca0244159846509260b74591409185660244128824f065a0394315825d03aa20b47e28add056e09bc13682cb05ce44c415c81a88597100c6a18f131ac23c6411a88808567024411f81f3041e094412780e50c56097c12e84651f8a0acc24a8251049e0754541840310ca28e453242b388ca15745418403095a0b2a072c0e50e561c74392873305660f7c59280e581ca0f7a176c23f05b63162072c09101ca45ec1ed41a98e9e06bc432852909c10396421823f07b60bb4048823f20f206a40f182f104be09740ea825104da0b943a787f510ca0124270902b1546212c436852901c906a61728091047e0f6c83c82ed04be09740ea825108c20e142ae81a910ce253a2aed199163615aa0d4c1a916d2267c2d089e8835306a42ae44d98146029457c428f951629c414789148123024426c80a5014609840118aab047e227c50183df07b611841c48af9838a219c45b4aab81222aac26c4add913e280a555c26100461fc60f182f1014a028c0e288b701f2091a26cc2c7012209843f8823f113e2aac60184d895571fc4555499d97b620b457c8b2c8fe302443f88ab5105a0984085899d041a0b6410447f1905a0f7c1ed90790fe22af64dd871519612aae11f83df0f331e640984a1586fa3f2462c4819809e20624efc2ed047d26761328f9d08c2112459f8b071c9e3a8c6ac8f071df600cc2db8b2e9317262c58e48cb847e0b6439842c990662b9a0e1c1c3059120ee21b8435016a2bea414c229046a20ea3e4c7c914ed121e4dd84868f8f0a341448abc8dc33e7463583ed191609ca224c8290891121e1f6859f0e290c061f1832f0602121a29bc1f1047d141e0f182f087830f7c21783da8123024416382630a0e14dc16c82e5047e0f0435290cb1f3a07cc13b86e11fb2277c2308d4308a626747b246e18e4a1cac352902b06360c1c7ee902f094e277c6a187c68a0f0244024826313ae14dc16c82e5047e1b84283895f219640ac7ce82770e4a0c1c18d81c5129e15843208adc8a0f141c7ee84dc8dc30f7c1ed879918b10ace15983de8cab09dc09840918a6e0b6411f83c10a6e08fc13189d701220b9416c812303e6116c32a831a849730347568df504963cfa32ac6a517b61e642b58f9707be23dc6a1845300d23da229bc537026110b60f1820505e210b229bcf9d09261e641ef44939406118c2298c3c885b2d347ea409181f6040c080809104c60c6c1ff895f07be0f6c230889b0712109c54c886487ff19540fec78304ed024604882d902960f0411f414b81f6040c0808125065a3e74057878303e609dc0d9826310ca18941ff8a99063502463a780fb0202048c09282e70656098c18d814b03fa227c162810302022f6c555902107be0f6c2308427085a1b8444d8385071214dc04841fd85ce0cac15882b911ee0d845ed8a150ace124a0a5c0fb020602bc3c181fd0be6052c4324659a05e1cbc4fa40af84e606740d580af11950f0662c83db12bd0ace32c83da846f08dc1e082b307760f1c6b342b387823cb41de8d8681bf0acc15a80df0eb20682584cb7710c92be644c9020958b0c9c194832e843f087c56248af95ee22ba068cb09167a))) (q (q (ReplayFast.packedGroup 6 0x40ac42e86370c6a05641cf86690cc6199c22c908307b60b9c15585f3119e07142b580d104be0c0440f854481a315ac131876b11c2034202cc85d0c6e18d40ac81250246442c173832b106601641ef83d70bf219943308a1b039e2214380854306b6021445e82c880b3217431b863502b2049488582e710660cac09186690cc6199c22c88cf07b6087c1778ae70dc20dac5c8805905f61ec428a8262843f150c3429059110903461778457113e0f8c0684159a2da01fc0ac83df07ae17e433286611f36070e3e7899a82b301fc33486630cce11641ed88b11f3622d446a40b981f2091a013c0450c1e438401383df07ba2a943d389752056432c13189df1546091432690d3065e1d8c4354027808a438431a863701422174334866308b2009c55287a706da0f34815916904c6003c008801313b62a8c06c855d11ae11045b483ff02b1009e42e8045123e183c1ed80b92196009c12f80e1a156277a013c6350c6e183c1ed823f009222c44d881c3004d02e6022866308b2247c33486350c6e04944f083471faa183c1cf885d047e098c10f88b10172070c81780e11f552786022860f10ba27843f8c7f1047d278607f80f910ba011448f860f13620f6a4e0cb6911f126c611f82631292277a48fc60f048520a651d828315011dae136856b04c6230406c882913ce1daa022c0a1008923064f48922867702fc6e340a190ba0d3c050861111820c9c1c1833a92232f6c60488a707a1028637880a100c10d3e31b8635069d23e613688f88aa31a14442426d84da2a3c2a88a9684db153c2aa8aa0817309b405c47f391fe247c48887f3123125d63d3812c92d728ac4f049558da2255452a845116850e1e1c38a6292bf27144ec830d138d05660c58f0f1b8a3c2c77e81591c19058e489892502c6244247ccaa114d6058c53b46038c0623e2393c1c3144d1c9638c8724832f16ec0cb4001878a00021c5c6c10715194e3298a1e863b217418e41d783ae1c9a405c1d51015201619488048beb1c042fa49598e0228fa47cc74914391f3e0eb87ce8bdf010c2f743a187422dca47ac8f505851c963928a7891c30bec7f443d98c020f642f2823e90bf296c6e840c3818a030c67a43d190ba21dc1e8460984720f7a042c889010a3e1210ec179211d071e42f8276808b011410e802300c20a8c0e3905b10ba18240528aa5104f212c4c04609838e05e44c0882689d31e0c098421d808a0874820884301f208ec47c824783c60bc412344499c96120c765428b84a221fa10ec85d09d1070e38d88e0808b256430a86090046171c7bc86391f0218ac1318ba502160114053886d038601ec145879d089208744d84609a29e18224acc1cd0c1125565618ad50da61b547b5460990860184453824311ca18244a6cbdb0849252612889c0926b026c4b948f99446090a471cdd71be636bc59d8cf48e67131c39948af981221f23a9d0a302591b2e0f8823a8d8f388c2028da48d8b1b1450c875306c112a61e9823e88c336846f884a91bd10a8e01185c71f7e040401185c71f7e12540308b631116011c19386cb066e0c4c7bc8f810c7220b45ed82a31d16144c16f80fb05aa185445781c30d8e227c27188f900d211821c5c38b09ed1b2e0118061008e0c9c36580a700fa01ec0da43ff87c60ffc5a14681929a238c2a68948856b167c3408ac685470a8c19582b50a250bb630882ec9107220c18d48c18c22210a41dc639105a2f6c18e8d3910d11ec6158829f07d9018603088428ecf3da43678f668e573e6c5e68974894b2e5455a406180c2217401185c7094a18e2365c0230b8e28da243d0a1047d018601184870b8e0da400782d900c220b45ed820d2196109232ac55711bd10de11c82d90872277c21b44878472121a24bc439112620ea21bc435086e015c69d448780c2432c01185c71ef23e044168bdb10d2277c3b383dc854f098c0538ba51f120a9a230cf691ebe3acc7b38d8522ce39c21ffc49704050d061e68a18840738bc7ba84a91ed901863d8810100c1070e42e83cd175a1182030c06103860552030c7b10386472c01184cb14b203ec0918125008e2d8c42e85c70852080c16e8aeb1ef218e44168bdb0a6218ac15283ff04c6081c18d83410d960694432848700c1080e01180470f62070c07d82e704060ac432a448790ba04c42438251180a2e7232ac5c71f02215c09842038046011c2e3836902461ec409284cb03862174101851905920c74098451987ba017c5a988930a322192101c023008e171c1b487b1038621741e6820315ce0b24395862908c2226c21e42038046011c2e381c30f6203ec7c08639105a18ac42a865482931b74299820302911ec63d380228d5b203452241c3918208e401180470f62171c163836906da222c30883cf02021f740e1448b913610ea0e1c5e910ba0ddc356831d126a256424581bd0385052e127814a925707cc436490798d610e450a48c18046011c2e3836d10ba2304130825d02962392464c86d0419230601185c70c7218ac11f84e1824a217427082628d5b21745ed8c090d5a1122454c2e720421afc57342c985920b9a44ac32b22dd193e48a8a8b050e28b22d9cbdb0549156e2ad864f1cc616cc73047998116098a3a7c25104e51cf65ab8e6e8e170cdc3a746e98a46316229ec75f06ed0e363588a6082a3054410440238046) (ReplayFast.packedGroup 6 0xf741ef836d001e40bc2224157a2d21aa2074c6350002171442e80e90e921a7c34e8647112210fc22c80ef05c60b7481590cb22d241640ab889f04f228820a4c32f1396052424f41578e92217432386df035e1bdc364868d1f3622c426484cf0a661b9403490d3153e08144698a55021606dc52180a10596238c0ab896e81d318d400085c510ba408445d84230cfa19e40f583dd07be0d8c87d902b205e0b24173805f01d22af20f5c67b0b8a19a4331854102a3233c28441498aaa155c4b74045804e0112077cffd12c103860778908808b011453e40a181063212043ccf719f2339436789b88107089c11a80bf1b6101f63e687c480b314d43888531011222841fd404585de07aa000c04521f60002013cd8f017e37b2000c0830002011431a86370142217402c825f02162e9403e812d205645a486590ab004e17e43328661218e095c23882c8804f011431a805904be01f486590ab000218dc09680a105ce1b148158083004e1e8c1ee83df060a26ec59b832f113e3ddc4798378804f011431a805904be01f486590ab000218dc09680a105ce1b1408a885d106645a4815808f0106009c21f86690cc606bc37b814906a20f342f382ff124607ec197830f0e8611f4414828904fe10642af897280fb020c02280590216097c00080270c6a18dc050885d0eaa16ac03e807b2156021c2fc86670cca1984863872704ae3ddc1ce83d712b2038409286e081c308644e6408781c222540da4059808a020c00080270c6a18dc050885d010e04b48b482e7106601642fc86650cc222141ad83f7013a136a06cc669119d016600080a1010e04b417382c72056011404180270c6a18dc42e826300b20f741ef875b06c603a444f80d881d3163c44990050c9603a206cc7e70d59016613180010142021c09682e72056432c2f981b7022a217402286370c6a20cc8b48083004e10fc334866308b2233c06c814906c60f341a085e705920164074ca3d01d227c202cc9230dee098c122885d02a20f8c38090bd00b1054629d856709861c14197830f10d611f413f82468293432c8b4812d0a52348a043c0830002009c02286350c6e028442e810301f6098c17d82e7024a048c195883313f2021c0a485f90cca19840e7888503961c041ad8151059105260a483dc810f0b9c1958263173a224c04382f9059105260228635000202841738637004e040c07d89f90d8a2174419832b0246049404186690cc6116406c836b099613441e685e7059205241f1c92300d2288453d850513690dae19583db11620dac5ce42fb8002011404180270c6a18dc050885d204a45b40ac84cb09a227d407085f90cce1994330825705f607ea070c2331246258c4e389d906221b42041c08301460294013885d104d020e3de80268003009c02280a110ba0f8c000808304be03841b183510c1e08fc0f182f10486029c03d90ab00fa2e94085808f1efe277c1068d3b07ba167c82c85e3087e19a415281af05fe248c0fd86f7065e1d0c18788290aaa106620c87130fd6211a070c60f0fe1020e00080450c1e009c31a8637014221740418f7f205603843d183dd0eb612147ee8303065e1d8c0fdc1fb08811216022860f01c20f74000812d0106009c26d8567090a26844ef4485804e000426d853b008a18dc42e86350c1e03841ee875b0106028419787630883248c0b1833b8a0a2472070c001219645a47bf804501060f8c01386350c6e02841cf885d0cd2198c22c83cd13b6038426183f7084a110402286370002432c33491690cc603841fb842510ba22147bf8fdd07c6009c261843f01063f4c02c84a884d7155c4c58505118626aa0fdc655122d0166197834304c61bdc122830f10d620a42aa805881c3020c02280270002136c2b3853b07c6116421f902b06a218dc050885d0952098c0f1824501b21c1429c8331065e1bdc0fa892310d60c3c3a188290e26212441f87ed0f52106404d826a8107000401381791301000601383e306c6011430780830002097c19d80a700f60f74070824280030f8c01384d1008a020c30787a309960d8c050885d03f603ec1ee82fb14aa26c481289550a6a187c7828d5d00023c520fdc101004d020e01383e30996011430783cd03f61f7404141fb84be121c27082428107028402280270c1e0f8c22c81010cc619a426884cb0c6e0e7c42e80830f7219040fd82d90296110603484411ca6371c6ae8f170b76293a220ca55015620a4141831112e107ee81288a70482095c54c81fb10c9020e01380fb008a183c1f183630c6a217404143ffa246155c4d740838952098c12181e312920bc45fd811b010606d21f1c0450c1e0f7c022860f004e18d431b885d08b20f6c3ad9077047d0d1e3e68a72867703f411f424792e228a451d809b159d03f607e824686031a54510427d91ce244c13e88fe81a3034453942fb81861d8c19787b900d102762b3809d12f903a624280e88187030c45242ef8aaa14fc4ae40d1850628ba02cc33b1ab9009e02286350c6e028442e802721f6016455287a706da25d4007801105ce1a5c2ae90cb022a253c17786650cc2286c06842ef85ce09b446080d114661b14856832e81a309b44608b6914f5016601380450c6a18dc050885d00b240ac8b480d107be17e43328661110a095c84183f713ea129c4e040d18142011401380592196)) (q (ReplayFast.packedGroup 6 0x42ac46580e1a03a0832013c02714f901660e18b988007038402c85fd0c1616fc0018bdb08f6229c434813081e708945804059800645b44539025025a03cc07085bf0002098412e830910ba185431a85f90cca19844d490ab0b5e056408e835b024225d45b18421125222e402c41218cc219942df821304320d6c0f38aff1066265c16040f381c2199c2df8003122103a60c887c281c303a4001800104660384130825d10ba03cc09683df008e2d8c7bc887d025e05cc18d90bd00d2030c47340f381c2000419a80e980060004070826104ba21740e480e9025a04bc1ef8f79151103a6001823300020c641848313087e11f202ccce711ba23f447588f111da06ec2af86fd00b103860018001046626a412e88a721562882037d12307fe2c2a001c00100de000c18c81550002000c18c806f0b7e097442e86350bf2199c30586650cc22214173832b022a20cc1ad83f7205e2b9c4dd908f02021e9c1eb400380de000c03ec24703f5000e42e806f0bf2221433086650c16199c31a85bf0002098412e80e1064e0c4c16a800313ea079c804807d12461f9c19d827f1246141451a40e186362d3c173407d901a1242037c00104c2217403e831900de008c0308fa7038a2cb4043c4cf133a069c0c2406f800201f4130885d0c6e18d4074808702fe1cdc7d38123020211640db806f0d520a6401b80bb0eda1e147eb85010c82291a043c0e90c6a18dc000807d038a097442e80f301c22d1c3528749010e19aa070c0e10e921a7444840f381d218d4000807d062e098442e86690cc606dc0ab86df0d3a236c85f856122d21b92074c07d01e603a4080812081e7217431b8635000201f418c834f05ce20cc19583170cd2198c0d780e902022e4410f87a70cb222c416440e990ba000403e8319069e0b9c08a908e80fb01f4074885d1592267417180f281d301f4041c00100c20cdc0e482d505c60c9c0118acb17b620b415188d90a2501f6000825d10ba18dc31a807d01061cdc070874905c62244815902d0635038635288bb08460f743ad89bb1152072487780878c962932041c00100fa18d431b82c704c20974184885d0cd2198c22c81b705c60b7436f831b1fca0ca40e586410d52125482c80690ace1b2421f808701d2020c7d380a1a19642aa043c43f073e162c44f83cd03d62942041c0690ace224c4b288e3008a1c7c38680a115c606e203ec85d069e04cc17381150002098404187a3098a0b1c1ef807d010e049444587a7205e263c28c8069113e030c32f86ac810f01f442e834f02660b9c000831b04ba098431b863501061e8c16383092056432c18390ab05620a7c362889f110a0e1c35688f3010e038203ec85d069e020c000825d04c218dc1ef83dd02660b9c08a831b098a0b1c184853b16c6159c0b890cb11ee26ec14f889f110a0e1c35688f300f9021e043870c826721741a780830c6e000418982d521de04cc1ef911b111621ea099c85d069e020c87786490c96072452640e192461d9c47982170d9e39ec1088e9a8107198c334843f0c6a18dc163800104c20974184885d02660c6c17381151066233c0e58fe50dee0b1417b85cb20b209ec2b380691376020c0748045111601f4050c0a101c2054454e8d94810701a42b3843f073e00c402287fd01062882043c26b07fd020e144870d04fe020c49a80868267198c334843f0002098412e830906260b5415382570f4e011c5b180fb03fa11f4184889f14a61bdc3fe80a104fe04ca12bc00106260b5421f830907b63e6c12b42a780020c4c16a81c9087e097418490cb025242ac089820504af227c23e42478dce42620fdc061064e0e0a0c6cfa705450546114823509c904ce45189710abe28ea02cc8ed066623f2029c34304190006000805900a604cc56481498c22090a099c13300b200040a88b2d0202040c0a4415180a604b20a4c5c510ba2f6c4168639159220ec4058b2b054e41c2099c05900a6453c09840ef87a6090a029c059000221740118b2d0e3e3de42e284cf09aa20b44ce86dd064e069c0cf832900a603ba02cc1330002016454a413380b2000442e807f03c60bc407488850cf219ec2a081cf07bd03a62fc85e507b5016607482e500b103de30788b1047d016600080591f4e03a4307885d07be408433d86790d4a134c45d85c50cd2198c2a081cb0eb20c9c7fb810101df0cbc0348c6480b303a417280590d4a000202cc0e910ba03bc02c864701ed0166074860f01de131400090210cfa40bc42e863501d2183c07787a30002408409984cf0cfa0d8c02c823f11760f7402f9077157a363421b41338c1e0f7a077c0e9000219a433182e522d21fd2074c6350002171442e80e90ae63e9c0a881490d4a0a645a3818d0e9219ec1ef82bf0cc61aa422c87db0fb2072c3ac8037017603bc0f183310ac6227c28081330a9e1264660414990ba000431a80e902a23e9c2b983df036e1a7c080838b1f4e134c24a839f10ba43ec16e88b107b6227c7ca838f161205220f5c52d113a217a0dbc1eb204103a631a800110ba054407481b70d4a2d1c3a481570cd6192c0e28a4c836f2174000863502a203a488681b70dbe1d2434e864711b60714551905b0f8d06de2e288bb08460b2415b898082a31714373909f0cca198433d81510d4503a607480010d4a1d2431a885d0b8a06345ff81570cd6) (ReplayFast.packedGroup 6 0x662ec85bf0c321b9c333800310ba198431a8603110a1994039803500e21c9c1cd8b8d00320a543aa86cc80e317642df861910ba085c05d81e107ee1c0473e8b8c806b01c401a407388f61862038c5d909ba11fc2408b8c806b085c3ae80bb07ee2ff2001c0370cce15ec2ec86650cc216fc42e839f000618ac40583f707d60d6c01a826d0c66241c4db888f106900d65df857b073e097c50a86570c8a00d403883b919e60e24207886280e32bd47988eaf1ad23cec6e781d901aa01342dd878d10de1ebc791857705d246d2001c667177e000c01b857b0bb21994330885d0cb60e7c03886570c8a00d4509826700e60a4c3d588850f1e0fac5ba8d69032e3cea039c80d089a03146b48b750f1a1e7c040811c800700dc333857b0cca19841cf8bbf00e601c403f86570c8a00d4053844d018a35a4686886317f212546c986e7000501ce333857b006e176433286610b7e01cc12f880c814f00dc11b86650cc216fc2bd85d9073e3d3c0398a1300e2195c3228267014d01c629186650cc216fc2ec899f142a0df4374823900e213cc3e782c0814f196c14987ab0f1e0762039c80b07ee250c1f584a7123500d601b885d046e1994330865b177e16fc2bd85d91e52360c01a8b750f1a1e4c3c8879f0ff21eb40398e25014e203414982671d56202c1fb83eb1eba29fc19a40a7806e097c755826710723d4c8c586290a2216bc1fb83eb06b63d747b28a7f030901ce5ba878d0f3e360c0268035006e21741a7880d0086097c7558267107207b47a9807316e2462c0538885028a1c041fb8534869f16f43f14341844e314219dc227134d0cd60678756858b0b14157433396621f2a177c0c505dd0c462e8879b0f1e208c3c687b30b7a08441df85750dea0742187c287030d0c1600084648603224c17dc25f0a4508be0008a00830f16dc11785170766061a17cc5b7030e301a177c3ad18a10bb67ed913a85d7258c18889c6827f03e409f42cb88aa251212bcfe104ad0b16833807e856f00e48c38b0e854f141c11f40df81be038a01fc03f0b721232151cb190f9a2c3213fd0eb0c36056213ec00b10ca432a13dc00b022e22cc834426da1d6340a135c12302f1095e7dd894e849700041be408184be02048c585851a82356c1258d4505d629a2125c0db23162dc42d5816722410206040804302f6029a124c435087606ac04242478c1e1834005422598b22e241064217842e190a10fc39109f9070e7c783bd0385086e2b0901c842f146c3ae421393fa27944b488ef0f7e281a0fdc995034e26320fbcbcd087a06940ce81ab15e623420f5c0e5141e0ff20f3c6530e0107961c8872683870e8c6bb41b78572081a04bc0971ad506ce0d782b90e61069e2af85491321067e2e18368832329fc39e418d8b8e008a0c2ca5f1f8637f20c0cf151e1e0f1c6ae417186b618c40d7416f82d206ca0b1c8672195056610d844282af03742e7415584922e8a0a8c69113b104be4f38f7b0301022621e8089025e1d620a5c8930ffd05260e9805f005504ce2e48efe825f14bc1fe4121846e45d42bd41198aaa046208ecd41107235f208cc557130900260048119076236646888b131a5900261d783c71ae2002467641199ea23d2c70f88411cd103de53683c707623be2077c539170a24ba068c30104f902ae493890d03ca23ea050c493187d023668a8629231a0fea043d0ab119a09d2013cdf319ea08bc6d740038b8a1a82000c0030002052401340018006009c170885d0002023405580d100c2098459680a11f4e067c19480870e8103463088db905da0f72055c027011a000c17280ee814321744ce8060811b009c04680030c22008c121408d804e000c42e88c505ca292a041c0d1122d01764b588c6804f01740138ac880bb0004001808300ba009c7bc826104ba21740969025114e03dc11d8243008e0234300887f02e6011c2e3831b12a2036c0eb81f70b65017604180a1004e000c107800104c209741cf885d114e090c1eb83d90b7e0174055824b01ee04642248ad10d96467a08cc85d11ca2c4413b87150ca21c9a07bc119047502ae317894b01561b4c491405d84760f5c02f82430b7e0f648b688a7204a04b47c08c0903061e74046805d10ca05ba055c44915da12c476040a1804e028405580f68233078c1789025114e433c0e48fed04861c7413b894681ef2f6c00188a7048604641e840ab831a008a050c12d0107009c0118acb1216020a013c0030c1e009c121404596f60c6a013c0030c1e000412e8045047e009c1ee860913be1e9c05040278006183c11f81e305e218d431b885d0cd2198c013905913ea154414240278cc619a422c80030c1e000411f81e305e20b7c02286a50c6e098412e907701ee1e9c1b690cb001e004c85588d711961c8c5b4826d004e1e9447c816308c202fc0048d8a808b000c30786350c6e000412e885d047e01141ee89df0bca1d6c38a404590ba000400186370c6a0484307823f03c60bc416c82df058e098412e8309073e10fc22c86690cc61fd408e8317079a276c097856700d2011431d80ab029608fc0f182f10fea04cc606892310521b3c3478e7b1be6293c6ca41338676248a055d02b060e1bdc3fe8ae3015504be384814f06862012090c60f07b61d6c07b411d8c1e08fc0f182f105b20b7c18d81011302253c86581130ac2)))) (q (q (q (ReplayFast.packedGroup 6 0x22e1a986930982174c62d80eb061213d2040c0731246272c4e7835311ce113403681c100e215e440988011006071425f80eb0102022c046d09513a1022e27186b3091e41c44e140819396273c1a988e7089a01b40e080710af2204c40084bf01d601cc4918803038a39f44e886b3171e270a03cc0731246272c4e7835311ce113403681c100e215e440988030fbe119c73e89d1001a43641e489c30bd20b74378400d939e01cc49184671cfa2744236839f218a276439f89cb06a6239c226806d038201c42bc88110fd2204c3ef881710ea21c41ba837309d601e4049808101321d4400683cb10421e242f686f90cb618f42328c771039020605f88e680f3272c4e788e7089a315a039c0730d92272c4e7835300da0e7c86286a51e7501ce0a889ce80e315544ec406d873e1f942818c9d13a1019e4e5844d073e21cc59c80d10612257c326837104b2093c58290f520123e740d580b308ba1b0c036866a80b3239c04d8b7d12c500d6391871b068606da00cca7312f60c2c534400380b2198433280730cce006442e87fb06b618d403c85fb0c1a183c2df808b00ce23dc00187d106d24314038800f00220a541fd843b04fa20341e040038116198433280730cce006442e87fb07d60fdc31a8079006a183430785bf0122186c06a800300160204091889b024a26b2001c0d50116198433380190c1e17ec03c80670122186c1f980590cca01cc42e87fb07d60d6c1fb8035047216fc00180ef01020a547f9808d0f3103be04e84571fe615ac0bf879881ab0244330866500e6199c00c885d0ff60fac1fb80790c1e129c4a182470006027649d845115b1024602c866100e61994333801910ba1fec1ad860f0bf601e4045806707d60fdc01a8239041e16fc04e80911286091c0018190813b17ec42e87010c1e02044c9824702ba3d82048cb710f3205fc046c2df0089022e00c80350472016480486610cca01cc333885d0ff60fdc03c82c70bf6183430785bf16da2f5c30d808b011a1c041989191034603bc081902a811b14ec30d8567067a02343e8826306120c5c1a3803d101a1fca046c5670ac60fac1fb8943026e05f4131408b8cc219940398667003221743fd83eb07ee01e430785bf0102027202cc6610cca01cc333801910ba1fec1f5835b07ee18d403c8035047217ec30785bf04ba097c0458b6d17ae186c046805901020242046c331034a09e4382811a80b3158c3de8566806b006430780730cce199433085bf10ba18d43fd83f707d600d404089f500b1020626b8fe109b501663328667003221743fd8661006a16fc02c85fb010201cc1fb860f0c3608ec046809d856a02468628247173502063308667003201642fd860f010100d63308667003201642fd860f00f200d4040c081047500d600c85fb0cc200d402c808d047502061be8939044901e631a86610cca01cc333801910ba1fec1fb85bf13e900d603986610cca199c00c885d0ff60fdc31a860f0b7e00d42df80190c1e25fc33380190bf6183c3308b6d17ae16fc039866510ba1fec1fb83eb06b6183403c825f04c2248c30d829c80f3217403c8701066246440cc814d10b501e62b38563026e04044304035936e00d427b4067971a3e94320405980ce00642fd86650cc216fc42e863500b1019e16c8019800201cc33386650cc216fc42e863500f21c8c00c85d9110a1c041fb902f1719006600c86670cc216fc42e808100ce11ec87d80d520ce098430d8091091609ea033c0810cce006403380730cc216fc32189390c36027408080f901fe215c0fe87830bb6419c1f7856d04ba093c0ba8403095a2a1a04ec0190c86199c039863500f2019c33085bf023a17dc4f9809d20e20974043411d8c86419c162827f058e057a04ec7230cce199433085bf10ba17dc2cc888713e61c0458c83eb013a01a478240818cca21742df86610c6a276c333801900e601e4033812d219610ec30d80d50c863edc4cc827721a6419c040856d211e097458c801b101209ba06ac6670b7e11ec8338159139100660338667003215ea053c9410a0a24f2048c80d0cae23ba03cc6650b7e21740e7836f04d21862033c6670fa2024440685bf00320da4862800f00f2195c47788f10752112c6c18de300ce3a5a03cc6350cca16fc42e85db20ce33fc16e8078812316fc00c885d0c6a02442df8369001e00647f086670cc2432c096843b0c36020413c8159121e0b8c06840818bb644a467f907119c101ce2df800101aa00040398667006e06c419683270cc202ec040843b0c3632341d186428103000400c80738bf6183c107866705e2198442e888501022d4402680a7023a02ec0398be0823b16fc06acfe122d1029e01b83bd18de01c405d408190ba17ec442860d0c1e083c33386650362198430d843b00e200dc05d83b505e20cb41938a49081e0e145e4849509620d5c00587d905e62d92039c5bd235500d62ec8b6d13de286a00cc5d90b7e199c332866110ba221431a8035112601c403f801900e60e545c68701010210aa039c5bf0c3201cc040c3270c8501ce37386b50b7e21740f083f706b6286c380811f03561e748c58799026e115c26b8ae912762b642aa80c280e317642df8369218a003c154839b155a06ac0d685650f390066330866510ba176444280351126006403f4035865a09b431983f715ed) (ReplayFast.packedGroup 6 0x5362d185d6819f167c067413d83aa27c209bc0030cd502b642e88c50e750226056891480b3114448a4035800600d423d90e121f6248c1898b7d00b1015e32580010c3500d63a68b2921c2227c548866b1f3626a40e48327026e081410388d3006a015c2ce80010112117209bc74d1652438444f8a910cd643ec000825d1f3a117202cc9cb11ce27644e2896300b236b209ac2eb13b104ce0c68638824f3e2c2d781f90549047e27d84f90bc20e6208ec7d10045043670183b71c2104260848e730b6a396a084c5b70b7a3cb204fc13100460ce2047d0eb0bca24e203bc49d0405001e0038e1b011e38dc08e800700ee00040478e37024e008c7008e330de21b541218a04811f001c70d8df90b7a01dc689810d1c4e047c09e40779bf2089c68940078002001a00fcba90fc2007a003c127000e114c7134007821a344c00380931b49001e71b802f017e001c0998e2300ee027c3b887950a2e37e2003ce370b8e02fc04781331c461b1c2058e271c6a38cc1e381351c420f348628d0b1bf2125471683f10e8e04243c680070bca31ac1be8a150ff210bc27188690cda11da09ac0bf026904ce71b80bf0266076c710813580a237e2099c1271c4e0f1432e8001127d049e0938d13046a04da093c1351b4a344c0018e37000237e43e88e1b024e0efc0998482827b03144d3413b800608fa09bc0031c6d04ce0998e26826b344c05f865b000638dc6fc81870a2e16dc71087950ee2293c1df83c51c36389c0ed81330c42388a020c0410b6e08a40ef91031ef904ce71b82290cb6061c28b81091c421e543c887d50f5a04cc1e681db0fa2388c6d2840b017e38d41498d0b04ca2852099ce371782386c426849500020a44635837d1c4610bc20484071b4a38d42b5816d0f2d04a611591aa824f047c6fc85bd1a26031419d411f8772344a08ec3bb1c6504266fd811d0b6e0424719411d8066389c1e28dfb04461744199411b827a1d7a086c667025a04340114109842a01340848e1b077a46aa084c033042a3e343c788230f2a1d9402681e302120ab40e88e01021a38dc0f482870a8d04365e083d306bd04265e0839f078e0ec471b8e210cce2b941af823a81df155459040eb83ce0a12004c003001208da06ac8291249002631b80030fa2342c2688b4906d2004c06a80091ae5037e41580f081ab000c11f84c50f4621742f28907142a31ac4428431086614dc34590d3054103460018236819f1af444740c799e2359c2048d7a8183467c8d18768815703745fb4091812202a6196832711c9026e2558036812700043e8409185e2078c001823f000602448e582210e420bc4195872f065a0c9c3758c53046202aa048c09301220cb41938fa700022bf4321409381261b9c8b64093812245b41958f9505e2078c397832715cd0246107808f0126026404d809115fa024c04c80bb011e083c04d803701220ef41d181ad0e5e133427d8b4b13022e8204dc0930e5e32bc01b82a70dce1a9c0aa902f048d026626a813281273e9c047820f073e0bc405d8bc9070a16f401b84ab09320bcc5aa815716b9024624a84d507090236538891505122722045c85d09b102060e2885d20b61f1c10e407380e6423c08981c510ba13645704079800a2722039c07300ce048c07f80f90286139c3c18101062e01e4181870305322baa03cc2dd05c60b940e288e91f2a1a0c3758749026101ce03382e30dce000c030406d84be410a033c0671f260c5c01c4067838a03fc12a803f90ba21fa01cc14305fa0bfa012c35b01bd007e01c91be801b0f140604005939601b40e288e7089a003408081c100e215e44098803000a007c491802513a21abc2778109025100960e28cad0019007e5c789c30d660232002c153001a125403380050efa20c43bb89cb11ce113403681c100e215e4408882f02020e7c23380cf007e00944918e7d13a211bc4ec873f0df6007c346869909ba16c43898fbb06121ef2012c06d1396239c2268071001a019c01f80cf02a6125400287770ff207042bc8813106e04040e28743004a11dc3378078804b01b44e588e700e20034033803f10ea21c40128072807f054c24a80050eee1fe447381c113a63f0c3c5859b0cea0c2409a89d8804b04340c781930e86033c0a98495000a1df44188777089a07042bc88150eea203c4038813106e00941aa875101260fa406390c1077e00fc36b402589da042435787430af2204c41b87df092a0f242f5808b0d36009438b407382a6003424a8067000a1ddc3fc80811f8601ca040c9d91396239c226806d038201c42bc881310061abc278837306ea1d0c0068067019e054c24a80050ef61f4c3bc87bb0eee20443f48837103621d4438846f012201cc347808081230d542c487510db602a409d82d10f0d022e2bc88131006203c403834b08de1bec3ef818f032a13b428e86e307920f9c2e6859080cf003408089cb11ce1134036839f1c4a119409682c716fa019a040c59107ce105203cc67308de1b6409389d080e7054c0068495000a1ddc0678101139601b44738071038207144ec801f0cea04d4184859b13a611bc046401f8ff211e437d801e801b272c473844d00da07040388579102220bc3f488131002200c0e289cf06a601cc491808108ce39f44e8846908d6274c0a289d9011601e4006868d21b213044e180eb171d)) (q (ReplayFast.packedGroup 6 0xf6c044415781fe074209fc1830105047e0b9816e81cf1dcc257818f01ce38ba04ec09d08960b2a085c553144a2ba207ec11f072d02b60918125027d01ee00180ad00f61cd2056c07b035a17143a4885d0dce024c000825f04c24274448902909fe1a7459f823701122df4541856b22be0f8203dc093015a199c33181ad03b617143a4885d048e000436f81d30b5e081412f8261006a0b74129807b014a03f4101407b8216055c03d87552195094e44f83ed0b16022c09a8b9f01110926201831f1569091e42e81f98c6a05b206fc00301bd058e4eb882d10ee170466981630b5d026604c812c83ef000c7bc41638c4e058a00cc1f90032149438085210bca07da11ec42708b907de5c981f68473013c1774231873610cc0c0422b94ee29ac1868aa084531a946a184030565089e04281828407071442e905b116d04be42e878304a2080a04bc5a1025e0eec1e380968117071442e808b014602940ef8167116d070e0e18b7e8407212c08241c38386080c1d883af1ad9080e5088f1e81d742448474077840a240a003c0eb00ee2e9c00340eb80ee080c00384a11c51006600c80ea844b00642d3422380320922012c019004907de00c81f6836700640d9416f803205ba0b8c01902e1021600c808484430064214421f80321cca0bac01902e9087600c8622842f00645c84177803205da095c0190255085600c86e48423006423a420b803218b206bc01901ad081e00c8898840b006435441f980320a120f9c019117d07be00c894283d300643fa41e18032234a02dc01900b5077e00c856e83bb00642b241db803215020e9c0190a25071e00c850e836f006423841b580320fda0d7c01907d5068600c83e4833f00641bd418180323eaa0b1c01903b904de00c81b4822300640d7410580320682073c4b901cd039600c85a704b502be082908e8107077c0cf808303a60604057885d038e3edc0598162815f006404181810c9a074c0db885d03ea07140ed81370002079c44280af07ee04440e780ff014a01244d290c50c660a54072845c83b7020c42e81d3036e07cc35588670302423c04590cb04d6097485541c78022071a0c0c19f03b606020e9c1db0096067c0c0c1b705ca02a2025c1df033e0604041824f00961c6432690d3034a0c1c7ee8f9d03b62d0c16380011a2a186c3828069068d0606025800303b62d0c18d8181048a098c00086690fa21fbc54141818002067c0ed831b16860b1c0f08a83030210fc4918b6b03a5060604181b70096076c5a1800303d218cc38d86370fde3eec1b28763001243a4340818083d319a41d541e78c6a18dc326885d049e434c80481a503ea16bc0e5868312a1012e041864d033e076c09b843f058e29cc54b804b12f507860db808305ca006442e88c50c1a1d2432686ed07d622140fa824083bf06dc16c819e83b706dc16f819f836e067c0ecc0030485074e5598989047a2b320e8c019038a1cb20e3c0210e9d067e0e8812d038e06dc041885d033e000455b845f047607cc6358865176215ea0cfc1d1033e000422f419f838e00040418251002206dc55b85230af6067c12141d1800204b404181c71f3a094442e81b721d607cc4328bb108ca2adc041825306ee08da0e7c92b10ad071e041900f120a2a5c2278a6915e225ea0dbc9cb036e2a4c1468916836f00d44e58a730512245a0d8c0031db9012e2ac804a8107020c01a8976835b18dc31a87490006217448141958032074c4678195035d06662f98156832f117401b843c832b22340bec03505cd043600c85c100063f140008f81105a189c0ee8cd281eb187407a83b10746355207ac63f1dc5039e25b800681a70e9c74c40bb8b8617641e786168063341405d8e1101a600c205dc031073e02ec70480c18cce119205dc0c1000200c405d8452806300040188a82818310fc01880010fa21d8c06040d3878e3832066c41b0b050306682817d126d02ee001810c8063341400080bb0b8e1f446fb8031044e098c8a9865b0182383c5a480071c1a000c2dd8e111f1a0f1c36785dc8183000405d87d104c6171c8a9865b0c5637dc6ce84110816382470385f103b638440c38e048177380c7068df7044e034c24a881f17fe2d0200fc41d003d02a6564806081231ffc044403b81ce052201bcd3508c9006600c800116be45a200cc0190bd20cb4193800115fa022200cc0bb05e20ca41968019007606545cb8409195646d4619826716c202fc47f4019806e02440548c33032a2e5c1968329236a32ac63483270f0a2fb45f882b702a60062048d169048a00dc048826281530cb419380030181026e0018022806f00dc01dc003015100de05d8197006e2e1c66c841317da1e1404d8862806f0bc405d8bed0f361e543be8bbd032e0ca4193819919be465c62380cd063602ec01d8153006e03d20ccc2f101762fb43cd87950efa08445de819700760ca419384bd04ba30cc18d826702a61e842c34197972e06560489168832701a41514191957227fc144893a80ef01dc24e84bb09463dba0c7c4af096a1dcc25c8f74806f02ec2598036831b000c0784185877220f20bec3c31c1905b600181ee827f02442f740cf8b5a033a088c111027d057e360821e816302c44fb415d8e521c920acc6370319055e105859f03a6164c0e3820482ab074c3444151926211ca057d1c5015d) (ReplayFast.packedGroup 6 0xcc494405183e209743158bfb0e0e049c181803383460a5a00fc077008e010c00a801f0066014411f80bf003a0b7c07f810300ea07d40ac8635110a15ac000802f01a619a405740d381a60df40e140d38216350c35289150ad6303205fc01f0137011c011407598b205ca028c0470136007a019c01f05ca01da016c1af00e9007e0008077048600b400f823a805b01dc12186110006114c03b82430006184407f800f0476176c1068265041e011c021802d002201441228f9d0a46118c0698ce716f203c405f8dcd1baa16f41d3803281e3359c5ba878d0f3e20e48dd8d7a81a7118c2f4812901a633c437f892111be246432a844681a703c46e68dd50b7a034a078c0f10b7616f40b18f2e81e33e34078878d23761e7c41c8f2082530e8448a40f19816034c20491bb1e85014603b82430c22000c007823b0bb608341078047008601447ce852308c6390c7528db71a7e3aa42de80bf01a5014603b82430c0e014203bc00f00ee04a4078847b120a040c8a7800111020c4c599412980ee046e0238035004503c653a8232810f24cc0434077808e003c07886350002046c1738103035a01540018077040a02243258c36823703c40008047001e01fc67f8f9b046603d60e189c881e30004023800f035203c467f8f9b038503c60d48131008e03c429182750baa070a078c131008e008c10c81a901fe093c12e8aaf01ea2b945cf40cd80462412062c131048608ec2ed820c803f176c00f40c38e960b5c5db837f05ee085a05ec1d5017a00d47f68f970b4a04ca05ec3151faa107c0a387d7210500ee161803b198902ee21f845317ae186a057c1b50cb102ae42e810310ca03ec057406d908a00ac456839302c210f202bc1d30265013e7288f1310823c2a019c04f025100be0178003024a048c00087a3006a00cc10782e505b2015c05581011762350c35280bb017a100c03690cc817b3c2478c8d611de23c5c2da80c5081a1f0205dc0f901fe04940b78783011102ae55a891500d6030c3b18069063609744a9406b8086088202bc003009900ce0178003000200cc026cb5f046d00ce00089c9005e00d4019857314b2000c09281230002227c3db877f009a0634838805513b901362b980350f461a940eb80a702062ad40268261131e069c061404d84421d8a019c02f006a000c092800101be0b9c4e4889f187a0ac40198309094a100c0368248806700bc01a80df05ce000c00089c9113e0ac43db8c3d098a2174092812300ae00cc27e857102b629641b088ab0bca3e7422d82310a560974520403390ba002c1be848b0c3500be000802302b23f82014cd85078e3d9a00fc5bf01e100366a6800d1dba000c00f800102c5007e0068edd000600cc76880291dbe007c0178ec51c8e27541ae84b70cee04b40558eda8067003476e8003005e3b1472389d516ea1e543ea85bd003e10fc1dc818506ba10342008edb0c523f148b98dfe805f000400f800d1dba268c019401f801a3b747238dbb1f3227540358e9f0002007c768811b1d8a16f40698c0b009a3b3200fc00d1dba00bc0018001140208ec684806b1d3e27547238dbb049a3b1400f8ecd03ba31ac0668ece803f01ac74f8e471b760934762800d1dba3e6400f81f680eb0004078402f9b7601ac74f807513aa391c017800d1dba17642ed8e931d02147c0f6406b801a3b7405e80518006454a026cec51b76102411e8ece801b0144768804d1d0217a405e8001001a36ec12f8e47048620944cf8ecc801b014476885e9000208d4121800c80a317a405e805100023eec6dd824300d5014676283bf0bd208b4723804d1d02000428b8b670f1a3ebc0288ecf05223b34176818680a3391c28b878d0f3e17a4000804d1d0210246dd825f04860c0474f8ecd10720c3c028404d83c617a412081b11c8e01342db834106223e640498ec480d73b740d88d4d017a00041b4806b0022391c767892d2376145c766841b103101ae05e808308161d4c76d4033842a353400180bb1d9a013c0d88e4700662754062823900d616043b08faf070210740fbc1f71d9d085608d8ed0836306c41cf8b5f025906c61cf8d4d1d8a0efc0d880bd074e0efc766896d1db9082e2ed864d045d07ee2e1897e82370f4c2e186671fc22c7c08d8aca81fb10bc07e41b782220bdc0db41a7834e07ec2a6854b15bd069e56d81a715dd07f62258b58835f16fc12140f18006184a057c22503f9021e453827880ab000c3a4864d00aa021c326885d0e9202bc37881af10a606744c140af810e19343a4885d0c6e081c35d82e5048d021e0578035010e193407886c90002117487580b71f3a1794869825d065e2a7c10580ef150502be3a4885d0b3a05b417280350b26240c35b84df0c9a03c458184d30002296431980af042a432c86940af8a4a2f3422e40878e9201ec326885d010e02bc31b8903057e22340d7869f11b601cc10d90be815f021c42e859d0b2a169443481ab015d021e3a4864d00ab01dc2ce862b1656021c172864d00ee0154378407790ba03c43a4863700ed094e7fd833f0649058e5ed8162803f101400f424d80ea16f412642478e92021c315869f1205082e07b8ad683d707ac39541db8112140c28681db12b60a0c52b420382221c041054049814a01220edcabb15a5075e080800a83172a943d3818a831f075c42841738386))) (q (q (ReplayFast.packedGroup 6 0x285c5c182f9149e21646358dd480b7192c31b863510ba0b7403d888d00aa224c0f580b11fca2fea026c1c5087218a47c881df0461011609d8049029100be0d29100804b217401a802f0c6e198c012808900260154022866916be001c0918125156a07a4026817d057207fc8988a3d039602ac06e831b00da0642026c035011201540f48007156a004c0e781e701f6037418d806d150d01165b7827501b618ac09d82c8804b04940918007005e2d7c00181c300260114331806b0cd200d4041804d004a016c10f823d0ace220c7e9860480b7070c3fb845d084e025a026c85d11361172022cfd5033e041c06e80fc805f000c0268007006a01d455a891502760b640178125000e048c03580350ec6097400980451f2e0bd406d859f026e016c4648271034101d603a8003113e272203ac007006a00bc001885d0c6e15ac26984c7035a296417389c906fa0ac443d848b0c3630f2039c8931f360df447a8fc880db126c4df4067800e442202cc5970b4a167c5ee815480a3001c847403f800e253a01cc081000f071407f8101000e0c64885800106ce0332003c001038a03fc07c800700da016401f805100e618d401c8067025e27e40a2888903d602ec22e80f300f100e60e280ff01f2001c01c806d00b201d40d2878310aa05340f04073800e03e407f84e901fe01640e2885d00e60a2c03680758172098c00381c502d2016c0cc407380da02e401f800702020714033826302d217cc216406784ba019a02cc00102022ec40368051024602e401f81c500b204140a28085032e089c0414059807e03e407f885d00b101b601f80f9020203fc42e800100e601b41b3807f023e016602c802e80db001c07f806d01f209cc0984073800201b400380f9020203fc0e2807306ce09cc04f407380da000407f8003000e04041b38263113e022c07a406d807e03e408080ff038a01b4097825102ce05140008b6f21d60fe41b38463027d01b612e803f038a019e12f862b031100fe01c80f9020203fc0e2918302d605fc83d803f00ce18ac09780e5022609ac08a807f0189019e080817f01f2460c131403f838a001c07f816b020205fc07c918310ba016c4338263025e089408a81e0807300e442e80f901fe050c0338137115a00fc03981010d4a0184001806c807303fc033831702020b5405e8038807f0c5c0a180f901fe07143c18321109e17cc38180e2800f001c07f80f900ee048c080803f05be05d43c1885d115a01b683d800108ba08dc044400780ea01dc16f812305ca03e408080ff038a21740c5800101521a9401786690cc611744568137015a0d640a081451112071c03680070106002c1158f4880eb03e407f8077023e1e0c16f82d9007e040411f87a700e901461be811700a101de01f824280b322b422e405181f203fc42e805f18d622b40ab403f800200fc07f8003020226f401188a6807f01dc060805101f203fc09b81c5007e028c8a78101137a0164044812f04c501de02880ff000603e40e2885d063205ec2df825d00ee22bc08240778f06239202cc181042215ea028c141020203fc4de8003038a2174011887e800f115c5d880068067165c019404788960162021c597019d00ce2d2867f133500b65ad81fd0271009e0fd80990de1007e0f2837c803b18d4877801d05c205b200ac1bb037e237a009c001005a007c02180150026009c019807702b2198c31a866910660444023813b00a22b9c0ae8fcf015d014600f82dd0059011e01380770cce00cc016801f008e014416d809b0112224c0e1409b80a2015403b4051804e01dc33180150c6a007c0168159106619a408880470106199c0198043002201440ff820303961c0407f810306360cbc2b485a11c7e08a2028c02d003e00cc16c8047001e014203bc09b00590146863889302e5009e016801f05aa009c023802d0046007c0018237011214dc4e44027808e00b404180230c6a010c00f800f0066000c11b889f014230f404481ff081a186c20784391272009c0928527046100ce08d802d817e01441198033000200b400f804700fe0b0c15e8077201e0a0203bc00f00ee255c2cf839a817f00cc000802d003e02fc449837d201e2eba05fc051046600040168077808e03d2028c033000200b400f81c904a500ce000802d003e011c009800f017e014403f82bb00ee431c105821d006501de023805100fe01dc000802d0186034e0a580888187011c05f805100fe01dc016801f0466000400a81ff110a0a7c06180ff0635030e4af87ef139102fe03b8001005a007c023800f1fbe02fc09081a8817f00540fc801f1fbe0004023807f06fa010c03b802d017e08cc3ff88ef059e339a05fc001008e00b40194077805a007c00a811500ee418c16085e30d7e22144214077805a210c00f80470086004c03f82bb00ee198c33481b71fca02be0b8826280ef011c03f802d003e0054007814d12ae08242d285970d0e193406c4051805a210a019c5bf058900b611d82430bb600cc308802c8067010c00780110026005400f823b048606bc2ed800319a6014413180ff00661694312862901860c6c03b85670ad6053c80a85f480ef00cc02182430006020c314804708ca060a019c043001e00440098015003e08ec12181af0bb6000c669805104c603fc44b803306363e04061403383e20054009800f024e) (ReplayFast.packedGroup 6 0x8da008c0110002000c6358a150f6a11941fa400d80060c12005c0030ce2001400680b721d6007400581ff002a214a005c01b001a43ac7cd801f0016005a006c8a700060034231801b0de609e400c801f80160f6a00cd0771f36017c09686b90031003600d86f3001a229c005876f04f1003600d800b00190076378801b821a021c00185db045d0066009886d0042063a00bc1c30011001e2bd8006802b2174019401190ba00ea003c3d70011000e0008009000218dc002897f0006034433381c28007000c00380050485001e00086350c6e0014039807f16be001a007c5c7000a00044bf400d8ffe0f54004400b800a00040134009801e00d4002800f0112004442e80091f6e40240d580b3048a093c005889f002e084a005c003001d0026044800f0022217402a80090042006c096886501ba0b3c57b800a8013022400780550022217400c80090e8a003400a890f0512029a00acf9b00290026007800913f10066001802d087e193402a885d13da2afc5608019155227e489880130dde436c4c390d315e22ac200cc2ab059a3e6c0068abb002b282c02c82011109003e147800f1365004600281d88017002c006400fa1c2003c0e682df120a0c4c3278f9d048a114c59a400fa19e073423d864f08a60b7c482831312461ce40e4885d05a61aac4bc800f151a06f452e857f101e1ac45428a8b227a299a007c50b10b62a1a004c0130259001e0968005800a005401140058012001c00880230002002442e8005004a003c21380190126097c05280a31f3a00c4015813b142a17941be8489110900660128011001e10bc004885d003a05e40148001003e4312008c00104c20062007c00910ba003c01b819b20b6212a007c0230c6a0024325802f001e00440528b1a806f008c31a80090c9600bc55181590002008c1b4863510ba009433481510012192c017800500062df4107825f00f607a4033855b1f3a054c42e8177115a00dc24a8089007a0e9460a8c40806f03242ad800b01120e940768c40804b0004012826100720022018c0b50036192c022843c80330094004802300620814002866902b218d412e8f9d06122df421f80030c96217416381ad05b200fc2b180190016248c3e48083071a0d2406a403184ba3e74004831700460094334864b003a001409d81b305b21c3c0704025800a0b640118005001200940188c59027500c60048023004a0714325800321de088c38790c5012100a6003804903a10096047804d12710076004811300a100260118001004a00dc01181590002001400180290f4600c41b4813b001e00246dc874905b6014a004c0050046000c00082c7003a002400f8d730b1a1434037401f8046001409d863502b2000442e801f18d500c601480050046000c11b8001058e007642e80030096007455a80ef14e2011c3e6402980520b940024029806e00a40118669000a198c000813b05be07a431a815910ba000c26d90cb036a221421285e513b60102014c00505be008c334866303d210fc31a81590002217400180431a3200a468590cb0276003c0088659049610f414d81b303ce3e74031831b048a00c402780f71669010e01186690cc607a401b81ef0086001416f81590002008c00190cb2056425421280d7101207cc0b9404380462174442800505b20b7c331866902b20004001819b033a109422e856702e6057c553812a806f0004862800505ca0b7c352856b01ce0004163809d0645008e00282e501520b7c0024015800200a2002c001002a0014011811d02b221748628369001e043c01b8061146e0cdc02b403782b220b48a98057040e1c2c1314015800a04cc18e8280800b01940348005113e000401a866908ba00dc02180150119010e0ac8635032a1c8c0008025006a01ec16e8f9b0e5607ac02d80b10536336c7f2831a802b019400289230a1a1eda002c001004a0b1c0218035000a020c0348001006e117400a805d01d604d2002c0690cd2000401b863502b2010c42e888d000a0442034c02d00cb000c03e40438002114c0018453087e00b2020c0830112076c08c8e1c805b217400086350c6e00d40328029010600b486280430112112c61e804100b9010e49c81e50c6500b60328001005213fc01a86370c6a2174016889f092e034c49c8f9d0c662c8c802813d03ca3634352804280c70c24031832e805b019400080290c96020c1638035005a08dc00a40658c6e00044bf80350002019409688a7046e001c044827721a60914119821280cb01fc32685df0121018e12790f51f3a1174335405d883601c416387cd11da27ec0e090c90dfa278c02e83170071017639f807111da07042be88110fd21e0486486f9162a21e44b381b90f8603a404a8165082e032c0328063068901061848039026900560448a0713da02dc8698901118500164e486f7010601c401a89d9138e001400a82eb219100a6001845d0c3601042e38369002246ec02e90c50b8e1f44012902b21961e8c04180350052071412b85f31692002406f82e680532c5c2b3806900522c9a02ed0c50fa2009481590cb0f4600d416380890c9a09dc122825d049e1ef458b81928083009401a845d0c36196c11b80890c9a42740448d1504ca020c61e81090082285c0638a4f00ba367a020c08905f6022413090f508063c1c7738e4f00823bca02ec10900ba)) (q (ReplayFast.packedGroup 1 0x400281af025a090c11d8007002617fc02f837d18b20d3400885a8801300040018017055e000c23280150011005e00080050486000c29e4015801e) (ReplayFast.packedGroup 0 0x1200040058003000a06bc453894c8003003c00680090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26779 : (runProg 6 (evenMask 217) (s26779,get4 s26779 0) p26779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h48 h68 h72 h76 h82 h86 h88 h90 h102 h108 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z962,Z5271,Z962,Z962⟩,⟨Z1925,Z6256,Z1925,Z1925⟩,⟨Z2683,Z7117,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4316 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1189 24),(R (R (R Z5541 u26 26) u90 90) u126 126),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2115,Z6556,Z2115,Z2115⟩,⟨(R u113 Z2952 113),(R Z7338 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4802 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1495,(R (R Z5801 u102 102) u126 126),Z1495,Z1495⟩,⟨(R u48 Z2243 48),(R Z6735 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3162 127),Z7711,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z717,(R (R Z5110 u26 26) u90 90),Z717,Z717⟩,⟨Z1788,Z6068,Z1788,Z1788⟩,⟨(R u49 Z2509 49),(R Z6862 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z5301,Z979,Z979⟩,⟨Z1990,Z6312,Z1990,Z1990⟩,⟨(R u49 Z2713 49),Z7144,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4416 u26 26) u90 90),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1282 u90 90),(R (R (R Z5571 u26 26) u90 90) u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2142,Z6608,Z2142,Z2142⟩,⟨(R Z3012 u126 126),Z7430,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5868 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2327,(R (R Z6755 u68 68) u82 82),Z2327,Z2327⟩,⟨(R u127 Z3252 127),Z7741,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z746 79),Z5166,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1819,(R Z6104 u82 82),Z1819,Z1819⟩,⟨(R u113 Z2532 113),(R Z6896 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1021 u68 68) u88 88),Z5457,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u48 Z2032 48),Z6420,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u63 Z2821 63),(R Z7185 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z366,(R Z4616 u102 102),Z366,Z366⟩,⟨Z1390,(R Z5716 u126 126),Z1390,Z1390⟩,⟨Z2162,Z6658,Z2162,Z2162⟩,⟨(R u127 Z3061 127),Z7645,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4866 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5980 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2351 48),(R (R Z6788 u68 68) u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3268 63),Z7767,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5221 u126 126),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1835,Z6166,Z1835,Z1835⟩,⟨(R u113 Z2569 113),Z6982,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3596⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4016 u72 72) u102 102),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R Z5515 u26 26) u90 90),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),Z6500,(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u118 Z2886 118),(R Z7254 u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4757 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1438,Z5766,Z1438,Z1438⟩,⟨(R Z2188 u108 108),Z6708,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3106,Z7682,Z3106,Z3106⟩⟩,⟨⟨Z694,Z5058,Z694,Z694⟩,⟨Z1737,(R Z6018 u68 68),Z1737,Z1737⟩,⟨Z2381,(R Z6838 u68 68),Z2381,Z2381⟩,⟨Z3351,(R Z7823 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5246 u126 126),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1871,(R Z6206 u82 82),Z1871,Z1871⟩,⟨(R u113 Z2634 113),Z7016,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,(R Z5277 u102 102),Z966,Z966⟩,⟨Z1931,Z6270,Z1931,Z1931⟩,⟨Z2689,Z7121,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4376 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1199 24),(R (R Z5545 u26 26) u90 90),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2125,Z6568,Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z7346,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,(R Z4807 u72 72),Z512,Z512⟩,⟨Z1500,(R (R Z5810 u102 102) u126 126),Z1500,Z1500⟩,⟨(R u48 Z2253 48),(R Z6740 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3166 127),Z7717,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z721,(R Z5139 u102 102),Z721,Z721⟩,⟨Z1798,Z6076,Z1798,Z1798⟩,⟨(R u49 Z2515 49),(R Z6868 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z983 24),(R (R Z5419 u26 26) u90 90),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2006,Z6326,Z2006,Z2006⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7158 u108 108),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z302 15),Z4496,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1287,Z5598,Z1287,Z1287⟩,⟨Z2146,Z6616,Z2146,Z2146⟩,⟨(R (R Z3016 u90 90) u126 126),Z7454,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4842 u72 72),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5954 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2331,(R (R (R Z6759 u68 68) u82 82) u108 108),Z2331,Z2331⟩,⟨(R u127 Z3256 127),(R Z7749 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5178,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1823,Z6128,Z1823,Z1823⟩,⟨(R u113 Z2536 113),(R Z6907 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3878,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1044 u22 22),(R Z5464 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u48 Z2039 48),Z6440,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z2837 127),(R Z7235 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z4652,Z406,Z406⟩,⟨Z1399,(R Z5722 u102 102),Z1399,Z1399⟩,⟨Z2170,Z6670,Z2170,Z2170⟩,⟨Z3071,Z7649,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4871 u72 72) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5992 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2356,(R Z6819 u68 68),Z2356,Z2356⟩,⟨(R u127 Z3295 127),Z7779,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5225 u26 26) u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1839,(R Z6174 u82 82),Z1839,Z1839⟩,⟨(R u113 Z2575 113),Z6991,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3618⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4136 u26 26) u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1142,(R (R (R Z5523 u26 26) u90 90) u102 102),Z1142,Z1142⟩,⟨Z2084,Z6522,Z2084,Z2084⟩,⟨(R u118 Z2899 118),(R Z7262 u82 82),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z455,(R Z4771 u72 72),Z455,Z455⟩,⟨Z1447,(R Z5773 u126 126),Z1447,Z1447⟩,⟨Z2198,(R Z6720 u68 68),Z2198,Z2198⟩,⟨Z3115,Z7691,Z3115,Z3115⟩⟩,⟨⟨Z703,Z5063,Z703,Z703⟩,⟨(R Z1761 u102 102),Z6030,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2399 u102 102) u126 126),(R (R Z6843 u68 68) u108 108),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3372,Z7829,Z3372,Z3372⟩⟩,⟨⟨Z938,Z5255,Z938,Z938⟩,⟨Z1880,(R (R Z6216 u82 82) u108 108),Z1880,Z1880⟩,⟨Z2647,(R Z7022 u108 108),Z2647,Z2647⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z971 24),(R Z5282 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1939,Z6278,Z1939,Z1939⟩,⟨Z2693,Z7125,Z2693,Z2693⟩⟩,⟨⟨Z249,(R (R Z4392 u26 26) u90 90),Z249,Z249⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R (R Z5554 u26 26) u90 90) u102 102),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2134,(R Z6582 u108 108),Z2134,Z2134⟩,⟨Z2977,(R Z7357 u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1516,Z5825,Z1516,Z1516⟩,⟨Z2295,(R Z6745 u68 68),Z2295,Z2295⟩,⟨Z3200,(R Z7724 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z732 15),Z5152,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R Z6084 u108 108),Z1808,Z1808⟩,⟨(R u49 Z2524 49),(R (R Z6875 u68 68) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z987 24),(R (R Z5423 u26 26) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2015,Z6336,Z2015,Z2015⟩,⟨(R u113 Z2744 113),(R Z7164 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4564,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,Z5653,Z1369,Z1369⟩,⟨Z2150,Z6628,Z2150,Z2150⟩,⟨(R u63 Z3025 63),(R Z7613 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4853 u72 72),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u24 Z1617 24),(R Z5960 u68 68),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2342,(R Z6767 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3260 127),(R Z7754 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5208 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1827,Z6140,Z1827,Z1827⟩,⟨Z2541,(R Z6914 u82 82),Z2541,Z2541⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1052 86),(R Z5478 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u48 Z2045 48),(R Z6473 u108 108),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 Z2847 127),(R (R Z7243 u82 82) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4688,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5740,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2180,(R Z6678 u108 108),Z2180,Z2180⟩,⟨Z3086,(R Z7668 u108 108),Z3086,Z3086⟩⟩,⟨⟨Z669,(R Z4880 u72 72),Z669,Z669⟩,⟨Z1712,(R Z6002 u68 68),Z1712,Z1712⟩,⟨(R u48 Z2360 48),(R Z6826 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3317,Z7795,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5229 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1850,(R Z6186 u82 82),Z1850,Z1850⟩,⟨(R u49 Z2598 49),Z6997,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3633⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4197 u26 26) u90 90),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1174,(R (R Z5532 u26 26) u90 90),Z1174,Z1174⟩,⟨Z2096,Z6536,Z2096,Z2096⟩,⟨(R u49 Z2921 49),(R Z7274 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4775 u72 72) u102 102),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1471,(R Z5789 u102 102),Z1471,Z1471⟩,⟨(R Z2214 u47 47),(R Z6724 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3121 u108 108),Z7696,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z708,(R (R Z5088 u26 26) u90 90),Z708,Z708⟩,⟨Z1770,Z6038,Z1770,Z1770⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6850 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,Z7839,Z3378,Z3378⟩⟩,⟨⟨Z948,Z5261,Z948,Z948⟩,⟨Z1897,(R Z6230 u82 82),Z1897,Z1897⟩,⟨Z2671,(R Z7030 u108 108),Z2671,Z2671⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z975 24),Z5292,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1950 u54 54),Z6290,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2697,Z7133,Z2697,Z2697⟩⟩,⟨⟨Z260,(R (R Z4404 u26 26) u90 90),Z260,Z260⟩,⟨Z1248,(R (R (R Z5565 u26 26) u90 90) u126 126),Z1248,Z1248⟩,⟨Z2138,Z6592,Z2138,Z2138⟩,⟨(R Z2989 u26 26),Z7380,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4818 u26 26) u72 72) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1540 86),Z5845,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2312,(R (R Z6751 u68 68) u82 82),Z2312,Z2312⟩,⟨(R u127 Z3248 127),Z7731,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5159 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,Z6092,Z1814,Z1814⟩,⟨(R u113 Z2528 113),(R Z6882 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,(R (R Z5429 u26 26) u90 90),Z1005,Z1005⟩,⟨Z2027,Z6410,Z2027,Z2027⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u126 126),(R Z7176 u82 82),(R (R u118 (R Z2800 u102 102) 118) u126 126),(R (R u118 (R Z2800 u102 102) 118) u126 126)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4596 u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1376,Z5710,Z1376,Z1376⟩,⟨Z2154,Z6640,Z2154,Z2154⟩,⟨(R u127 Z3050 127),(R Z7638 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4860 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1653 u88 88),(R Z5968 u68 68),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2347,(R Z6776 u68 68),Z2347,Z2347⟩,⟨Z3264,(R Z7760 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z760 15),(R Z5213 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1831,(R Z6152 u108 108),Z1831,Z1831⟩,⟨(R u49 Z2549 49),Z6975,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3984 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,Z5506,Z1063,Z1063⟩,⟨Z2062,Z6490,Z2062,Z2062⟩,⟨Z2855,(R Z7249 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),(R Z4728 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1428 76),(R Z5754 u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2184 u108 108),Z6690,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3094,Z7677,Z3094,Z3094⟩⟩,⟨⟨Z689,(R Z4891 u72 72),Z689,Z689⟩,⟨Z1733,(R (R Z6010 u68 68) u108 108),Z1733,Z1733⟩,⟨(R u48 Z2364 48),(R Z6832 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,(R Z7808 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5234 u26 26) u90 90) u126 126),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1867 u68 68),(R Z6196 u82 82),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2623 113),Z7009,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4209,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),(R (R Z5536 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2108,Z6544,Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R (R Z7284 u82 82) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4781 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1490,(R Z5796 u102 102),Z1490,Z1490⟩,⟨(R Z2237 u108 108),(R Z6730 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3126 63),Z7702,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z713,(R (R Z5105 u26 26) u90 90),Z713,Z713⟩,⟨Z1783,Z6052,Z1783,Z1783⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6855 u68 68),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,Z3413⟩,⟨⟨Z952,Z5266,Z952,Z952⟩,⟨(R Z1919 u102 102),Z6244,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2679,(R Z7052 u82 82),Z2679,Z2679⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z963,Z5274,Z963,Z963⟩,⟨Z1926,Z6260,Z1926,Z1926⟩,⟨Z2684,Z7118,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z232 65),Z4360,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1190 24),(R (R (R Z5542 u26 26) u90 90) u102 102),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2116,Z6558,Z2116,Z2116⟩,⟨(R u113 Z2953 113),Z7339,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4803 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1496,(R Z5802 u102 102),Z1496,Z1496⟩,⟨(R u48 Z2247 48),(R Z6736 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3163 127),(R Z7713 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z718,(R (R Z5113 u26 26) u90 90),Z718,Z718⟩,⟨Z1789,Z6070,Z1789,Z1789⟩,⟨(R u49 Z2510 49),(R (R Z6864 u68 68) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,(R Z5311 u126 126),Z980,Z980⟩,⟨(R Z2001 u47 47),Z6316,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u49 Z2719 49),Z7151,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4420 u26 26) u90 90) u126 126),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1283 u90 90),(R (R Z5579 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2143,(R Z6610 u108 108),Z2143,Z2143⟩,⟨(R (R Z3013 u90 90) u126 126),Z7437,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5886 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2328,(R (R Z6756 u68 68) u82 82),Z2328,Z2328⟩,⟨(R u127 Z3253 127),(R Z7743 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5170,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1820,Z6106,Z1820,Z1820⟩,⟨(R u113 Z2533 113),Z6897,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z5458,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R u48 Z2035 48),(R Z6430 u108 108),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u63 Z2824 63),(R Z7195 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4620 u102 102) u126 126),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1392,(R Z5717 u102 102),Z1392,Z1392⟩,⟨Z2167,Z6660,Z2167,Z2167⟩,⟨(R u127 Z3062 127),Z7646,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4868 u72 72) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5982 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2352 48),(R Z6792 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7769,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z5222 u26 26) u90 90),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1836,Z6168,Z1836,Z1836⟩,⟨(R u113 Z2570 113),Z6985,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3613⟩⟩,⟨⟨⟨Z148,(R Z4040 u72 72),Z148,Z148⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R (R Z5520 u26 26) u90 90) u126 126),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z6514 u108 108),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R u118 Z2888 118),(R Z7256 u82 82),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4759 u72 72) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1439 76),Z5768,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2189,(R Z6713 u68 68),Z2189,Z2189⟩,⟨Z3108,Z7688,Z3108,Z3108⟩⟩,⟨⟨Z695,(R (R Z5059 u26 26) u90 90),Z695,Z695⟩,⟨Z1753,(R Z6020 u68 68),Z1753,Z1753⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),(R Z6839 u68 68),(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,⟨Z3352,(R Z7824 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z917,Z5247,Z917,Z917⟩,⟨Z1873,(R Z6210 u82 82),Z1873,Z1873⟩,⟨(R u113 Z2635 113),(R Z7017 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z967,(R Z5278 u102 102),Z967,Z967⟩,⟨Z1933,Z6272,Z1933,Z1933⟩,⟨Z2690,Z7122,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4378 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1200 24),(R (R Z5548 u26 26) u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2130,Z6572,Z2130,Z2130⟩,⟨Z2961,Z7350,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z525 15),(R Z4810 u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1503,(R (R Z5816 u102 102) u126 126),Z1503,Z1503⟩,⟨(R u48 Z2254 48),(R Z6741 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3175 u126 126),(R Z7718 u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z722,(R Z5147 u126 126),Z722,Z722⟩,⟨Z1799,Z6078,Z1799,Z1799⟩,⟨(R u49 Z2516 49),(R (R Z6869 u68 68) u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,(R (R Z5420 u26 26) u90 90),Z984,Z984⟩,⟨Z2007,Z6328,Z2007,Z2007⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7159,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z4508,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R Z5599 u102 102),Z1341,Z1341⟩,⟨Z2147,Z6618,Z2147,Z2147⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z7469 u108 108),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4849 u72 72),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5956 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2339,(R (R Z6760 u68 68) u82 82),Z2339,Z2339⟩,⟨(R u127 Z3257 127),Z7750,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5182 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1824,Z6130,Z1824,Z1824⟩,⟨(R u113 Z2537 113),(R Z6909 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3546⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨(R Z1046 u22 22),Z5470,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u48 Z2041 48),Z6446,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 Z2840 127),(R Z7237 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4664,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1401,(R Z5723 u102 102),Z1401,Z1401⟩,⟨Z2171,Z6672,Z2171,Z2171⟩,⟨Z3082,Z7651,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4873 u72 72) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5994 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2357,(R Z6822 u68 68),Z2357,Z2357⟩,⟨(R u127 Z3297 127),Z7784,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5226 u26 26) u90 90) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1844,(R Z6176 u82 82),Z1844,Z1844⟩,⟨Z2594,Z6993,Z2594,Z2594⟩,Z3619⟩⟩,⟨⟨⟨Z164,(R Z4156 u102 102),Z164,Z164⟩,⟨Z1155,(R (R Z5525 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2086,Z6524,Z2086,Z2086⟩,⟨(R Z2910 u88 88),(R Z7265 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z459,(R Z4772 u72 72),Z459,Z459⟩,⟨Z1452,Z5777,Z1452,Z1452⟩,⟨Z2203,(R Z6721 u68 68),Z2203,Z2203⟩,⟨(R Z3118 u108 108),(R Z7692 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z704,Z5070,Z704,Z704⟩,⟨Z1762,Z6032,Z1762,Z1762⟩,⟨(R (R (R Z2400 u102 102) u112 112) u126 126),(R Z6844 u68 68),(R (R (R Z2400 u102 102) u112 112) u126 126),(R (R (R Z2400 u102 102) u112 112) u126 126)⟩,⟨Z3373,Z7831,Z3373,Z3373⟩⟩,⟨⟨Z939,Z5256,Z939,Z939⟩,⟨Z1885,(R Z6220 u82 82),Z1885,Z1885⟩,⟨Z2661,Z7023,Z2661,Z2661⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,(R Z5283 u102 102),Z972,Z972⟩,⟨Z1942,Z6280,Z1942,Z1942⟩,⟨Z2694,Z7127,Z2694,Z2694⟩⟩,⟨⟨Z251,(R (R Z4395 u26 26) u90 90),Z251,Z251⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R (R Z5556 u26 26) u90 90) u102 102),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2135,(R Z6584 u108 108),Z2135,Z2135⟩,⟨Z2982,(R Z7365 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4815 u26 26) u72 72) u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u86 Z1528 86),Z5826,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2300,(R Z6747 u68 68),Z2300,Z2300⟩,⟨(R Z3201 u54 54),(R Z7726 u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z735 15),Z5155,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,Z6086,Z1809,Z1809⟩,⟨(R u113 Z2525 113),(R (R Z6877 u68 68) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3849,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z988 24),(R (R Z5424 u26 26) u90 90),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2016,Z6338,Z2016,Z2016⟩,⟨(R u113 Z2745 113),(R Z7166 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4588 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,(R Z5654 u102 102),Z1370,Z1370⟩,⟨Z2151,Z6632,Z2151,Z2151⟩,⟨(R u63 Z3037 63),Z7614,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,(R Z4856 u72 72),Z618,Z618⟩,⟨Z1629,(R (R Z5962 u68 68) u82 82),Z1629,Z1629⟩,⟨Z2343,(R Z6768 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3261 127),Z7755,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5210,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1828,Z6146,Z1828,Z1828⟩,⟨(R u49 Z2543 49),Z6922,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1053 86),Z5491,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u48 Z2047 48),(R Z6474 u108 108),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u127 Z2849 127),(R Z7244 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4692 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1425,Z5741,Z1425,Z1425⟩,⟨Z2181,(R Z6680 u108 108),Z2181,Z2181⟩,⟨Z3087,Z7670,Z3087,Z3087⟩⟩,⟨⟨Z671,(R Z4881 u72 72),Z671,Z671⟩,⟨Z1723,(R Z6004 u68 68),Z1723,Z1723⟩,⟨(R u48 Z2361 48),(R Z6828 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3318,(R Z7798 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5230 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1856,(R Z6190 u82 82),Z1856,Z1856⟩,⟨(R u49 Z2610 49),Z6998,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3637⟩⟩,⟨⟨⟨Z194,(R (R Z4198 u26 26) u90 90),Z194,Z194⟩,⟨(R Z1176 u88 88),(R (R (R Z5533 u26 26) u90 90) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2104,Z6538,Z2104,Z2104⟩,⟨(R u49 Z2926 49),(R Z7275 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4776 u72 72),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1478,(R Z5790 u102 102),Z1478,Z1478⟩,⟨Z2229,(R (R Z6726 u68 68) u108 108),Z2229,Z2229⟩,⟨(R Z3122 u108 108),Z7698,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z709,Z5091,Z709,Z709⟩,⟨Z1773,Z6040,Z1773,Z1773⟩,⟨(R u48 Z2465 48),(R (R Z6851 u68 68) u108 108),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3380,(R Z7843 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z949,Z5262,Z949,Z949⟩,⟨Z1912,(R Z6232 u82 82),Z1912,Z1912⟩,⟨Z2672,Z7031,Z2672,Z2672⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z976 24),Z5293,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1977,Z6292,Z1977,Z1977⟩,⟨Z2698,Z7136,Z2698,Z2698⟩⟩,⟨⟨Z262,(R (R Z4410 u26 26) u90 90),Z262,Z262⟩,⟨(R Z1259 u26 26),(R (R Z5566 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2139,Z6598,Z2139,Z2139⟩,⟨(R Z2990 u26 26),Z7392,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4819 u26 26) u72 72) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5852 u126 126),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R Z2318 u47 47),(R (R Z6752 u68 68) u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3249 127),Z7734,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5160 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,Z6098,Z1815,Z1815⟩,⟨(R u113 Z2529 113),(R Z6884 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z5430 u26 26) u90 90) u126 126),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2028,Z6412,Z2028,Z2028⟩,⟨Z2806,(R Z7177 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u24 Z359 24),(R Z4597 u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1382,Z5711,Z1382,Z1382⟩,⟨Z2155,Z6644,Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z7639,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4861 u72 72),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1654 u88 88),(R Z5970 u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2348,(R Z6778 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3265 63),(R Z7762 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z761 15),Z5215,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1832,Z6156,Z1832,Z1832⟩,⟨(R u49 Z2550 49),(R Z6977 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3992 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1075,(R (R Z5510 u26 26) u90 90),Z1075,Z1075⟩,⟨(R (R Z2077 u102 102) u112 112),Z6492,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2859,(R Z7250 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),(R Z4732 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1429,(R Z5756 u102 102),Z1429,Z1429⟩,⟨(R Z2185 u108 108),Z6692,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3096,(R Z7678 u108 108),Z3096,Z3096⟩⟩,⟨⟨Z690,(R Z4892 u72 72),Z690,Z690⟩,⟨Z1734,(R (R Z6012 u68 68) u108 108),Z1734,Z1734⟩,⟨Z2365,(R (R Z6834 u68 68) u108 108),Z2365,Z2365⟩,⟨Z3326,Z7812,Z3326,Z3326⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5235,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6198 u82 82),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2624 113),(R Z7011 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4220 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,(R (R Z5537 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2109,Z6546,Z2109,Z2109⟩,⟨(R u113 Z2943 113),(R Z7287 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4782 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1491,(R Z5797 u102 102),Z1491,Z1491⟩,⟨(R Z2238 u108 108),(R (R Z6731 u68 68) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3127 63),Z7705,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z714,(R (R (R Z5106 u26 26) u90 90) u102 102),Z714,Z714⟩,⟨Z1785,Z6058,Z1785,Z1785⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6856 u68 68),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3417⟩,⟨⟨Z953,(R Z5267 u126 126),Z953,Z953⟩,⟨(R Z1920 u102 102),Z6246,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2680,Z7067,Z2680,Z2680⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z964,Z5275,Z964,Z964⟩,⟨Z1928,Z6262,Z1928,Z1928⟩,⟨Z2687,Z7119,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z233 65),Z4364,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1191 24),(R (R Z5543 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2119,Z6560,Z2119,Z2119⟩,⟨(R u113 Z2955 113),Z7340,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z503,(R (R Z4804 u72 72) u102 102),Z503,Z503⟩,⟨Z1497,(R Z5805 u102 102),Z1497,Z1497⟩,⟨(R u48 Z2248 48),(R Z6737 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3164 127),Z7714,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,(R (R (R Z5114 u26 26) u90 90) u126 126),Z719,Z719⟩,⟨Z1796,Z6072,Z1796,Z1796⟩,⟨(R u49 Z2511 49),(R Z6865 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z981 24),(R Z5312 u126 126),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2002 u47 47),Z6320,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7153 u108 108),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4480 u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1285 u90 90),(R (R Z5584 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2144,(R Z6612 u108 108),Z2144,Z2144⟩,⟨(R (R Z3014 u90 90) u126 126),Z7446,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u76 Z603 76),(R (R (R (R Z4825 u26 26) u72 72) u90 90) u126 126),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5914,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2329,(R (R Z6757 u68 68) u82 82),Z2329,Z2329⟩,⟨(R u127 Z3254 127),Z7744,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5173,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,Z6110,Z1821,Z1821⟩,⟨(R u113 Z2534 113),Z6900,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5461,Z1023,Z1023⟩,⟨Z2037,Z6436,Z2037,Z2037⟩,⟨(R u63 Z2826 63),(R Z7231 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z372 24),Z4644,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1393,(R Z5718 u102 102),Z1393,Z1393⟩,⟨Z2168,Z6662,Z2168,Z2168⟩,⟨(R u127 Z3063 127),(R Z7647 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4869 u72 72) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5986 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2353,(R (R Z6813 u68 68) u108 108),Z2353,Z2353⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7777 u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5223 u26 26) u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1837,(R Z6170 u82 82),Z1837,Z1837⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6987 u108 108),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3614⟩⟩,⟨⟨⟨Z154,(R Z4044 u72 72),Z154,Z154⟩,⟨Z1129,(R (R Z5521 u26 26) u90 90),Z1129,Z1129⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),Z6518,(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u118 Z2896 118),(R Z7258 u82 82),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4769 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1440 76),Z5769,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2191,(R (R Z6714 u68 68) u82 82),Z2191,Z2191⟩,⟨Z3110,Z7689,Z3110,Z3110⟩⟩,⟨⟨Z697,Z5060,Z697,Z697⟩,⟨(R Z1759 u102 102),(R Z6026 u68 68),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6840 u68 68),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3357,(R Z7826 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z922,Z5248,Z922,Z922⟩,⟨Z1874,(R Z6212 u82 82),Z1874,Z1874⟩,⟨(R u113 Z2636 113),Z7018,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z5279 u102 102),Z969,Z969⟩,⟨Z1935,(R Z6274 u108 108),Z1935,Z1935⟩,⟨Z2691,(R Z7123 u108 108),Z2691,Z2691⟩⟩,⟨⟨Z244,(R (R Z4380 u26 26) u90 90),Z244,Z244⟩,⟨(R u24 Z1201 24),(R (R (R Z5550 u26 26) u90 90) u126 126),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2131,Z6574,Z2131,Z2131⟩,⟨Z2965,Z7354,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z530 15),(R Z4811 u72 72),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1504,Z5817,Z1504,Z1504⟩,⟨(R u48 Z2259 48),(R (R Z6743 u68 68) u108 108),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3196,Z7722,Z3196,Z3196⟩⟩,⟨⟨Z723,(R Z5148 u102 102),Z723,Z723⟩,⟨Z1800,Z6080,Z1800,Z1800⟩,⟨(R u49 Z2517 49),(R Z6871 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z985,(R (R Z5421 u26 26) u90 90),Z985,Z985⟩,⟨Z2009,(R Z6330 u108 108),Z2009,Z2009⟩,⟨(R u113 Z2738 113),Z7162,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4512 u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z5615,Z1343,Z1343⟩,⟨Z2148,Z6620,Z2148,Z2148⟩,⟨(R u63 Z3023 63),Z7485,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z4850 u72 72) u102 102),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5957 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2340,(R (R Z6761 u68 68) u82 82),Z2340,Z2340⟩,⟨(R u127 Z3258 127),Z7751,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5186 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1825,Z6132,Z1825,Z1825⟩,⟨(R u113 Z2538 113),(R Z6910 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1048 u22 22),(R Z5473 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2043,Z6448,Z2043,Z2043⟩,⟨(R u127 Z2841 127),(R Z7238 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4668,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,(R (R Z5724 u102 102) u126 126),Z1403,Z1403⟩,⟨Z2172,(R Z6674 u108 108),Z2172,Z2172⟩,⟨Z3083,(R Z7655 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4875 u72 72) u102 102) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5996 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2358,(R (R Z6824 u68 68) u108 108),Z2358,Z2358⟩,⟨(R u127 Z3299 127),(R Z7787 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5227 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1845,(R Z6182 u82 82),Z1845,Z1845⟩,⟨(R u49 Z2595 49),Z6994,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3620⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4184,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1167,(R (R Z5530 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2087,Z6530,Z2087,Z2087⟩,⟨Z2912,(R Z7268 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4773 u72 72),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1464,Z5781,Z1464,Z1464⟩,⟨Z2204,(R Z6722 u68 68),Z2204,Z2204⟩,⟨Z3119,Z7693,Z3119,Z3119⟩⟩,⟨⟨Z706,Z5071,Z706,Z706⟩,⟨(R Z1763 u102 102),(R Z6034 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6845 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,(R Z7833 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z940,Z5258,Z940,Z940⟩,⟨Z1894,(R Z6222 u82 82),Z1894,Z1894⟩,⟨Z2669,(R Z7027 u108 108),Z2669,Z2669⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z5285,Z973,Z973⟩,⟨(R Z1945 u54 54),Z6282,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2695,Z7131,Z2695,Z2695⟩⟩,⟨⟨Z256,(R (R Z4396 u26 26) u90 90),Z256,Z256⟩,⟨Z1235,(R (R (R Z5557 u26 26) u90 90) u102 102),Z1235,Z1235⟩,⟨Z2136,Z6588,Z2136,Z2136⟩,⟨Z2986,Z7370,Z2986,Z2986⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4816 u26 26) u72 72) u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1529,Z5838,Z1529,Z1529⟩,⟨Z2303,(R (R Z6748 u68 68) u82 82),Z2303,Z2303⟩,⟨(R Z3203 u54 54),Z7727,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z736 15),(R Z5156 u126 126),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1812,Z6088,Z1812,Z1812⟩,⟨(R u113 Z2526 113),(R Z6878 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z989 24),(R (R Z5425 u26 26) u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2024,Z6340,Z2024,Z2024⟩,⟨(R u118 (R u86 Z2783 86) 118),Z7169,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4592 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,(R Z5673 u102 102),Z1371,Z1371⟩,⟨Z2152,(R Z6634 u108 108),Z2152,Z2152⟩,⟨(R u127 Z3045 127),Z7633,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4857 u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1644,(R (R Z5964 u68 68) u82 82),Z1644,Z1644⟩,⟨Z2344,(R Z6772 u68 68),Z2344,Z2344⟩,⟨(R u127 Z3262 127),Z7758,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z757 79),Z5211,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1829,Z6148,Z1829,Z1829⟩,⟨(R u49 Z2544 49),Z6925,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1057 86),Z5496,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u48 Z2048 48),(R Z6476 u108 108),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z2850 127),(R Z7245 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4704,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1426 76),Z5750,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2182,(R Z6686 u108 108),Z2182,Z2182⟩,⟨Z3091,Z7672,Z3091,Z3091⟩⟩,⟨⟨Z686,(R Z4886 u72 72),Z686,Z686⟩,⟨Z1725,(R Z6006 u68 68),Z1725,Z1725⟩,⟨(R u48 Z2362 48),(R Z6829 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3320,Z7799,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5232 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1865 u108 108),(R Z6192 u82 82),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2621 113),Z7002,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4199 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),(R (R Z5534 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2105,Z6540,Z2105,Z2105⟩,⟨(R u49 Z2929 49),(R Z7277 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4777 u72 72),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1479,(R Z5791 u102 102),Z1479,Z1479⟩,⟨Z2230,(R Z6727 u68 68),Z2230,Z2230⟩,⟨(R Z3123 u108 108),(R Z7700 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z710,(R (R Z5103 u26 26) u90 90),Z710,Z710⟩,⟨Z1774,Z6042,Z1774,Z1774⟩,⟨(R u48 Z2466 48),(R Z6852 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3395,(R Z7845 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z950,Z5263,Z950,Z950⟩,⟨Z1913,Z6236,Z1913,Z1913⟩,⟨Z2673,Z7033,Z2673,Z2673⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z977 24),Z5296,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1978,Z6300,Z1978,Z1978⟩,⟨Z2699,(R Z7140 u108 108),Z2699,Z2699⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4412 u26 26) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1260 u26 26),(R (R Z5567 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2140,Z6600,Z2140,Z2140⟩,⟨Z2994,Z7394,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,Z5855,Z1553,Z1553⟩,⟨(R Z2319 u47 47),(R (R Z6753 u68 68) u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3250 127),(R Z7736 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5163 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,Z6100,Z1817,Z1817⟩,⟨(R u113 Z2530 113),Z6890,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5454,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2029,Z6414,Z2029,Z2029⟩,⟨(R u63 Z2808 63),(R Z7181 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z360,(R Z4599 u102 102),Z360,Z360⟩,⟨Z1388,Z5714,Z1388,Z1388⟩,⟨Z2156,(R Z6654 u108 108),Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z7640,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4862 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1656 u88 88),(R Z5972 u68 68),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u48 Z2349 48),(R Z6783 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3266 63),Z7763,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5219,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1833,Z6158,Z1833,Z1833⟩,⟨(R u49 Z2551 49),Z6979,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z3994 u26 26) u72 72) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R (R Z5511 u26 26) u90 90),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),Z6494,(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R u24 Z2878 24),(R (R Z7252 u82 82) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4751 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1430 76),(R Z5758 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2186 u108 108),Z6700,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3099,(R Z7679 u108 108),Z3099,Z3099⟩⟩,⟨⟨Z691,(R (R Z4897 u72 72) u126 126),Z691,Z691⟩,⟨Z1735,(R Z6014 u68 68),Z1735,Z1735⟩,⟨Z2366,(R Z6835 u68 68),Z2366,Z2366⟩,⟨Z3327,(R Z7818 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R Z887 u22 22),Z5237,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6200 u82 82),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2632 113),Z7012,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4242,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1187 24),(R (R Z5539 u26 26) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2110,Z6548,Z2110,Z2110⟩,⟨(R u113 Z2946 113),(R Z7289 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z492,(R (R Z4783 u72 72) u126 126),Z492,Z492⟩,⟨Z1492,(R Z5799 u102 102),Z1492,Z1492⟩,⟨(R Z2240 u108 108),(R Z6732 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7707 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z715,(R (R Z5107 u26 26) u90 90),Z715,Z715⟩,⟨Z1786,Z6062,Z1786,Z1786⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6858 u68 68) u108 108),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3418⟩,⟨⟨Z960,(R Z5268 u102 102),Z960,Z960⟩,⟨(R Z1922 u102 102),Z6250,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2681,(R Z7102 u108 108),Z2681,Z2681⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z965,(R Z5276 u126 126),Z965,Z965⟩,⟨Z1929,Z6264,Z1929,Z1929⟩,⟨Z2688,Z7120,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4372 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1192 24),(R (R Z5544 u26 26) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2121,Z6566,Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z7343,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4806 u72 72),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1499,(R Z5809 u102 102),Z1499,Z1499⟩,⟨Z2250,(R Z6739 u68 68),Z2250,Z2250⟩,⟨(R u127 Z3165 127),Z7715,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z720,Z5138,Z720,Z720⟩,⟨Z1797,Z6074,Z1797,Z1797⟩,⟨(R u49 Z2514 49),(R Z6866 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z982 24),(R (R Z5418 u26 26) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2004,Z6324,Z2004,Z2004⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7157,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4484,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1286 u90 90),(R (R (R Z5586 u26 26) u90 90) u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2145,Z6614,Z2145,Z2145⟩,⟨(R Z3015 u90 90),(R Z7448 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4836 u72 72),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5942,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2330,(R (R Z6758 u68 68) u82 82),Z2330,Z2330⟩,⟨(R u127 Z3255 127),Z7745,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5177 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,Z6112,Z1822,Z1822⟩,⟨(R u113 Z2535 113),(R Z6906 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,Z5462,Z1038,Z1038⟩,⟨(R u48 Z2038 48),Z6438,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z2834 127),(R (R Z7233 u82 82) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z375,(R Z4648 u126 126),Z375,Z375⟩,⟨Z1394,(R Z5720 u102 102),Z1394,Z1394⟩,⟨Z2169,Z6664,Z2169,Z2169⟩,⟨Z3068,Z7648,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4870 u72 72) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5990 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2355,(R Z6817 u68 68),Z2355,Z2355⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7778,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5224 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1838,(R Z6172 u82 82),Z1838,Z1838⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6988,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3615⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4048 u72 72) u126 126),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1130 24),(R (R Z5522 u26 26) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2083,Z6520,Z2083,Z2083⟩,⟨(R u118 Z2897 118),(R (R Z7260 u82 82) u108 108),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1442 u90 90),Z5772,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2197,(R Z6719 u68 68),Z2197,Z2197⟩,⟨Z3112,Z7690,Z3112,Z3112⟩⟩,⟨⟨Z702,Z5062,Z702,Z702⟩,⟨(R Z1760 u102 102),(R Z6028 u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R Z2398 u102 102) u112 112) u126 126),(R Z6841 u68 68),(R (R (R Z2398 u102 102) u112 112) u126 126),(R (R (R Z2398 u102 102) u112 112) u126 126)⟩,⟨Z3359,Z7827,Z3359,Z3359⟩⟩,⟨⟨Z935,Z5251,Z935,Z935⟩,⟨Z1879,(R (R Z6214 u82 82) u108 108),Z1879,Z1879⟩,⟨Z2645,Z7019,Z2645,Z2645⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,(R Z5280 u102 102),Z970,Z970⟩,⟨Z1937,(R Z6276 u108 108),Z1937,Z1937⟩,⟨Z2692,Z7124,Z2692,Z2692⟩⟩,⟨⟨Z247,(R (R Z4384 u26 26) u90 90),Z247,Z247⟩,⟨(R u24 Z1202 24),(R (R (R Z5552 u26 26) u90 90) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2133,Z6576,Z2133,Z2133⟩,⟨Z2976,Z7355,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,Z5823,Z1510,Z1510⟩,⟨(R Z2266 u12 12),(R Z6744 u68 68),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3198 u54 54),(R Z7723 u108 108),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z731 15),Z5150,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1801,(R Z6082 u108 108),Z1801,Z1801⟩,⟨(R u49 Z2518 49),(R (R Z6874 u68 68) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R (R (R Z5422 u26 26) u90 90) u102 102),Z986,Z986⟩,⟨Z2010,(R Z6332 u108 108),Z2010,Z2010⟩,⟨(R u113 Z2743 113),(R Z7163 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4556 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,(R Z5623 u102 102),Z1364,Z1364⟩,⟨Z2149,Z6626,Z2149,Z2149⟩,⟨(R u63 Z3024 63),(R Z7592 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4852 u72 72),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1606,(R Z5958 u68 68),Z1606,Z1606⟩,⟨Z2341,(R (R Z6763 u68 68) u82 82),Z2341,Z2341⟩,⟨(R u127 Z3259 127),Z7753,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5192 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1826,Z6138,Z1826,Z1826⟩,⟨(R u113 Z2540 113),(R Z6913 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1051 86),(R Z5474 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u48 Z2044 48),Z6464,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z2846 127),(R Z7241 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4672 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1412,Z5735,Z1412,Z1412⟩,⟨Z2179,(R Z6676 u108 108),Z2179,Z2179⟩,⟨Z3085,(R Z7662 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z660 79),(R Z4877 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6000 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2359 48),(R Z6825 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7788 u108 108),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5228 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1847,(R Z6184 u82 82),Z1847,Z1847⟩,⟨(R u49 Z2597 49),(R Z6996 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3632⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4196,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1168,(R (R (R Z5531 u26 26) u90 90) u126 126),Z1168,Z1168⟩,⟨Z2095,Z6534,Z2095,Z2095⟩,⟨(R u49 Z2920 49),(R (R Z7273 u82 82) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4774 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1465,(R Z5782 u126 126),Z1465,Z1465⟩,⟨(R Z2212 u47 47),(R Z6723 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3120 u108 108),Z7694,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z707,(R Z5072 u126 126),Z707,Z707⟩,⟨Z1765,(R Z6036 u82 82),Z1765,Z1765⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6849 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3376,(R Z7836 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z941,(R Z5259 u102 102),Z941,Z941⟩,⟨Z1896,(R Z6224 u82 82),Z1896,Z1896⟩,⟨Z2670,(R Z7028 u108 108),Z2670,Z2670⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,Z5289,Z974,Z974⟩,⟨(R Z1948 u54 54),Z6284,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2696,(R Z7132 u108 108),Z2696,Z2696⟩⟩,⟨⟨Z258,(R (R Z4400 u26 26) u90 90),Z258,Z258⟩,⟨Z1247,(R (R (R (R Z5558 u26 26) u90 90) u102 102) u126 126),Z1247,Z1247⟩,⟨Z2137,Z6590,Z2137,Z2137⟩,⟨(R Z2987 u26 26),(R Z7378 u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u86 Z1534 86),Z5841,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2304,(R (R Z6749 u68 68) u82 82),Z2304,Z2304⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7729,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5158 u102 102),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1813,Z6090,Z1813,Z1813⟩,⟨(R u113 Z2527 113),(R Z6880 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,(R (R Z5428 u26 26) u90 90),Z990,Z990⟩,⟨Z2025,Z6348,Z2025,Z2025⟩,⟨(R u118 (R u86 Z2792 86) 118),Z7171,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4593 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,(R Z5708 u102 102),Z1375,Z1375⟩,⟨Z2153,(R Z6636 u108 108),Z2153,Z2153⟩,⟨(R u127 Z3049 127),Z7635,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4859 u72 72) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1645,(R Z5966 u68 68),Z1645,Z1645⟩,⟨Z2345,(R (R Z6774 u68 68) u108 108),Z2345,Z2345⟩,⟨(R u127 Z3263 127),(R Z7759 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z758,Z5212,Z758,Z758⟩,⟨Z1830,(R Z6150 u108 108),Z1830,Z1830⟩,⟨(R u49 Z2545 49),Z6939,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3982 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),Z5497,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u48 Z2050 48),Z6482,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z2852 127),(R Z7248 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4708 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1427,(R Z5753 u102 102),Z1427,Z1427⟩,⟨(R Z2183 u108 108),(R Z6688 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3092,(R Z7673 u108 108),Z3092,Z3092⟩⟩,⟨⟨Z688,(R Z4889 u72 72),Z688,Z688⟩,⟨Z1729,(R Z6008 u68 68),Z1729,Z1729⟩,⟨(R u48 Z2363 48),(R Z6830 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,Z7800,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5233 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6194 u82 82),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2622 113),Z7005,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4200 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),(R (R Z5535 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2107,Z6541,Z2107,Z2107⟩,⟨(R u49 Z2932 49),(R (R Z7283 u82 82) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4778 u72 72),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1480,(R Z5793 u102 102),Z1480,Z1480⟩,⟨(R Z2236 u108 108),(R Z6728 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,Z7701,Z3124,Z3124⟩⟩,⟨⟨Z712,(R (R Z5104 u26 26) u90 90),Z712,Z712⟩,⟨Z1782,Z6050,Z1782,Z1782⟩,⟨(R u48 Z2467 48),(R Z6853 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3412,Z7850,Z3412,Z3412⟩⟩,⟨⟨Z951,Z5265,Z951,Z951⟩,⟨(R Z1918 u102 102),Z6242,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2678,(R Z7042 u82 82),Z2678,Z2678⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z5298,Z978,Z978⟩,⟨Z1989,Z6310,Z1989,Z1989⟩,⟨Z2700,Z7142,Z2700,Z2700⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4414 u26 26) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1274,(R (R Z5569 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2141,Z6604,Z2141,Z2141⟩,⟨Z3005,(R Z7429 u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5856 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2326,(R (R Z6754 u68 68) u82 82),Z2326,Z2326⟩,⟨(R u127 Z3251 127),Z7738,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5164 u102 102) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,(R Z6102 u82 82),Z1818,Z1818⟩,⟨(R u113 Z2531 113),Z6894,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5455 u102 102),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2030,Z6416,Z2030,Z2030⟩,⟨(R u63 Z2814 63),(R (R Z7183 u82 82) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4612 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1389,Z5715,Z1389,Z1389⟩,⟨Z2158,(R Z6656 u108 108),Z2158,Z2158⟩,⟨(R u127 Z3057 127),Z7642,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4865 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1657 u88 88),(R Z5978 u68 68),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u48 Z2350 48),(R Z6786 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7765,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z766 15),Z5220,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1834,Z6160,Z1834,Z1834⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6981,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z3996 u26 26) u72 72) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z5514 u26 26) u90 90),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R (R Z2079 u72 72) u102 102),Z6496,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R Z2880 u54 54),(R Z7253 u82 82),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1437 76),(R (R Z5760 u102 102) u126 126),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2187,Z6706,Z2187,Z2187⟩,⟨Z3101,(R Z7681 u108 108),Z3101,Z3101⟩⟩,⟨⟨Z693,(R Z4901 u72 72),Z693,Z693⟩,⟨Z1736,(R Z6016 u68 68),Z1736,Z1736⟩,⟨Z2368,(R Z6836 u68 68),Z2368,Z2368⟩,⟨Z3328,Z7819,Z3328,Z3328⟩⟩,⟨⟨(R Z888 u26 26),(R Z5238 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6204 u82 82),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2633 113),Z7013,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4314 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1188 24),(R (R Z5540 u26 26) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2112,(R Z6552 u108 108),Z2112,Z2112⟩,⟨(R u113 Z2947 113),(R Z7291 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z496 76),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1494,(R Z5800 u102 102),Z1494,Z1494⟩,⟨Z2241,(R Z6733 u68 68),Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z7708,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z716,(R (R Z5108 u26 26) u90 90),Z716,Z716⟩,⟨Z1787,Z6064,Z1787,Z1787⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6859 u68 68),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3420⟩,⟨⟨Z961,Z5270,Z961,Z961⟩,⟨Z1923,Z6254,Z1923,Z1923⟩,⟨Z2682,(R Z7113 u108 108),Z2682,Z2682⟩,Z3706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26779 ok26779)
