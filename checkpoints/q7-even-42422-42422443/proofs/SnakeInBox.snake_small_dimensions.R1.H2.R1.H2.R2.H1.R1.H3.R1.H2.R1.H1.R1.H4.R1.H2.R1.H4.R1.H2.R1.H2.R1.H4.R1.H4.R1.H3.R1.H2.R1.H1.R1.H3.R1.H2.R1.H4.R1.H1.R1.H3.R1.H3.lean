import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s25145 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 981891932828155950) (lf 90119) (lf 90119)) (node (lf 90068884478223274941366282) (lf 837764093523214380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 68725718605909) (lf 8707610877302113878028) (lf 68725718605909) (lf 68725718605909)) (node (lf 137455464202462) (lf 8117459212916736180292) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 79174032212100) (lf 79170072018960) (lf 79174032212100) (lf 79174032212100)) (node (lf 169332575715348) (lf 981886979388588090) (lf 169332575715348) (lf 169332575715348)) (node (lf 7852597349) (lf 990873288056373268) (lf 7852597349) (lf 7852597349)) (lf 3309867)) (node (node (lf 114358941237388) (lf 95662343831576) (lf 114358941237388) (lf 114358941237388)) (node (lf 98531217821732469624815622) (lf 134148203995172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788191944845590572) (lf 115454224236580) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3473761)) (node (node (lf 10537361557) (lf 1008892084881047580) (lf 10537361557) (lf 10537361557)) (node (lf 120410953392339) (lf 7305676339897124077576) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121131093) (lf 1062942977795948586) (lf 8121131093) (lf 8121131093)) (lf 119859854393368))) (node (node (node (lf 1335443) (lf 1335374) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 11543707692) (lf 59926672416805) (lf 59926672416805)) (node (lf 139103322218709) (lf 1098955282677366796) (lf 139103322218709) (lf 139103322218709)) (node (lf 3178761) (lf 8560226107782356140102) (lf 3178761) (lf 3178761))) (node (node (lf 11476885643) (lf 9297933711458680799248) (lf 11476885643) (lf 11476885643)) (node (lf 16845856947) (lf 123153356161096) (lf 16845856947) (lf 16845856947)) (node (lf 1892455) (lf 8707745989688981749780) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 1220629) (lf 15033171992) (lf 1220629) (lf 1220629)) (node (lf 12101532530700077006856) (lf 6272523563778688778248) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449731119) (lf 909835981346619428) (lf 7449731119) (lf 7449731119)) (lf 3342701)) (node (node (lf 86441664369572614215221262) (lf 94566053412904) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132995510293) (lf 7305712368694143107080) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515496) (lf 909824986230177840) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1135014318951071772))) (node (node (node (lf 13221568645) (lf 981901280086278228) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971431) (lf 1135001672419835948) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843297) (lf 8560235083095773691916) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 9003056057440805912656) (lf 3375385) (lf 3375385))) (node (node (lf 774704907479523466) (lf 117657408552976) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 138550948757660) (lf 119861129461846) (lf 138550948757660) (lf 138550948757660)) (node (lf 66528037642281) (lf 8560226080294565445652) (lf 66528037642281) (lf 66528037642281)) (lf 3244363)) (node (node (lf 1237015) (lf 954848888546983964) (lf 1237015) (lf 1237015)) (node (lf 53331750412361) (lf 7453151213295266594824) (lf 53331750412361) (lf 53331750412361)) (node (lf 111225344864161882050265136) (lf 1062977062656868388) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3219847)) (node (node (lf 417827) (lf 123151745351720) (lf 417827) (lf 417827)) (node (lf 134704470204565) (lf 8117504215927661133832) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298289549712696230074) (lf 936859778536783920) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 123158389325864))) (node (node (node (lf 11208417415) (lf 79169669234704) (lf 11208417415) (lf 11208417415)) (node (lf 62125695639569) (lf 138550143057966) (lf 62125695639569) (lf 62125695639569)) (node (lf 1925349) (lf 747678905225494548) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 26939175837705) (lf 95660598951960) (lf 26939175837705) (lf 26939175837705)) (node (lf 97926681115941660810297348) (lf 1135026961187029070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 990883183660941348) (lf 7315742763) (lf 7315742763)) (lf 3293523)) (node (node (lf 10537361547) (lf 7822203199355556839452) (lf 10537361547) (lf 10537361547)) (node (lf 16107962577) (lf 990866690986508296) (lf 16107962577) (lf 16107962577)) (node (lf 7986896979) (lf 8707745999584586399782) (lf 7986896979) (lf 7986896979)) (lf 10939924496)) (node (node (lf 1035923583015338118) (lf 1008922871206674472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1794139) (lf 8559955859918876213260) (lf 1794139) (lf 1794139)) (node (lf 16980549869) (lf 1062977062656868400) (lf 16980549869) (lf 16980549869)) (lf 954870334929666092)))) (node (node (node (node (lf 1106053) (lf 1135014320159031342) (lf 1106053) (lf 1106053)) (node (lf 8633913991695816810658) (lf 954857684640268332) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53332555767837) (lf 7305676342096147333132) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034801) (lf 8117477227315245695044) (lf 8658034801) (lf 8658034801))) (node (node (lf 9664798854) (lf 1080943082922639376) (lf 9664798854) (lf 9664798854)) (node (lf 2023603) (lf 14227767368) (lf 2023603) (lf 2023603)) (node (lf 7315693637) (lf 7231925398996240449556) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 5570207763) (lf 1135009369000722456) (lf 5570207763) (lf 5570207763)) (node (lf 1035945575395639430) (lf 134148203995184) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091621) (lf 134148203610148) (lf 139104396091621) (lf 139104396091621)) (lf 3162467)) (node (node (lf 10537312397) (lf 8855446047466539712540) (lf 10537312397) (lf 10537312397)) (node (lf 120410819158163) (lf 9002776794681489833992) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135041812513980628) (lf 7305793452179133595690) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 89620666974236))) (node (node (node (lf 872488965) (lf 14362894422) (lf 872488965) (lf 872488965)) (node (lf 11068532857727317475340) (lf 94566053691436) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008927827197329564) (lf 7305793435686459179020) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326217) (lf 9002956972751445442630) (lf 3326217) (lf 3326217))) (node (node (lf 9887580933094851559428) (lf 9297942718657935556624) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816351084699) (lf 14227767374) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040927463) (lf 7748524305053594992660) (lf 16040927463) (lf 16040927463)) (lf 3195205)) (node (node (lf 1677893637) (lf 119852807864344) (lf 1677893637) (lf 1677893637)) (node (lf 12175328519691862294538) (lf 7674476113383164837896) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943791) (lf 1098987168514752548) (lf 16040943791) (lf 16040943791)) (lf 3457393)) (node (node (lf 1237135) (lf 95662746484776) (lf 1237135) (lf 1237135)) (node (lf 14832804051) (lf 7305793433487435923464) (lf 14832804051) (lf 14832804051)) (node (lf 1693423836756607080) (lf 1098976173398310960) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 107213926793256))) (node (node (node (lf 1105927) (lf 117660831383638) (lf 1105927) (lf 1105927)) (node (lf 130853629149350) (lf 954858784151896110) (lf 130853629149350) (lf 130853629149350)) (node (lf 106390194929471084095471648) (lf 9003056020057410568204) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3490073)) (node (node (lf 3154255887) (lf 138548129792016) (lf 3154255887) (lf 3154255887)) (node (lf 565315) (lf 131956025983066) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 8560280123490093989908) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457359)) (node (node (lf 1761431) (lf 85769960357916) (lf 1761431) (lf 1761431)) (node (lf 53331750412305) (lf 8559955857719852957704) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 8560054953404329705510) (lf 132507192107241) (lf 132507192107241)) (lf 3441021)) (node (node (lf 3020234789) (lf 639016) (lf 3020234789) (lf 3020234789)) (node (lf 12618104422856248573974) (lf 9002956938666584981512) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366109) (lf 945870276460675120) (lf 68727329366109) (lf 68727329366109)) (lf 13087211560))) (node (node (node (lf 1122313) (lf 79172890460176) (lf 1122313) (lf 1122313)) (node (lf 11216124826914795094032) (lf 8855446057362144362542) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1925351) (lf 7231889370199221420052) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 82208726765350394861289480) (lf 123151745089560) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 116561454579844) (lf 1135023662652391508) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906726091) (lf 93461709930532) (lf 15906726091) (lf 15906726091)) (lf 3424599)) (node (node (lf 14698111123) (lf 1080949679992668188) (lf 14698111123) (lf 14698111123)) (node (lf 131956429430928) (lf 6272640657369000624136) (lf 131956429430928) (lf 131956429430928)) (node (lf 16577896691) (lf 8560199068592405823526) (lf 16577896691) (lf 16577896691)) (lf 963877532305375248)) (node (node (lf 26940786663433) (lf 1080981565829988392) (lf 26940786663433) (lf 26940786663433)) (node (lf 138003542139091) (lf 765688905285795852) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 8560172053591711318066) (lf 1056891) (lf 1056891)) (lf 1008913530458210348)))) (node (node (node (node (lf 1597573) (lf 981891933633462330) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 94566053642284) (lf 1417261) (lf 1417261)) (node (lf 12839366271999406669852) (lf 9002776796880513089548) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3187075) (lf 9002947964452679057476) (lf 3187075) (lf 3187075))) (node (node (lf 5033385995) (lf 774698305577123856) (lf 5033385995) (lf 5033385995)) (node (lf 16577257623) (lf 16107044936) (lf 16577257623) (lf 16577257623)) (node (lf 6778560549) (lf 8560090972305744085012) (lf 6778560549) (lf 6778560549)) (lf 3178801)) (node (node (lf 12013707411) (lf 123151745351704) (lf 12013707411) (lf 12013707411)) (node (lf 57729796874311) (lf 1098992666072973375) (lf 57729796874311) (lf 57729796874311)) (node (lf 9298240007368016167084) (lf 1044932977064558628) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178857)) (node (node (lf 270359) (lf 94562832187432) (lf 270359) (lf 270359)) (node (lf 1744981) (lf 909801896485978120) (lf 1744981) (lf 1744981)) (node (lf 138554908639444) (lf 8707755008982864412714) (lf 138554908639444) (lf 138554908639444)) (lf 878297595318222876))) (node (node (node (lf 1409392645) (lf 16107724912) (lf 1409392645) (lf 1409392645)) (node (lf 15906218125) (lf 9298113870836938735660) (lf 15906218125) (lf 15906218125)) (node (lf 1826911) (lf 9002893890470824935436) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 9003056051943247773766) (lf 3293453) (lf 3293453))) (node (node (lf 86321394720907) (lf 954842291477479440) (lf 86321394720907) (lf 86321394720907)) (node (lf 1532077) (lf 16107044942) (lf 1532077) (lf 1532077)) (node (lf 16040911047) (lf 7674755343157132083220) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 117108525670547) (lf 1135023662652096536) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053962173196812426) (lf 9002641686692668473352) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 1044949469739221028) (lf 62129856946281) (lf 62129856946281)) (lf 3252619)) (node (node (lf 2214830097) (lf 102259413696552) (lf 2214830097) (lf 2214830097)) (node (lf 121510330785989) (lf 8707745983091911983112) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255135803) (lf 990899676335603760) (lf 8255135803) (lf 8255135803)) (lf 1335336))) (node (node (node (lf 4764917767) (lf 1135026965952036954) (lf 4764917767) (lf 4764917767)) (node (lf 26941189365777) (lf 1135002771931070510) (lf 26941189365777) (lf 26941189365777)) (node (lf 843877) (lf 882786895388770324) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 9731956871) (lf 85764591550488) (lf 9731956871) (lf 9731956871)) (node (lf 1614019) (lf 15033368672) (lf 1614019) (lf 1614019)) (node (lf 131957033582820) (lf 9003056024455457079316) (lf 131957033582820) (lf 131957033582820)) (lf 3244369)) (node (node (lf 1261025489527685128) (lf 94568469331996) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 62127843385361) (lf 765686706262540296) (lf 62127843385361) (lf 62127843385361)) (node (lf 1085498367919587536) (lf 909818389160394790) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3506559)) (node (node (lf 1368103) (lf 15033172008) (lf 1368103) (lf 1368103)) (node (lf 14430036119) (lf 9003074032256896827400) (lf 14430036119) (lf 14430036119)) (node (lf 14020102025499227553884) (lf 1098992666072973360) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 878297596391964716))) (node (node (node (lf 40133852209157) (lf 702640711539064848) (lf 40133852209157) (lf 40133852209157)) (node (lf 12550824083) (lf 1135002771931463726) (lf 12550824083) (lf 12550824083)) (node (lf 1990891) (lf 8707628896098669903892) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 82209907429036952849072136) (lf 783720896249823256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1630279) (lf 1135039055815180400) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 1044928579017981988) (lf 16846250187) (lf 16846250187)) (lf 3440987)) (node (node (lf 8043618171440365453450) (lf 116558702215196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 50033483997203) (lf 7305658325498614562824) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880243) (lf 8707908129171172032550) (lf 16577880243) (lf 16577880243)) (lf 107213926793240)) (node (node (lf 57727649128485) (lf 131949449314344) (lf 57727649128485) (lf 57727649128485)) (node (lf 8191345281055680184474) (lf 891789696731217932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 8560199075189475590194) (lf 1007735) (lf 1007735)) (lf 107213927415852)))) (node (node (node (node (lf 1597575) (lf 1335368) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 117659287601196) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709890977949) (lf 936825693676109836) (lf 123709890977949) (lf 123709890977949)) (node (lf 3285391) (lf 9003056050843736145988) (lf 3285391) (lf 3285391))) (node (node (lf 11476770955) (lf 7895981161854204739600) (lf 11476770955) (lf 11476770955)) (node (lf 11585104751532957909018) (lf 117653516173384) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443613413) (lf 7453367392674450538516) (lf 16443613413) (lf 16443613413)) (lf 3391797)) (node (node (lf 12013756563) (lf 639000) (lf 12013756563) (lf 12013756563)) (node (lf 44535120437257) (lf 1099005860212703327) (lf 44535120437257) (lf 44535120437257)) (node (lf 1135039063399366828) (lf 990899676335603748) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342697)) (node (node (lf 221207) (lf 963864884028997672) (lf 221207) (lf 221207)) (node (lf 64327135158341) (lf 1044909887320358920) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023667) (lf 8707908131370195288106) (lf 2023667) (lf 2023667)) (lf 963877533110681628))) (node (node (node (lf 4630683653) (lf 131954482479182) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060971) (lf 9298140892434703007788) (lf 61026184060971) (lf 61026184060971)) (node (lf 778319) (lf 9002920912068589207564) (lf 778319) (lf 778319)) (node (lf 3440913) (lf 9003056054142271029322) (lf 3440913) (lf 3440913))) (node (node (lf 95118293082253) (lf 79172890853392) (lf 95118293082253) (lf 95118293082253)) (node (lf 16980074653) (lf 119860995244116) (lf 16980074653) (lf 16980074653)) (node (lf 15503777959) (lf 8707773011286746021908) (lf 15503777959) (lf 15503777959)) (lf 3424585)) (node (node (lf 116558702747794) (lf 783712100156768284) (lf 116558702747794) (lf 116558702747794)) (node (lf 43435743043599) (lf 666607514862911496) (lf 43435743043599) (lf 43435743043599)) (node (lf 70926084153393) (lf 1098993765584617508) (lf 70926084153393) (lf 70926084153393)) (lf 3449251)) (node (node (lf 6509830161) (lf 589864) (lf 6509830161) (lf 6509830161)) (node (lf 14832803989) (lf 8707754990291166740488) (lf 14832803989) (lf 14832803989)) (node (lf 16980598971) (lf 936857579513495600) (lf 16980598971) (lf 16980598971)) (lf 116561319460904))) (node (node (node (lf 11208302727) (lf 138551552344184) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688721) (lf 119858445107246) (lf 62125695688721) (lf 62125695688721)) (node (lf 942183) (lf 990873288056274964) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 783705509597364358) (lf 1008892084880637976) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1613893) (lf 16912449656) (lf 1613893) (lf 1613893)) (node (lf 16108036326) (lf 882796790993436708) (lf 16108036326) (lf 16108036326)) (lf 3162451)) (node (node (lf 6107144219) (lf 8264916049926136627228) (lf 6107144219) (lf 6107144219)) (node (lf 12396716465226540187664) (lf 891787497707962376) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132506990739664) (lf 1062940778772693030) (lf 132506990739664) (lf 132506990739664)) (lf 107212047712272)) (node (node (lf 88859811084653856798556166) (lf 116553870327848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15034138836) (lf 6567707499954620760076) (lf 15034138836) (lf 15034138836)) (node (lf 16980599029) (lf 1098993765584617520) (lf 16980599029) (lf 16980599029)) (lf 11544059948))) (node (node (node (lf 40134926082057) (lf 783705503087001616) (lf 40134926082057) (lf 40134926082057)) (node (lf 3422855189) (lf 12482887738) (lf 3422855189) (lf 3422855189)) (node (lf 1990819) (lf 891794094777827348) (lf 1990819) (lf 1990819)) (lf 3506473)) (node (node (lf 114908697059465) (lf 954857684640038936) (lf 114908697059465) (lf 114908697059465)) (node (lf 56630687883271) (lf 1098953083654496264) (lf 56630687883271) (lf 56630687883271)) (node (lf 68727060930605) (lf 107756703318052) (lf 68727060930605) (lf 68727060930605)) (lf 3318163)) (node (node (lf 10478164982626875818004) (lf 10469965852) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 102157552558725185994768402) (lf 8707610875103090622472) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 891806189405732906) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1597464)) (node (node (lf 10920940892388331913224) (lf 7822203208151649861676) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1810525) (lf 1044912086343516172) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 8707908135768241799218) (lf 2056439) (lf 2056439)) (lf 11678277678))))) (node (node (node (node (node (lf 155655) (lf 1008913530592428078) (lf 155655) (lf 155655)) (node (lf 90068884532266470469812234) (lf 102266124582956) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133398294557) (lf 9002758782482003574796) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 8560181070686570725444) (lf 8658067577) (lf 8658067577))) (node (node (lf 79174032212100) (lf 954842291477217296) (lf 79174032212100) (lf 79174032212100)) (node (lf 169332575600660) (lf 9298239979323086733370) (lf 169332575600660) (lf 169332575600660)) (node (lf 7047258181) (lf 1044916484390125588) (lf 7047258181) (lf 7047258181)) (lf 3326251)) (node (node (lf 114358941237384) (lf 11677319192) (lf 114358941237384) (lf 114358941237384)) (node (lf 126458200121538) (lf 1098969576328912934) (lf 126458200121538) (lf 126458200121538)) (node (lf 13429788193594314358828) (lf 120952453464100) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3490145)) (node (node (lf 10537361549) (lf 1080949679992717340) (lf 10537361549) (lf 10537361549)) (node (lf 133605092925651) (lf 7674611221371986198536) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389566549) (lf 1098971775351783466) (lf 8389566549) (lf 8389566549)) (lf 123158389325848))) (node (node (node (lf 1597587) (lf 1597518) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 138550008840236) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709890928797) (lf 8560090967907697573900) (lf 123709890928797) (lf 123709890928797)) (node (lf 3211529) (lf 9002947965552190685254) (lf 3211529) (lf 3211529))) (node (node (lf 13624500363) (lf 783705504831881232) (lf 13624500363) (lf 13624500363)) (node (lf 12550758555) (lf 131949449314376) (lf 12550758555) (lf 12550758555)) (node (lf 7047274567) (lf 9002893894868871446548) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 1677893651) (lf 16107044888) (lf 1677893651) (lf 1677893651)) (node (lf 1663051) (lf 630578717843881992) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 936857579513495588) (lf 16175194347) (lf 16175194347)) (lf 3285391)) (node (node (lf 1269911) (lf 1135001672419213352) (lf 1269911) (lf 1269911)) (node (lf 64327672045589) (lf 8560090965708674318344) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836756623476) (lf 936846584397054000) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 94560953106467))) (node (node (node (lf 10000375941) (lf 116561319755860) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 102266258800686) (lf 131403384971407) (lf 131403384971407)) (node (lf 12987084341976450695248) (lf 9002956940865608237068) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3408153) (lf 9003074071839315427408) (lf 3408153) (lf 3408153))) (node (node (lf 774704907278172292) (lf 123154966773776) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 516155) (lf 131955757547606) (lf 516155) (lf 516155)) (node (lf 62129453998121) (lf 8707800032884510294036) (lf 62129453998121) (lf 62129453998121)) (lf 3342667)) (node (node (lf 5838675991) (lf 963856087935942684) (lf 5838675991) (lf 5838675991)) (node (lf 62127843434569) (lf 7674512142180183867400) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225898279995991998988336) (lf 1099005860212703268) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3375485)) (node (node (lf 1368227) (lf 131948912115752) (lf 1368227) (lf 1368227)) (node (lf 9003002017000365523092) (lf 8560226073697495678984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 1044946171204288560) (lf 2072701) (lf 2072701)) (lf 131952334995496))) (node (node (node (lf 13355901063) (lf 9663873040) (lf 13355901063) (lf 13355901063)) (node (lf 11215841098488869093392) (lf 1135002771931119662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1990885) (lf 8560036929110215540756) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 44531361882121) (lf 4832165912) (lf 44531361882121) (lf 44531361882121)) (node (lf 11953940565910645915652) (lf 1080987063388209230) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 1044926379994693668) (lf 7181262891) (lf 7181262891)) (lf 3342675)) (node (node (lf 12550643867) (lf 10469572636) (lf 12550643867) (lf 12550643867)) (node (lf 15034097808) (lf 1044909887320260616) (lf 15034097808) (lf 15034097808)) (node (lf 7986896947) (lf 8560181054193896308774) (lf 7986896947) (lf 7986896947)) (lf 13087408144)) (node (node (lf 26940786663461) (lf 116556286296104) (lf 26940786663461) (lf 26940786663461)) (node (lf 51133398278219) (lf 8707529812508821061644) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980549853) (lf 1099005860212703280) (lf 16980549853) (lf 16980549853)) (lf 963877534184423468)))) (node (node (node (node (lf 1138821) (lf 13087752250) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 963864884029227052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 68725987057693) (lf 7674611223571009454092) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 8560199085085080240196) (lf 8658034785) (lf 8658034785))) (node (node (lf 9664798852) (lf 79172890591248) (lf 9664798852) (lf 9664798852)) (node (lf 1368215) (lf 14362001480) (lf 1368215) (lf 1368215)) (node (lf 7315693605) (lf 7305712375291212873748) (lf 7315693605) (lf 7315693605)) (lf 3457327)) (node (node (lf 5570453523) (lf 589848) (lf 5570453523) (lf 5570453523)) (node (lf 44535120453701) (lf 1098976173398679602) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057823917) (lf 882803388063301668) (lf 132507057823917) (lf 132507057823917)) (lf 3228003)) (node (node (lf 14832345237) (lf 1080949680529866780) (lf 14832345237) (lf 14832345237)) (node (lf 8929188018558074372242) (lf 801715503818473480) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 138554908754148) (lf 7674728333653995716650) (lf 138554908754148) (lf 138554908754148)) (lf 107212853018652))) (node (node (node (lf 1409359877) (lf 14631329882) (lf 1409359877) (lf 1409359877)) (node (lf 11611234445) (lf 1135001672419491884) (lf 11611234445) (lf 11611234445)) (node (lf 1135030266232520860) (lf 7674728317161321299980) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3178765) (lf 8560280150977884684358) (lf 3178765) (lf 3178765))) (node (node (lf 9887652990688889487364) (lf 102264245534736) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 138001260109979) (lf 14362001486) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577798375) (lf 8560181044298291658772) (lf 16577798375) (lf 16577798375)) (lf 3227973)) (node (node (lf 5704458261) (lf 123151745400856) (lf 5704458261) (lf 5704458261)) (node (lf 128657491845314) (lf 7748263089678137262088) (lf 128657491845314) (lf 128657491845314)) (node (lf 16040911023) (lf 1044946171204288548) (lf 16040911023) (lf 16040911023)) (lf 3482023)) (node (node (lf 1826959) (lf 1080959575597105192) (lf 1826959) (lf 1826959)) (node (lf 14295916741) (lf 7674728314962298044424) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 891820483057057840) (lf 2056315) (lf 2056315)) (lf 102265520603176))) (node (node (node (lf 2617319431) (lf 1135024766928781398) (lf 2617319431) (lf 2617319431)) (node (lf 130853629149326) (lf 963865983540854830) (lf 130853629149326) (lf 130853629149326)) (node (lf 12987084341976450596896) (lf 9003074034455920082956) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3522841)) (node (node (lf 5301739535) (lf 1080943082922950672) (lf 5301739535) (lf 5301739535)) (node (lf 581699) (lf 14630715482) (lf 581699) (lf 581699)) (node (lf 108807751456828358694338600) (lf 8707854076080038838292) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490127)) (node (node (lf 10330320810210796666888) (lf 1134992876326158364) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 62127843434513) (lf 8707529810309797806088) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107217) (lf 8707628905994274553894) (lf 132507192107217) (lf 132507192107217)) (lf 3539325)) (node (node (lf 3020201989) (lf 14227767336) (lf 3020201989) (lf 3020201989)) (node (lf 14430134471) (lf 9003001974662858768392) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658419804) (lf 990906273405468720) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 138549404860456))) (node (node (node (lf 13745036271623) (lf 1134986279256260624) (lf 13745036271623) (lf 13745036271623)) (node (lf 11216124826914660876304) (lf 9298167915131978907694) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1990887) (lf 7453250299084138692628) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 82209907356971112272592904) (lf 131948911853592) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 125357547602052) (lf 8855446079352376918102) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726059) (lf 882798990016725028) (lf 15906726059) (lf 15906726059)) (lf 3473751)) (node (node (lf 12550627467) (lf 85769960620060) (lf 12550627467) (lf 12550627467)) (node (lf 131956429430928) (lf 747672308155727880) (lf 131956429430928) (lf 131956429430928)) (node (lf 16846332147) (lf 9002920926362240368678) (lf 16846332147) (lf 16846332147)) (lf 1080971122617221136)) (node (node (lf 57727649128487) (lf 1135024762163740712) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510733439131) (lf 76969035464716) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 9002893911361545863218) (lf 1056887) (lf 1056887)) (lf 1080958479508570156)))) (node (node (node (node (lf 1138823) (lf 1008913531397734458) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 1135001672419442732) (lf 26941055131685) (lf 26941055131685)) (node (lf 12839492372788973043740) (lf 801717702841729036) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3195139) (lf 8560280149878373056580) (lf 3195139) (lf 3195139))) (node (node (lf 5033517067) (lf 94567664025616) (lf 5033517067) (lf 5033517067)) (node (lf 135251876954262) (lf 983112) (lf 135251876954262) (lf 135251876954262)) (node (lf 15906709733) (lf 8707664924895688933396) (lf 15906709733) (lf 15906709733)) (lf 3211569)) (node (node (lf 14161191059) (lf 131948912115736) (lf 14161191059) (lf 14161191059)) (node (lf 44535120453641) (lf 1098993765584724050) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080994218402152620) (lf 1062947375842476068) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211625)) (node (node (lf 270351) (lf 11543085096) (lf 270351) (lf 270351)) (node (lf 51132995625029) (lf 936823494652854280) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 9002902914162754109482) (lf 2023543) (lf 2023543)) (lf 878304192388087836))) (node (node (node (lf 2483134469) (lf 1597560) (lf 2483134469) (lf 2483134469)) (node (lf 129753983303820) (lf 8855401020266358947884) (lf 129753983303820) (lf 129753983303820)) (node (lf 794719) (lf 8560181039900245147660) (lf 794719) (lf 794719)) (node (lf 3326221) (lf 9003074066341757288518) (lf 3326221) (lf 3326221))) (node (node (lf 95117487743115) (lf 981863889644355600) (lf 95117487743115) (lf 95117487743115)) (node (lf 1532061) (lf 983118) (lf 1532061) (lf 1532061)) (node (lf 16040911015) (lf 7748542319452104507412) (lf 16040911015) (lf 16040911015)) (lf 3162439)) (node (node (lf 117108525670533) (lf 123153356161048) (lf 117108525670533) (lf 117108525670533)) (node (lf 44535523139655) (lf 666607514057605128) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695761) (lf 1062963868517138468) (lf 62129722695761) (lf 62129722695761)) (lf 3375481)) (node (node (lf 6509830173) (lf 12482723880) (lf 6509830173) (lf 6509830173)) (node (lf 134704470319253) (lf 9002893888271801679880) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599027) (lf 1044942872669356080) (lf 16980599027) (lf 16980599027)) (lf 1597480))) (node (node (node (lf 4765048839) (lf 1080987066810892384) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688749) (lf 11677581358) (lf 62125695688749) (lf 62125695688749)) (node (lf 876645) (lf 891794094777729044) (lf 876645) (lf 876645)) (lf 3440925)) (node (node (lf 11745239183) (lf 774704900767711256) (lf 11745239183) (lf 11745239183)) (node (lf 1630403) (lf 138553498501216) (lf 1630403) (lf 1630403)) (node (lf 131957033582820) (lf 9003074038853966594068) (lf 131957033582820) (lf 131957033582820)) (lf 3260753)) (node (node (lf 1261025489527668744) (lf 774704903049543708) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 62128917192721) (lf 74770012209160) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124990184) (lf 936839987327270950) (lf 132507124990184) (lf 132507124990184)) (lf 3539327)) (node (node (lf 25841275035655) (lf 16107044904) (lf 25841275035655) (lf 25841275035655)) (node (lf 9076798001593970114710) (lf 666609713080860684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675347548) (lf 990907372917112880) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 878304193461829676))) (node (node (node (lf 22541666230281) (lf 85771570872336) (lf 22541666230281) (lf 22541666230281)) (node (lf 16308986035) (lf 12482838586) (lf 16308986035) (lf 16308986035)) (node (lf 1925315) (lf 9002776801278559600660) (lf 1925315) (lf 1925315)) (lf 3326247)) (node (node (lf 82209907429036952849055752) (lf 94562832187416) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 47834058006599) (lf 1004384089891045384) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250155) (lf 1062942977795899428) (lf 16846250155) (lf 16846250155)) (lf 3490139)) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 63228026216531) (lf 7674593206973476683784) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 9003056034351061729318) (lf 16846315731) (lf 16846315731)) (lf 107214061027352)) (node (node (lf 57727112224777) (lf 1135039055815114792) (lf 57727112224777) (lf 57727112224777)) (node (lf 9224371956933029675162) (lf 936825693676011532) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 9002920932959310135346) (lf 1007711) (lf 1007711)) (lf 1135001675037114412)))) (node (node (node (node (lf 1204363) (lf 1597512) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 119858310889516) (lf 59926403964965) (lf 59926403964965)) (node (lf 139103053766869) (lf 990868890009862156) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293443) (lf 9003074065242245660740) (lf 3293443) (lf 3293443))) (node (node (lf 13624254603) (lf 8264916043329066860560) (lf 13624254603) (lf 13624254603)) (node (lf 11585104751532957843482) (lf 116556286296136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906676933) (lf 7674728321559367811092) (lf 15906676933) (lf 15906676933)) (lf 3424565)) (node (node (lf 14161240211) (lf 14227767320) (lf 14161240211) (lf 14161240211)) (node (lf 57729259970569) (lf 1099008059235991647) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1044942872669356068) (lf 1957999) (lf 1957999)) (lf 3178861)) (node (node (lf 221199) (lf 981879282806915112) (lf 221199) (lf 221199)) (node (lf 46734814781461) (lf 1062924286098276360) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 9003056036550084984874) (lf 16577781975) (lf 16577781975)) (lf 1008913529384468508))) (node (node (node (lf 4630814725) (lf 13087211598) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 8855446056262632734764) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843423) (lf 8560226075896518934540) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 9003074068540780544074) (lf 3457297) (lf 3457297))) (node (node (lf 6346382602072256233604) (lf 1134986279256653840) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417373) (lf 123159530176596) (lf 1417373) (lf 1417373)) (node (lf 1908841) (lf 9002920916466635718676) (lf 1908841) (lf 1908841)) (lf 3490121)) (node (node (lf 116558232961156) (lf 85766739132444) (lf 116558232961156) (lf 116558232961156)) (node (lf 100949364644900102929465358) (lf 6567707497755597504520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454063665) (lf 1044956066809085988) (lf 62129454063665) (lf 62129454063665)) (lf 3473785)) (node (node (lf 303139) (lf 5235081256) (lf 303139) (lf 303139)) (node (lf 16443416773) (lf 9002902895471056437256) (lf 16443416773) (lf 16443416773)) (node (lf 16846315739) (lf 1044943972181000240) (lf 16846315739) (lf 16846315739)) (lf 117660831105064))) (node (node (node (lf 13355786375) (lf 702640708586242064) (lf 13355786375) (lf 13355786375)) (node (lf 26941055115281) (lf 123156980039726) (lf 26941055115281) (lf 26941055115281)) (node (lf 942187) (lf 1044916484390027284) (lf 942187) (lf 942187)) (lf 3359007)) (node (node (lf 1187857) (lf 85769960259608) (lf 1187857) (lf 1187857)) (node (lf 11953940565910847266882) (lf 981901273039798350) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16108036324) (lf 891803990382395428) (lf 16108036324) (lf 16108036324)) (lf 3195219)) (node (node (lf 6107389979) (lf 8855211860285916020764) (lf 6107389979) (lf 6107389979)) (node (lf 12396716473473078771728) (lf 909801896485879816) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1990771) (lf 1098969576328527910) (lf 1990771) (lf 1990771)) (lf 774708755769425936)) (node (node (lf 10847144904496058220550) (lf 123151745400872) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1753300) (lf 7305577262904345001996) (lf 1753300) (lf 1753300)) (node (lf 139105067180253) (lf 1044956066809086000) (lf 139105067180253) (lf 139105067180253)) (lf 13087637548))) (node (node (node (lf 79790579942186610048679940) (lf 837748699420753936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7852154917) (lf 117660227125306) (lf 7852154917) (lf 7852154917)) (node (lf 8929278100447367282850) (lf 909808493555744788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162411)) (node (node (lf 114908697043081) (lf 963864884028997656) (lf 114908697043081) (lf 114908697043081)) (node (lf 98531217821735768226848834) (lf 1099000913752653832) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314408036) (lf 108856349163556) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375457)) (node (node (lf 10478164982626875817996) (lf 138548935098396) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 102158438002440724053245970) (lf 9002758780282980319240) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 909820588183650346) (lf 2007157) (lf 2007157)) (lf 13086867480)) (node (node (lf 1400875) (lf 7895990184446622285868) (lf 1400875) (lf 1400875)) (node (lf 53332555817045) (lf 1062926485121433612) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056431) (lf 9003056040948131495986) (lf 2056431) (lf 2056431)) (lf 13087653934))))) (node (node (node (node (node (lf 155659) (lf 107214061633582) (lf 155659) (lf 155659)) (node (lf 102816082665643) (lf 11543314476) (lf 102816082665643) (lf 102816082665643)) (node (lf 68725718605853) (lf 765688905688498188) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 8707755023276515573828) (lf 8658067569) (lf 8658067569))) (node (node (lf 79174032212100) (lf 963849490866176016) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466535) (lf 1135009369001230394) (lf 1466535) (lf 1466535)) (node (lf 7047258149) (lf 1062930883168043028) (lf 7047258149) (lf 7047258149)) (lf 3375405)) (node (node (lf 114358941221000) (lf 12482723864) (lf 114358941221000) (lf 114358941221000)) (node (lf 117661100425350) (lf 1098971775352168490) (lf 117661100425350) (lf 117661100425350)) (node (lf 139104396091627) (lf 127550328537124) (lf 139104396091627) (lf 139104396091627)) (lf 3514795)) (node (node (lf 121506572230797) (lf 8855392004271011168284) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211795902611) (lf 8560054936911655288840) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576213) (lf 8707664936990316838954) (lf 139104664576213) (lf 139104664576213)) (lf 13087211544))) (node (node (node (lf 7158066364012550996100) (lf 14227767331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 954857684640317484) (lf 59926403915789) (lf 59926403915789)) (node (lf 139103322218653) (lf 8707664920497642422284) (lf 139103322218653) (lf 139103322218653)) (node (lf 3227913) (lf 8117513257211776352326) (lf 3227913) (lf 3227913))) (node (node (lf 1155085) (lf 95667175669776) (lf 1155085) (lf 1155085)) (node (lf 16845856939) (lf 1135039055815114824) (lf 16845856939) (lf 16845856939)) (node (lf 7047274535) (lf 7453376399873705295892) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 1946361877) (lf 983064) (lf 1946361877) (lf 1946361877)) (node (lf 12175256455500754599946) (lf 7231754255613330292744) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194343) (lf 1044943972181000228) (lf 16175194343) (lf 16175194343)) (lf 3408241)) (node (node (lf 1269903) (lf 95662343831592) (lf 1269903) (lf 1269903)) (node (lf 64327135043605) (lf 8707664918298619166728) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988264583272) (lf 1044932977064558640) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 94568939094056))) (node (node (node (lf 13221601413) (lf 1135023667417153620) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 11677532206) (lf 131403384938639) (lf 131403384938639)) (node (lf 12986944728738600452128) (lf 9003001976861882023948) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424537) (lf 9003002015344788996178) (lf 3424537) (lf 3424537))) (node (node (lf 774704907479523460) (lf 131951059927056) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 516143) (lf 14362280022) (lf 516143) (lf 516143)) (node (lf 66527500509225) (lf 9002947938064399990804) (lf 66527500509225) (lf 66527500509225)) (lf 3359055)) (node (node (lf 1237139) (lf 1008892084880736284) (lf 1237139) (lf 1237139)) (node (lf 44535523123217) (lf 7748299118475156291592) (lf 44535523123217) (lf 44535523123217)) (node (lf 111225898279995991730552880) (lf 1099008059235991588) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3391869)) (node (node (lf 1400995) (lf 8053653544) (lf 1400995) (lf 1400995)) (node (lf 1761367) (lf 9002947931467330224136) (lf 1761367) (lf 1761367)) (node (lf 70926889558109) (lf 1062960569982206000) (lf 70926889558109) (lf 70926889558109)) (lf 131948912074792))) (node (node (node (lf 13356032135) (lf 954842291477086224) (lf 13356032135) (lf 13356032135)) (node (lf 11216124826914795126824) (lf 9298113871936450363438) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1876163) (lf 9002758786880050085908) (lf 1876163) (lf 1876163)) (lf 3227941)) (node (node (lf 44533509398541) (lf 327704) (lf 44533509398541) (lf 44533509398541)) (node (lf 125908377182341) (lf 131949449314382) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040960235) (lf 1062940778772611108) (lf 16040960235) (lf 16040960235)) (lf 3539285)) (node (node (lf 14698127515) (lf 85767142047772) (lf 14698127515) (lf 14698127515)) (node (lf 16107839632) (lf 1062924286098178056) (lf 16107839632) (lf 16107839632)) (node (lf 8255332403) (lf 8707755006783841157158) (lf 8255332403) (lf 8255332403)) (lf 107212048023568)) (node (node (lf 22542605918217) (lf 1135023662652096552) (lf 22542605918217) (lf 22542605918217)) (node (lf 67626072694859) (lf 9002677717688710758412) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980484317) (lf 1099008059235991600) (lf 16980484317) (lf 16980484317)) (lf 981891932693938220)))) (node (node (node (node (lf 1204357) (lf 954870335869190202) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 1008900880974020652) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 68725718556701) (lf 8560054939110678544396) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969249) (lf 9002920942854914785348) (lf 8657969249) (lf 8657969249))) (node (node (lf 2885787659) (lf 1134986279256391696) (lf 2885787659) (lf 2885787659)) (node (lf 2023591) (lf 14630469704) (lf 2023591) (lf 2023591)) (node (lf 7852564549) (lf 7674647256766074994708) (lf 7852564549) (lf 7852564549)) (lf 3506479)) (node (node (lf 10134659219) (lf 5235081240) (lf 10134659219) (lf 10134659219)) (node (lf 57729259987013) (lf 1098986069003329604) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091565) (lf 891810587452260388) (lf 139104396091565) (lf 139104396091565)) (lf 3309923)) (node (node (lf 14832345229) (lf 783720896249823272) (lf 14832345229) (lf 14832345229)) (node (lf 8929206032956583854226) (lf 882780298319101960) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 138554908754132) (lf 8560172049193664806954) (lf 138554908754132) (lf 138554908754132)) (lf 774708756574732316))) (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (node (lf 15906218155) (lf 8855392013067104190508) (lf 15906218155) (lf 15906218155)) (node (lf 1135028616763703452) (lf 8560172032700990390284) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3195149) (lf 9003002008747719229510) (lf 3195149) (lf 3195149))) (node (node (lf 9887652997285959254020) (lf 9664266256) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 138001260044443) (lf 14630469710) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257863) (lf 8707754996888236507156) (lf 15638257863) (lf 15638257863)) (lf 3260741)) (node (node (lf 5704491029) (lf 1008922871206674456) (lf 5704491029) (lf 5704491029)) (node (lf 119860392116362) (lf 8559919828922833928200) (lf 119860392116362) (lf 119860392116362)) (node (lf 1080995317913796782) (lf 1098989367538040868) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3506545)) (node (node (lf 122056126677134) (lf 95665565057064) (lf 122056126677134) (lf 122056126677134)) (node (lf 16443416787) (lf 8117450172732132589576) (lf 16443416787) (lf 16443416787)) (node (lf 8389615707) (lf 936856480001851440) (lf 8389615707) (lf 8389615707)) (lf 107214866432040))) (node (node (node (lf 4764803079) (lf 1008926176385433690) (lf 4764803079) (lf 4764803079)) (node (lf 130853629116558) (lf 1008901980485648430) (lf 130853629116558) (lf 130853629116558)) (node (lf 15101305041) (lf 747678904554389524) (lf 15101305041) (lf 15101305041)) (lf 3244315)) (node (node (lf 5301985295) (lf 1080943083460100112) (lf 5301985295) (lf 5301985295)) (node (lf 614467) (lf 138553095848026) (lf 614467) (lf 614467)) (node (lf 108807751488355205487591464) (lf 9003001981259928535060) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178833)) (node (node (lf 1261025489527685140) (lf 6420241642551826022428) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 62128917192777) (lf 9002677715489687502856) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 882796790993518630) (lf 132507192074449) (lf 132507192074449)) (lf 3359103)) (node (node (lf 6778363941) (lf 14362001448) (lf 6778363941) (lf 6778363941)) (node (lf 16577650899) (lf 8707908112678497615880) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227619436) (lf 1044949469739221040) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 138551552344104))) (node (node (node (lf 40133315338247) (lf 702640709391581200) (lf 40133315338247) (lf 40133315338247)) (node (lf 1466419) (lf 1080959576134516782) (lf 1466419) (lf 1466419)) (node (lf 1892547) (lf 8117333085738890510356) (lf 1892547) (lf 1892547)) (lf 3211559)) (node (node (lf 82209907429028706310520840) (lf 8053391384) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1026937276495052932) (lf 9298240000213807661152) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943819) (lf 891806189405683748) (lf 16040943819) (lf 16040943819)) (lf 3490135)) (node (node (lf 14698111115) (lf 1134992876326420508) (lf 14698111115) (lf 14698111115)) (node (lf 1728595) (lf 6567788562548890320904) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 8560226090190170095654) (lf 16443662547) (lf 16443662547)) (lf 107212048367632)) (node (node (lf 57727112241161) (lf 1080987063388209192) (lf 57727112241161) (lf 57727112241161)) (node (lf 138003542139083) (lf 801717702841630732) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 8560181060790966075442) (lf 1056879) (lf 1056879)) (lf 1080971124496269356)))) (node (node (node (node (lf 1204359) (lf 1135014320964337722) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 11543363628) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709890978005) (lf 882782497342357516) (lf 123709890978005) (lf 123709890978005)) (node (lf 3219847) (lf 9003002007648207601732) (lf 3219847) (lf 3219847))) (node (node (lf 9597722763) (lf 774698305979777040) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 16912449608) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 9002812830075578630164) (lf 16443580645) (lf 16443580645)) (lf 3244337)) (node (node (lf 12013723795) (lf 8053653528) (lf 12013723795) (lf 12013723795)) (node (lf 57729259986953) (lf 1098999263142838335) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399415980) (lf 891820483057057828) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3228009)) (node (node (lf 516129) (lf 94563234840616) (lf 516129) (lf 516129)) (node (lf 64327672045651) (lf 945830694041813000) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 8560226092389193351210) (lf 8121147479) (lf 8121147479)) (lf 13087506460))) (node (node (node (lf 4630618117) (lf 16913031292) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 9298122878036193493036) (lf 1433647) (lf 1433647)) (node (lf 778331) (lf 8707754992490189996044) (lf 778331) (lf 778331)) (node (lf 3375377) (lf 9002947967751213940810) (lf 3375377) (lf 3375377))) (node (node (lf 86321394720901) (lf 1008885487811231760) (lf 86321394720901) (lf 86321394720901)) (node (lf 2072763) (lf 16912449614) (lf 2072763) (lf 2072763)) (node (lf 16577781959) (lf 8117477200926966628372) (lf 16577781959) (lf 16577781959)) (lf 3211591)) (node (node (lf 85771907383428) (lf 1135030259721961496) (lf 85771907383428) (lf 85771907383428)) (node (lf 61028331806795) (lf 6124985639985762959368) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722695729) (lf 1098992666072973348) (lf 62129722695729) (lf 62129722695729)) (lf 3408249)) (node (node (lf 2214797329) (lf 1008908577555300392) (lf 2214797329) (lf 2214797329)) (node (lf 14832804037) (lf 7674737322161552801800) (lf 14832804037) (lf 14832804037)) (node (lf 16980599019) (lf 1062957271447273520) (lf 16980599019) (lf 16980599019)) (lf 10939383848))) (node (node (node (lf 9597689991) (lf 1080987068958376032) (lf 9597689991) (lf 9597689991)) (node (lf 26941189333009) (lf 116559910174766) (lf 26941189333009) (lf 26941189333009)) (node (lf 942181) (lf 909808493555646484) (lf 942181) (lf 942181)) (lf 3473693)) (node (node (lf 11745222795) (lf 85766739034136) (lf 11745222795) (lf 11745222795)) (node (lf 1663171) (lf 16107110512) (lf 1663171) (lf 1663171)) (node (lf 131957033582820) (lf 765703198936973348) (lf 131957033582820) (lf 131957033582820)) (lf 3293521)) (node (node (lf 1269787) (lf 7822194192156302082076) (lf 1269787) (lf 1269787)) (node (lf 12396716473473078771784) (lf 801715503818375176) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507124990160) (lf 990883183661023270) (lf 132507124990160) (lf 132507124990160)) (lf 107212047581200)) (node (node (lf 56627600613383) (lf 983080) (lf 56627600613383) (lf 56627600613383)) (node (lf 15101255893) (lf 6272559594774731063308) (lf 15101255893) (lf 15101255893)) (node (lf 14020102025498824900700) (lf 1044950569250865200) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 94568939323436))) (node (node (node (lf 40133852274697) (lf 8855139796094808195088) (lf 40133852274697) (lf 40133852274697)) (node (lf 16308920467) (lf 102262635036730) (lf 16308920467) (lf 16308920467)) (node (lf 1925283) (lf 801722100888240148) (lf 1925283) (lf 1925283)) (lf 3424553)) (node (node (lf 79724190736521) (lf 11543085080) (lf 79724190736521) (lf 79724190736521)) (node (lf 47833655336967) (lf 74771018940424) (lf 47833655336967) (lf 47833655336967)) (node (lf 15772246187) (lf 1098971775351734308) (lf 15772246187) (lf 15772246187)) (lf 3244381)) (node (node (lf 51129237020685) (lf 123155772080156) (lf 51129237020685) (lf 51129237020685)) (node (lf 63228026183699) (lf 8117315064743311228936) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315699) (lf 9003074048749571244070) (lf 16846315699) (lf 16846315699)) (lf 107214866432024)) (node (node (lf 57727649128457) (lf 138546787581992) (lf 57727649128457) (lf 57727649128457)) (node (lf 9224371956933029609626) (lf 945832893064970252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 9002947954557074407474) (lf 974959) (lf 974959)) (lf 1135014320024813612)))) (node (node (node (node (lf 1335435) (lf 131954482479176) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 123156845821996) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510733455517) (lf 1044912086343614476) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326211) (lf 9002920943954426413126) (lf 3326211) (lf 3326211))) (node (node (lf 11476787339) (lf 8855211853688846254096) (lf 11476787339) (lf 11476787339)) (node (lf 12550824107) (lf 1135023662652096584) (lf 12550824107) (lf 12550824107)) (node (lf 16443547845) (lf 8117450179329202356244) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 14161436819) (lf 14362001432) (lf 14161436819) (lf 14161436819)) (node (lf 57729796874249) (lf 5460866824533992112136) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584211023) (lf 1062957271447273508) (lf 7584211023) (lf 7584211023)) (lf 3244397)) (node (node (lf 778267) (lf 1008900880973791272) (lf 778267) (lf 778267)) (node (lf 64327135158293) (lf 1098953083654111240) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023655) (lf 9003074050948594499626) (lf 2023655) (lf 2023655)) (lf 1080971123422527516))) (node (node (node (lf 9463472261) (lf 138551552344142) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943850287122169870) (lf 1080958476622889004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1827035) (lf 8707800028486463782924) (lf 1827035) (lf 1827035)) (node (lf 3522833) (lf 8560280156475442823248) (lf 3522833) (lf 3522833))) (node (node (lf 702640716170477700) (lf 9664315408) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2072749) (lf 14228062292) (lf 2072749) (lf 2072749)) (node (lf 62129454243913) (lf 7748569341049868779540) (lf 62129454243913) (lf 62129454243913)) (lf 3162443)) (node (node (lf 954848892909928580) (lf 10469310492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100949364644900102929432590) (lf 7231790284410349322248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184976) (lf 1062970465587003428) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3506553)) (node (node (lf 319523) (lf 116553870278696) (lf 319523) (lf 319523)) (node (lf 14295802005) (lf 8560199052099731406856) (lf 14295802005) (lf 14295802005)) (node (lf 16846250203) (lf 1062958370958917680) (lf 16846250203) (lf 16846250203)) (lf 119859854393384))) (node (node (node (lf 11208351879) (lf 79167521751056) (lf 11208351879) (lf 11208351879)) (node (lf 62125695672361) (lf 131953073193006) (lf 62125695672361) (lf 62125695672361)) (node (lf 106994141370981130044981282) (lf 1062930883167944724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927)) (node (node (lf 26939175854093) (lf 1134992876326060056) (lf 26939175854093) (lf 26939175854093)) (node (lf 11953868501719538221060) (lf 981902372551442510) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925227) (lf 909818389160312868) (lf 1925227) (lf 1925227)) (lf 3227987)) (node (node (lf 85232590957988797898440714) (lf 9297933718055750565916) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12396716473473078722576) (lf 936823494652755976) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7852679251) (lf 7305793449980110340134) (lf 7852679251) (lf 7852679251)) (lf 878296495001272336)) (node (node (lf 11745419399) (lf 131948912164904) (lf 11745419399) (lf 11745419399)) (node (lf 1835222) (lf 7453151215494289850380) (lf 1835222) (lf 1835222)) (node (lf 16980599021) (lf 1062970465587003440) (lf 16980599021) (lf 16980599021)) (lf 94568939372588))) (node (node (node (lf 79791760605864921497911300) (lf 79169669365776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7852154901) (lf 131953878499386) (lf 7852154901) (lf 7852154901)) (node (lf 1876069) (lf 936830091722620948) (lf 1876069) (lf 1876069)) (lf 3195179)) (node (node (lf 79724123619464) (lf 1080958476085461016) (lf 79724123619464) (lf 79724123619464)) (node (lf 98530627489893313900199942) (lf 1098955282677751820) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429734148749317144620) (lf 111055640854564) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408225)) (node (node (lf 10478164982626875768844) (lf 954848888547295260) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 102158438020455122562727954) (lf 765686706665242632) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 936842186350526506) (lf 68727597867093) (lf 68727597867093)) (lf 117658683621400)) (node (node (lf 32438747504683) (lf 8855220876281263800364) (lf 32438747504683) (lf 32438747504683)) (node (lf 68725987057755) (lf 1098955282677268492) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 9003074055346641010738) (lf 2023663) (lf 2023663)) (lf 107214061289518))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135002774548742190) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 94563235069996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 68725987057749) (lf 7231889365801174908940) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 9002902928456405270596) (lf 8658067553) (lf 8658067553))) (node (node (lf 9195012228) (lf 1008885487810969616) (lf 9195012228) (lf 9195012228)) (node (lf 1466519) (lf 639048) (lf 1466519) (lf 1466519)) (node (lf 7852630117) (lf 1098959680723877908) (lf 7852630117) (lf 7852630117)) (lf 3391789)) (node (node (lf 1812111379) (lf 102262634922008) (lf 1812111379) (lf 1812111379)) (node (lf 126457193447558) (lf 114355585286192) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507057873069) (lf 129749620228132) (lf 132507057873069) (lf 132507057873069)) (lf 3539297)) (node (node (lf 14832345243) (lf 954848890963263516) (lf 14832345243) (lf 14832345243)) (node (lf 133605361361107) (lf 8707628889501600137224) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 9002812842170206535722) (lf 139104664461525) (lf 139104664461525)) (lf 138551552344088))) (node (node (node (lf 1089541) (lf 14228676692) (lf 1089541) (lf 1089541)) (node (lf 11068262641749675245580) (lf 1080958476085739564) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1135030266232520916) (lf 9002812825677532119052) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3293449) (lf 8560235114981610897478) (lf 3293449) (lf 3293449))) (node (node (lf 24740957921293) (lf 783705508053106704) (lf 24740957921293) (lf 24740957921293)) (node (lf 16845856923) (lf 138546787582024) (lf 16845856923) (lf 16845856923)) (node (lf 6912794663) (lf 7674737328758622568468) (lf 6912794663) (lf 6912794663)) (lf 3178821)) (node (node (lf 46731190542357) (lf 16912449560) (lf 46731190542357) (lf 46731190542357)) (node (lf 12175328513094792527882) (lf 7305541231908302716936) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 1062958370958917668) (lf 16175194287) (lf 16175194287)) (lf 3441009)) (node (node (lf 1826971) (lf 11677319208) (lf 1826971) (lf 1826971)) (node (lf 12544308438262509879316) (lf 9002812823478508863496) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693423836756623464) (lf 1062947375842476080) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 94562496643112))) (node (node (node (lf 13221666949) (lf 1008923977362178134) (lf 13221666949) (lf 13221666949)) (node (lf 96218677297294) (lf 95662746697774) (lf 96218677297294) (lf 96218677297294)) (node (lf 12987084341976450695200) (lf 8707908114877520871436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3473689) (lf 9003074085033454960744) (lf 3473689) (lf 3473689))) (node (node (lf 1171471) (lf 9664659472) (lf 1171471) (lf 1171471)) (node (lf 1597507) (lf 138552827412566) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487820872) (lf 9002956945263654748180) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3440975)) (node (node (lf 1237127) (lf 1080949679992406044) (lf 1237127) (lf 1237127)) (node (lf 62128917192783) (lf 8117233999950018412552) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279994892218925104) (lf 765703199339659302) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3416479)) (node (node (lf 1466531) (lf 138546787188776) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 8560235080896750436360) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889492573) (lf 1098989367538040880) (lf 70926889492573) (lf 70926889492573)) (lf 131954482479144))) (node (node (node (lf 7305658333200028598407) (lf 1080943082922508304) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11216124826914795126800) (lf 9298140893534214635566) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1876131) (lf 765693303735009300) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 44533509398537) (lf 116553870016536) (lf 44533509398537) (lf 44533509398537)) (node (lf 125358554259650) (lf 9298239993616737894484) (lf 125358554259650) (lf 125358554259650)) (node (lf 16846266603) (lf 1098969576328445988) (lf 16846266603) (lf 16846266603)) (lf 3359063)) (node (node (lf 12550627475) (lf 1008892084880998428) (lf 12550627475) (lf 12550627475)) (node (lf 131956429430928) (lf 1098953083654012936) (lf 131956429430928) (lf 131956429430928)) (node (lf 7718199347) (lf 9002902911963730853926) (lf 7718199347) (lf 7718199347)) (lf 954870333050617872)) (node (node (lf 57727112241189) (lf 1008923970718318632) (lf 57727112241189) (lf 57727112241189)) (node (lf 104576584825608357357961242) (lf 747674506507878412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703836) (lf 7305793456577180106802) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 1008900885470511148)))) (node (node (node (node (lf 1335429) (lf 963877535123947578) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 1080958476085690412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12839492374438441861204) (lf 8707628891700623392780) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3162371) (lf 8560226106682844512324) (lf 3162371) (lf 3162371))) (node (node (lf 5033271307) (lf 6420241635954756255760) (lf 5033271307) (lf 5033271307)) (node (lf 2023575) (lf 15033172040) (lf 2023575) (lf 2023575)) (node (lf 7852564517) (lf 7748434233061047418900) (lf 7852564517) (lf 7852564517)) (lf 3522863)) (node (node (lf 10403094675) (lf 116553870278680) (lf 10403094675) (lf 10403094675)) (node (lf 40136939708425) (lf 1098987168514957382) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399416036) (lf 936846584397053988) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342691)) (node (node (lf 990878240020267148) (lf 837764092583575592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8929206034056095482002) (lf 891787497708060680) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 134706416615636) (lf 8560181056392919564330) (lf 134706416615636) (lf 134706416615636)) (lf 878296495806578716))) (node (node (node (lf 4630585349) (lf 16107462768) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 954857687056285740) (lf 130303739125901) (lf 130303739125901)) (node (lf 1135030266232471708) (lf 8707745985290935238668) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3244301) (lf 8707908146763358076998) (lf 3244301) (lf 3244301))) (node (node (lf 9887652997286160605188) (lf 79170072281104) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1126002723126591642) (lf 15033172046) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15638257831) (lf 9002902902068126203924) (lf 15638257831) (lf 15638257831)) (lf 3293509)) (node (node (lf 83418980732527781374738436) (lf 116556286296088) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 128656485138570) (lf 8707493781512778776584) (lf 128656485138570) (lf 128656485138570)) (node (lf 1974385) (lf 990906273405468708) (lf 1974385) (lf 1974385)) (lf 3539313)) (node (node (lf 2214830105) (lf 1135002771930857512) (lf 2214830105) (lf 2214830105)) (node (lf 14295916693) (lf 8560172030501967134728) (lf 14295916693) (lf 14295916693)) (node (lf 8389615675) (lf 945863679390810160) (lf 8389615675) (lf 8389615675)) (lf 13086818344))) (node (node (node (lf 2617434119) (lf 1135026963804553306) (lf 2617434119) (lf 2617434119)) (node (lf 26941189365801) (lf 1080959575597318190) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709958095056) (lf 81367081975828) (lf 123709958095056) (lf 123709958095056)) (lf 3375389)) (node (node (lf 9731956875) (lf 9298239956233342550032) (lf 9731956875) (lf 9731956875)) (node (lf 680003) (lf 131956428636256) (lf 680003) (lf 680003)) (node (lf 108807751488355205353373736) (lf 8707908119275567382548) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3211601)) (node (node (lf 1261021641035644936) (lf 774704902646890524) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 53331750363153) (lf 747672307484622856) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057856721) (lf 891803990382477350) (lf 132507057856721) (lf 132507057856721)) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 14630469672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16577650887) (lf 9003056017858387312648) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025499227619420) (lf 1062963868517138480) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 783720904101576748))) (node (node (node (lf 40133315338245) (lf 6346382602065745772560) (lf 40133315338245) (lf 40133315338245)) (node (lf 7718002739) (lf 9298239972726016966702) (lf 7718002739) (lf 7718002739)) (node (lf 1892515) (lf 8560054943508725055508) (lf 1892515) (lf 1892515)) (lf 3227943)) (node (node (lf 82209907429036952849072140) (lf 138546786926616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1026937276495052932) (lf 1135030259722158176) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 936842186350477348) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 14698373275) (lf 10469621788) (lf 14698373275) (lf 14698373275)) (node (lf 50033618231379) (lf 7231871349203642138632) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 9002947947960004640806) (lf 16443662515) (lf 16443662515)) (lf 107212852920344)) (node (node (lf 26940786647049) (lf 1135030259721961512) (lf 26940786647049) (lf 26940786647049)) (node (lf 9224371956933029675210) (lf 882782497342259212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 9002902918560800620594) (lf 1056863) (lf 1056863)) (lf 94568939716652)))) (node (node (node (node (lf 1335431) (lf 589859) (lf 1335431) (lf 1335431)) (node (lf 59926672416811) (lf 116559775957036) (lf 59926672416811) (lf 59926672416811)) (node (lf 139103322218715) (lf 891789696731316236) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227907) (lf 8707908145663846449220) (lf 3227907) (lf 3227907))) (node (node (lf 10403029131) (lf 7822194185559232315408) (lf 10403029131) (lf 10403029131)) (node (lf 11585104751532957909034) (lf 116553870327880) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15638241477) (lf 7305793440084505690132) (lf 15638241477) (lf 15638241477)) (lf 3309873)) (node (node (lf 14161207443) (lf 138546787188760) (lf 14161207443) (lf 14161207443)) (node (lf 57729796874309) (lf 1098999263142862940) (lf 57729796874309) (lf 57729796874309)) (node (lf 1135037413930598572) (lf 936856480001851428) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309929)) (node (node (lf 778273) (lf 954857684640038952) (lf 778273) (lf 778273)) (node (lf 51132995624981) (lf 990866690986606600) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 8707800044979138199594) (lf 16577880279) (lf 16577880279)) (lf 954870333855924252))) (node (node (node (lf 2483200005) (lf 123158389325902) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349415) (lf 8855419034664868462636) (lf 26941189349415) (lf 26941189349415)) (node (lf 778327) (lf 9002902897670079692812) (lf 778327) (lf 778327)) (node (lf 3408145) (lf 9003002010946742485066) (lf 3408145) (lf 3408145))) (node (node (lf 95117487743109) (lf 1080943082922901520) (lf 95117487743109) (lf 95117487743109)) (node (lf 16980074669) (lf 117661971955796) (lf 16980074669) (lf 16980074669)) (node (lf 16577781927) (lf 8560199058696801173524) (lf 16577781927) (lf 16577781927)) (lf 3227975)) (node (node (lf 954848892909928580) (lf 774704900767809564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 61028197556295) (lf 6272559592575707807752) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722499121) (lf 1044950569250865188) (lf 62129722499121) (lf 62129722499121)) (lf 3424633)) (node (node (lf 6509830169) (lf 1080966172666970152) (lf 6509830169) (lf 6509830169)) (node (lf 16443482325) (lf 8560181037701221892104) (lf 16443482325) (lf 16443482325)) (node (lf 16980599003) (lf 1098986069003108400) (lf 16980599003) (lf 16980599003)) (lf 13086867496))) (node (node (node (lf 10134560903) (lf 123158389522528) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688745) (lf 117659421818926) (lf 62125695688745) (lf 62125695688745)) (node (lf 876647) (lf 936830091722522644) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 11745222791) (lf 10469212184) (lf 11745222791) (lf 11745222791)) (node (lf 1728707) (lf 138554572243056) (lf 1728707) (lf 1728707)) (node (lf 15638249700) (lf 91262686642212) (lf 15638249700) (lf 15638249700)) (lf 3342673)) (node (node (lf 3959660571) (lf 7895981168451274506268) (lf 3959660571) (lf 3959660571)) (node (lf 12396644407632502259728) (lf 882780298319003656) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507124957392) (lf 1044926379994775590) (lf 132507124957392) (lf 132507124957392)) (lf 89619861667856)) (node (node (lf 10846892702916925472774) (lf 16912449576) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15034138836) (lf 666609713886167052) (lf 15034138836) (lf 15034138836)) (node (lf 139105067245805) (lf 1062964968028782640) (lf 139105067245805) (lf 139105067245805)) (lf 107213927022636))) (node (node (node (lf 40134926016521) (lf 774698303698042896) (lf 40134926016521) (lf 40134926016521)) (node (lf 1089973376418857106) (lf 1135009369000837178) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990851) (lf 882786895388868628) (lf 1990851) (lf 1990851)) (lf 3457321)) (node (node (lf 114908697059469) (lf 94563234840600) (lf 114908697059469) (lf 114908697059469)) (node (lf 56630687948871) (lf 1098953083654234120) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 97859890708516) (lf 1941613) (lf 1941613)) (lf 3277149)) (node (node (lf 10477894764999764770828) (lf 131951865233436) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 102158438020456222141603906) (lf 8560036922513145774088) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 882798990016774186) (lf 16309182643) (lf 16309182643)) (lf 1335320)) (node (node (lf 10920940892388331929608) (lf 95669054717996) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 9224371956382669815962) (lf 990868890009763852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 9002956961756329164850) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 107214061240366)))) (node (node (node (node (lf 1597579) (lf 13087211592) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 131952938975276) (lf 26941055082509) (lf 26941055082509)) (node (lf 139103053766813) (lf 1062926485121531916) (lf 139103053766813) (lf 139103053766813)) (node (lf 3350935) (lf 8117504250012521594950) (lf 3350935) (lf 3350935))) (node (node (lf 13624270987) (lf 774698308798349328) (lf 13624270987) (lf 13624270987)) (node (lf 12550824091) (lf 1080987063388209224) (lf 12550824091) (lf 12550824091)) (node (lf 1099008067021611204) (lf 8560172037099036901396) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3473723)) (node (node (lf 7748434236364146507923) (lf 14630469656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12101532530700077023240) (lf 630578717038575624) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7584210991) (lf 1098986069003108388) (lf 7584210991) (lf 7584210991)) (lf 3309933)) (node (node (lf 188431) (lf 1080958476085461032) (lf 188431) (lf 188431)) (node (lf 64327672045637) (lf 7231925392399170682888) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023639) (lf 882803388063301680) (lf 2023639) (lf 2023639)) (lf 107212853674012))) (node (node (node (lf 10000343173) (lf 963886881576763476) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 9298239971626505338924) (lf 96218744414351) (lf 96218744414351)) (node (lf 1827031) (lf 9002947933666353479692) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 9003002014245277368400) (lf 3326229) (lf 3326229))) (node (node (lf 774698310208405636) (lf 116557896908816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2072733) (lf 138552693194836) (lf 2072733) (lf 2072733)) (node (lf 66528037642313) (lf 8117504222524730900500) (lf 66528037642313) (lf 66528037642313)) (lf 3195211)) (node (node (lf 116558702747780) (lf 85767141785628) (lf 116558702747780) (lf 116558702747780)) (node (lf 1712209) (lf 7305577260705321746440) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991999184944) (lf 1098999263142838308) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3187075)) (node (node (lf 352291) (lf 117653516124200) (lf 352291) (lf 352291)) (node (lf 16443416725) (lf 9002920909869565952008) (lf 16443416725) (lf 16443416725)) (node (lf 16846119099) (lf 1098987168514752560) (lf 16846119099) (lf 16846119099)) (lf 123156241842216))) (node (node (node (lf 13355835527) (lf 774698303697911824) (lf 13355835527) (lf 13355835527)) (node (lf 62125695672337) (lf 11677925422) (lf 62125695672337) (lf 62125695672337)) (node (lf 1892581) (lf 1098959680723779604) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 26939175854089) (lf 94560953106456) (lf 26939175854089) (lf 26939175854089)) (node (lf 11953940559313576148996) (lf 1008926169741606990) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742795) (lf 936839987327189028) (lf 7315742795) (lf 7315742795)) (lf 3277139)) (node (node (lf 10537361555) (lf 95667980976156) (lf 10537361555) (lf 10537361555)) (node (lf 132506252353681) (lf 945830694041714696) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852679219) (lf 8560172046994641551398) (lf 7852679219) (lf 7852679219)) (lf 107212047974416)) (node (node (lf 15503581351) (lf 138546787237928) (lf 15503581351) (lf 15503581351)) (node (lf 1835220) (lf 7748299120674179547148) (lf 1835220) (lf 1835220)) (node (lf 16980599005) (lf 1098999263142838320) (lf 16980599005) (lf 16980599005)) (lf 107213927071788))) (node (node (node (lf 79791760605869319544422404) (lf 9664004112) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7852040213) (lf 12483231802) (lf 7852040213) (lf 7852040213)) (node (lf 7315726437) (lf 945837291111579668) (lf 7315726437) (lf 7315726437)) (lf 3244331)) (node (node (lf 936828446616682632) (lf 94566053412888) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 98531217785703672605851654) (lf 1098959680724262932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314407980) (lf 114354578391076) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440993)) (node (node (lf 86322065875085) (lf 981870486714171420) (lf 86322065875085) (lf 86322065875085)) (node (lf 102158438020456222074355730) (lf 7231889363602151653384) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389599349) (lf 1044928579018031146) (lf 8389599349) (lf 8389599349)) (lf 117660831105048)) (node (node (lf 90067113590792198824411146) (lf 9297942734051098345516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332555816989) (lf 8560036924712169029644) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 7674737355146901635140) (lf 1958111) (lf 1958111)) (lf 963877534318641198))))))
set_option maxRecDepth 524288 in
private def p25145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8e38286ba8c931c1432440078d46001a334c6a30cd118ce35186328c531a8c314461b8df2186a36ac6f90da918c637c86308dc31be4370470f8e561ca2364c72b0d911a2e395868a8cef1cac33b469b8e721a6a374c7390dd11ae639c86b88e1b1d1c3a246998e8e1a62343c7470d0d1c263a787088c3b1d3c30e46ef8e9e1bba373c74f0dcd1b163a786c48d3b1d3c34e46f78e461bda0aec73102b91bd639886f48da31cc436846c18e621b0234ac7310d2918be398862e8d9f1d0436746938e821a4a32fc73f0cbd183e39f860e8db31cfc36c45f78ea617da385c7510bed1c263a685f688bb1c2c22e465f8e12117232ec70f08b9196e386845c8343197c0d0464d8cba068230ec65b03410576326815c800f1874003461b8c36001a30bc617000d184e30980068c1f183c0034651836610cc22486fd0e8e19440ab81790e8a16bc2e786fb0e9e1a7413e829985860a6214dc2c305350f1e21b83c6879310dc1e4433d88720cf2192c2cd06490ca6166832886fb0b3c1be4f2f8866111a221c43308851116219844485df0b441774f13887a3c4a176c2d105d904fe21e813e9c970b447254ed589c63b5275ac2d51d690e3e2bb838e9cff0b2473f4f2d80b63a2273dc1c71cf53aae16a8eaa9d3b0b2c74e42eb85a20baa752c43d1d49399e0228e5e9cb7125c733441f883e396a738c0471ce1081e0e28206841707141054209838a08221f7c43d07dd0ba616882e885cf0b44173432d85aa0cb2195c2d5065508360e2820c87a710fc1e94277838e09da107c1c5041d0c261698308860f0b4c183430385a60c0a182c2d306090cbe16a832e86630b54198438d85ae0e321fbc43d07ed0fce21e83f287e310f41f843f5887a0fd2227c43b089d39ae0228e6a9cd3011c7344f2b892a162a794c5270aad3c9e081805d03c13c960a68f238dfe191639c864481d306c405380e9033605da790c52704953c7e12380d701a6020278ec03905c13c6e235858a8ceb1ce433a46ed8e0a1bb278cc5270aa53c5e1dc813885df126c1774f158a0a142423d4f1382da04fa788c601048a06b2787c0d701aa0092170c2c905c13c36236801903c13c2e0698e729e13055c0bc4f078926135a383c60b081238540d9870702f21966352865887cf056c2d8836f07cd112e219844a85db01041764f05895e135a781c5250a4611ea780c6ff0e6f1ce439b4e15886606cc2048446999b333470a839b1c893bfe2fc85e69dfb36dc643839b1bb13bee3e4878500e61db277cc9c5122a01cc45c46838d461a0a77bc0110032020277ac4b7096618021c5c2d702260e2a779c2d707153bc638b86278df2189a777c03f010d3bb616984ad060d3bae6df8dc706663742774ce071c1a0ccc7084ee788ba076c30f870e9dcb180c2bf85ce9db73b6c10144cb8906132a771c2491dc314ac294847a85bb0b2416e4203837e02341014edf915a258c0538a049dbb0c6c24182e09db719ec3154ed98c0a173a76bc0351da53b560df809304053b4e24482e28d5f1be43574ed1877e04e415f858c9d9f12642f0858a9d9b178c765c3b70b1918fe351863e9d9311a423585c09d8f118423185c09d8b04b40bc4ec381a60402760c2c909120b7a75fc67b0cc13af604982009d773aec247848b1c353aee68e84871a3d3ae60f781e919b1353667c81e51a990e3e08e838e8c47188c3544eb7805e0b7a753c2d31d4d3ad60b2816106591a263a786889d67313c0f28c609d631bf4757c7470ca116ce2da85b308f53ab60698102818b33fc6a981e517250306060800b018907860e181e09d57026c1974ea9892a134a753c05f06113a962dd838707e51c0e38287029d47148c3004ea1887a16fc30042eb808e0baa74fc0d301f93a76253805306013a6e0e78e9980fa198c311c7410c453a5e29385549d2b16e43004e938e3a1992748c6e70e9e1902747c1f3039d3a3601480e301553a2e0f88213039d3a26232845f060d3a1e26f84fc9d0b015c02a8e83854606b2740c6ab0e3b1cc438e4e7f891a00e41d282e29cfb15243004e7b8aea16fc13b40af82ea02ba73cc1430b2a05442d38e778c921c1439e4e75877e04e2739c527049904fe2db83f2827304fc00681388d7b1af4110821f165d1af658f822316c9022e04c80ba8113022c00480888a070b5435e44ff8a06114c27f46bd89ea028c197445788ae1322339c10f021a06b2335ce730cd5187e30f86728d671cfc35e46118c221aca739c73f0e2139a61688e688cf71cfc33d46df8d6a1afa30cc6190dbd1c4e25182fe8c2b185438946b58c2a1ad2738c2d1077a0ba2737c6bd0e7e1c6a336c7410cd939b624a84971a3d39a624e8e689cd70b4424b82ea9cd30f041764e67877a399616882ec9cc72fbc24b8bf89cc31cfc3354e5f85a20baa33fc7310cfd18ee38085198e5618ea28ac51908c2145272ec147028a009272dc5b702ca0fca6c0c5550926155a2c8c69d0e9e1d0a074c0a701d116362c884630b1930166078c05044a3602607c221043e084c6074e5997d6341c10e8ce89caf3514684822317f9395611282211841073e0dd81ce9ca720ac1b788289ca30f8c4154e4d9c9a393c54783531159393e1a68343155d393656788c5069e2a42725c04505dd39267248e4b005200b45e94e4b9c922ccc0198b1c9c9300ac0188037163d) (q (ReplayFast.packedGroup 6 0x403e505780fa3bc4264505586660bfa829c4a309911b7e36f83269de715b477950518312030a827c02f05c2188c03e504d8a9e134276ac4e30cba3b52825c4690a2d4126234850ea08f1b2437550458286046c821ce77029941062748eaaa07f013403f503788e2162a379c08d206d1ae604680aa8a63128c18a804d0cc2199c33186110c4e1854379807f00fa13240da80cb0a6a14c435c503d89ea028c107503b89c60c9a81cc469065d1ad635a8612a06f186c3335035802602f2819c05b061140c624e82e6a05f125c811502d892e392a72dc0471cb540ae226842e8c5f18bc3325029892a163a265c30d0946132a1c5c3cb0715409e1e584ad06114096089813a85db12741dd82eca047010472f50218c76400280fc2c30b5e1c2216dc03b05b63da67b481cea03b33ac1868ceca03707140e182489f0315d47c045d18b5e174280cc44d06c5405e24e8e66a02b0d7c22750138b0a161c77050118b2a1682807cf010b513e0e0668f82a01b17f42a9500b8b2a050c1e44fb98372032c7dc844aa01305bc2df83f29d6f181c75b5007836e01d41a78f22a00b033c06880248533055c2d78298a00716741494f8d83720d247c6500183720d3c2254fff85663dc21e3c1430b2a0f1a7fecdbb061e36ca7fdcde1179a07bc6a04ff989220b827fbc6ff0e021cdc38785a70bea14f27fac0791731260e1a6834113053fce1a389689e873d0c7974ff19fe208941118d049fe330741108bf89fdf35046f0821f188d2a062d785ad15013fb625f89f49fd705241e94fe98b5a3ae27f3c1b702a1046e2ca85a2822f046c08b81ac9fcb0e041ee4fe38082021a7f0c2231a793f7e493840b11ad3f764eb89b31efa24f27edc00b0026021a4acc94512b209744c44fd98c163dd60db8f749faf002400980c29fab10642274fd381323f46275820a9f9f082c04e809902013f0e5688fb195aa3e261a68a929ecf15bc2c7465384b6029c5f544d989b2117c26d464f819606c41a484490c7603ba326c0d71f6118760dc8f6701e1037e0d8812500ea3e240a940dd82ae0b0c0d880df02ee0374070814b8c9a19140a540df8ca6193c322861d01be052a33bc6771f862b527e6c4990b153f2e02581da9f9308b428a4fc7848e06a41494fc589e608327e1c5c305761454510825f09f228844ea8fc18392341a39cc365089d19de4638ad50b8619dc15880c10a2a3ecc4bc873914413efe2068abc9eaf3d5c0be46578b5e055c14c865702f119de56a897913aa09840d8892514fe049403985af02ae054c54980890c82191c2618b390d3a19dc0fc8e7505323ef613d8b9c9f772b4420589788ca3181c3284fb986763ede364870082bf057c098818e9f6b101c0db8eb681d7087c0754fb384c2097c4d04eb79e5e3adc2e74eb98c0e3ae27d8c1dd04993ebe16b82d507e13eb60cf80f09f57005409a4f379e6e05da7d4c16903591a863a5817a8caf195c3504f5582ae16bc7aa817a9edf054c7b780ea9f4f19143264fa58e96173a7d1c0430175194620586509f430b7c7cfc0ab1f3b18cc3584f9b8c361a027ccc6150d513e5e1178e969f2b00fc3a980249f273adc7974f91834a040a7c7c04105d11ae635c833a9f1b032c07745438196150a7c5c15f02c2009231ec4c300ee18f27c4cf6f01e13c8e2258f2302a53e1e31987209f0b165c3004f838a420cea7c0c5710c013dfe290823c9e67185433146b99e6603ba18fc6b9063d1126205860708913df60ab85af05353dee27582089817087c6054f79889e06347614f7780ea03c27bac44b1e4605427b9c04505d13dc6123824d0a5208327b7c6450c713db60bd8f6b9d5e1bf42224f698cd21ac27b3c63b08953d96066833c9ec716fc1fb4f618ab208c40824f5f8a1611ea7aec0b7016600927adcbf31816084c60c4f5981a2040a7abc6530c8a05327aac5d10e9719643a54f53844a302a32ac17b0caa03ba7a8c05903c13d3e10d8d469d733ae42244f4d895e07827a5c49b05cd3d260a18150884b109422745ed82de16fc1fa4547824e05e22a0c5470bda15027a3c0d304953d160ba8c829e873ac40bd4f4181a63c8279fc51901e13cf624a84d69e77055c0bd4f398b6e0fd279bceaf0c853cd6179831e8e071c0c3964f338d8a18d2102c0d3040a3c82798c4ad09ad3b7624b82e68c7b03c431e85448cab146432a4ed38c321ab275ecf2f1d73174475bc70d0df93a8e0f68d049d170e1413b4d4d8d5e196a32ec6830cb91d4e02a805703591d4630d865a8e5f124c269454381de150c31ec63d0e5d1d3e06580f08e9b33e42468d088e8f181c3a2c40b1e5d1d061cc8c768e7f2ccc1ce8b668e7313e40538c1e8e6304742bb82768e572e6c2448b8c8e533ae46a644478c16111a057c031015d0f9e21a83e68e4700bc76e45b58b6a3a8a389c2c91da51c161648eb68df3138c75e46f385961c4a352c4851d1508f6162823c840306fc10044498866112217dc2cb05f50c06165830083b706f40ed41d9837a07620ebc1bd03ad0c9e1668326852f0b0c14b41ff837e07fa16fc2c905bd0b6e16482da85c70b24171437b859e0dea17ec2cb05f90bfe16582fe86ef0b3c1bb437f859e0dfa1bcc2cf06f10cee21c833a8d1f1a94347464b8d4a192a31ec6a50c79068638281a08caf1c1432b46cb8e0a1b2a35dc7050de5) (ReplayFast.packedGroup 6 0x12140e7827903ce2e9c1428b7a85eb13a419742e5841611a40f0406d808a01040238027001a002c00482d908fa118c24e849b05ca125c0368371073a0e5417a8bd10e7e359c59842f58012002c006802706e20e741ca845918960e7423e839717fa118422f846305ea159c3098c2685eb31140f984bd039e198430886670c4e198c30a8427186e0c241e286650e3a1b64084837f07c209e417a8c26884f416c3618c3e85eb0cc42138c39089a0bd461f44bd8422086c608820d053a35aa22cc009001600340138371072e0e741ca84591a8a34fc72b846108fa12f41978d2c8de707d468444bd89be12f4319872105ea13f469a852f0d6b11341b044bd811e0dd474680db203234d222cc009001600340138371073a0e54230847d08be116425e832f1c7514c613c8dfc897b0e7425e821f1bc912f6047839d03e606ec084802700120b3c0e786610c1e01341838e3288b30024005800d004e0dc41ce839503e611f411281cf0cce189c318839d072e118422f832f097a116471b8ddf01c20dd225ec1050ab212f41ba8dc71c6a14d418e88b6897b03840718dd088b31b0c35a8375060e38721cac10908c611f416786f286eb023c055437188c611f463182cf08b2118c230847d08be14c41b884bd06ea118423e845f104a07cc11281cf0cce189c318832f072a41646584395872a32d4361830719491b0e18a804d00fa1ad606d9018897b0cbc65c437186e2334c62e86b509c631c425e86828d6b1ad433081bb0aba0b3c32f84a3060e32b235ac1f30ea21a0e13d8c9286e31a0c62f839518b20dc436186b30c661c6c26f808f0d6a0bd428080ad18ae170c0b9902a8d6b088c627437189be023c167832906de0dc41838c5309460c540268301102e1ad2341c4df011e07cc11281cf0cc2199c33286b30c621c741948e8d015602b427e850107c2100406d81730a5e170c1b2842d197d14c623e845f059e2f8c5e98be5037607cc2ae8b1d0cc2199c33186110c4e18541838bdb0946416c32f84df0a610bd626f853309f901b6230847d08be009c006800b00120b3c63782f50d0601b45f18bd317ca06ec2ae8b1d0cc20cbc5ee84df0cbe128c1838bda963b07cc231847d04f6073c5ec821b097a2f52036c45f00da0c1c6018cac8ea3073c10c8c71097b0a7413b406d88c211f422f8751163a01b41bac32f197501b60f98225039e199438e86670c62198435981bb059e023c26f806d097a0dd41944b1d83e608940e786650e3a19840dd82cf0aba0cbc25e8c03163912f626f865f09fa12f45444b1d8aba07cc11281cf0cce18c433086d9194a0c241e2837b000a2c72213c42708520ae413b4b1d8156038463d4825865e31523a8ca89062a0c1c6294683859e11665a58b33169a2c742ae84588c3f09dc14a829d1b262cda22cc1bb08c611f413d8b3b04ee0a1414a829d166a2cdc25284e10cba364a17ac46308c211f422f8027001a002c004810908b2157430f827f16ca2c7c17a86e30d0609f45aa8277052a0a746c98b5085eb0b3c1bd837d078a0f84184833116b22d6c251808f09be2a2441282f50ea1187e231847d17da187c13f827d1a4137ce2518315009a0bfa690c45f15120c541838d0c864f023c26f83269a2709f46894cdb89460c5482a461f84fe187c2ae810908c6118423e845f04ee07b460182cf1be61a04370837b06fa0f141f083090662336a30fc45f08fa09fc2ae810908c6118416782770c3e1b8c1bd837d078a0f8418483311806336e14a8d271a420a1414e8cdb19da2094252821d1da9187e341861f1aea37ce142829519ca364c14e8cd49b27138410e820298070c545444bed8aba0b3c6018bec9aeb12947e54c0384fe09dc5fd8285053a2f9c5f481bd094a07b402584e11dcd2fb613e827f17d91166231847d004e003422c8bfd1662300c6b5c279184d300e5fe8613189519b618e85330991184e0f98277050a0a746018c11094a012c10d81db20de073a22cc10908c6009c00682cf08b235145e881bb03e609e46fe8277050a0a746ba8d9d094a012c04681db0cda184a22cc46308fa009c006845916ce359e1128279174e0a1413b8b7b052a0a740f38ebf171101b6047860f015601b4544445988c6118423e845f001211645448315060e34a222cc109004e00240dd822503e6073c330827908b2012c02683071bde0a146b344598db23984013800d00160024167860f011a023c6f9827715120c546c98309078a0dec1bc845907c2076c19882851ad5364e14e8d929be7002c1978df298df118c23e8027001a0b3c631810918de1bce7238d4318922f3c11281bb004e003413c8dfb050a09dc6b9829d03ca012c6cd86f3039d31be013800d18de09fc6a04c6f88c631bc13f8e6298df0424167827f16c609f46888277050a0a5414e8ce319e206f402584e1043a02347cd820298c7333c6688c5b16922f84112827b192209dc1428295053a318c63781e51d7f13840e78ebf040541de2cf8feaa0eb118422f830700260cba839c033005a2c92337c6950cdd41c600d80c2a0df19b4331506d8e66169a835c01b017d41a62b6858ea0cf042c2b3837ca0cb138427e5063802602fa830c00d003602f2826c4932099417e11281cea0bb0f8c194505b863a128c02684c900fa0d2c17f4e939d2613f282ac04d20a9416618e8e8d01c6))) (q (ReplayFast.packedGroup 6 0x31bc13c827f1be931be662827b1919318e631827b04f232ba631cc8b04fe37ba62acc551bf609fc6484c5584f609e46684c3f86360c3c7104c39863a0c4c7014bb598722f0c1868bb498730c5c1858bb6986f0c6c1878d62984f069c601cf8104ed1dfe1d68fea8efb1df43bf847a97db32fc697827f1c7d2f76065834b0a3a0cf25edc09904192f562fd85e6968310f47d44b3b86be0402599c15916652cde0d98178966706cc0bd4b1d8c16046a57dc30d1e392bce1fe892695cf062404c822b1f45260e13080f092cb15bc2c5445d8dce1cca1f2c3e307ca117249ac9ed06822772499c0410b89209673086208e7f010c39f481788e2118c28b46138132184a39fc18902691c6e04c820a8e0700ec16f46e38b022b9a370c11102691b760198485043e07c40e742ff86660bfa361c31b0e091b06252804b03da076233fc4851d1d18fe24281ce8c5713ac10642cf859e0e6439141db9cc2076a30fc1ed1ae9186e005820c8b8b016404342ef808e0bba2bac3e320cd15c6088827685ff014c25382fe8ac33c042d3455b887e04ba2a1c45f209513a624d8e6689b70f8c1c98ab888b7126c22ac3b505cd104e2b7827687c31cdc2d3438f80763da4171437d926a15fc499437b819a3dfa1bbc7030a890c967ce837485f30c14181800908be397a0eac6b10c52075481f420385ae0e3a0ffc43b087e0f720eac6a90c2a1ac431486a70c22128c82d8df3009a132403e851d04be06d42a1412f80b60c12085ca1d015b0ff450d40a984620302036c433080e15f42238f010b45013e4c18ff312c9001e7cc84c880070104023800b08b202b40ea800306e20a145a78007065e2d6a003c1bd0082011c59983b516c205d4084855d0722009c1678323011e0f8c22d80a90dc61b7419f863f000e1bd4097804f082610442e28f74800702b413f8002800b014c0ec4003815a010402383710016011c02081d50406000c056848f0aba11641c88027000a073c33086d906fa0f841988b4107c60be2001c0ad03aa010402380270016042c0848b3b00061984101848f039e001659c81e30649000e005804700820754084810b1676000c0568459001a19ec73086b30db200145a5861f08d601b41988b4109be0dea036c55d072201b4020804700120f841bb83c506122cfc26b828516922cd425181e703b500160848047008202b40ea86b30016042c001800503fe17945a38455065e2d0222ac71b08b907fe02380411cc219ec5798b3b00da003428b850f03fe2ce42b885751cfa2d240f8845503b60c9222ac4a5064b0a1459a4203842208643098b3683ff08441ca8277166e2ce414a828503fe08dc59a41d5815a11640208047004e003426e832503aa042c0848b3b16662d0410186610d660dee22e82f9876a2d1a101c48f08e209dc14e8285166e2cd410c81cf03c62ce20eac459015a0c9423884dd0aba0e440208047004e003400482cf08aa2ccc5a081bb091e023c17c866106e209dc14a829d050a2cdc59a82190406073c76a868103aa186a17cc46909ba0b3c36c865f0c1e0dec1e282f90e7d115622c80ad04fe010419284dd0aba2d6c22d86dd0d82115422ec08f20b9116e1c8804106fa0f8c22a4325801200340138047008201b41c8832488ab0ed45b04325864a0dc61b8827b04fa2cca1b8cb3b04fe2d52192c4f509d211c4234855d059e09dc14a832516662d945a88109037e02346c98681050a1b8430d8b4f06f6014c1e2830916b10c9627a84e908d213740dd827f091e2d2c59b8d93050a19fc59a845d094a135c5a440ad80da0104023802700162d345b380ad177e11545e88225064a19841b88bcf065e11a426b43258082011c5a6810916ce11641c8845517a202b45df800d001619ec36c8279174e116c19883e106fa156c192445b88e213d413b8b89052a364a22ac041015a2efc5b38047169a042422c839100da0034005836d09d20cc41f084550cf61b641be906708b6156c5d386c3102e2e24101829504ed115622c800b008202b45df84e906620f845b381bb008e2d340848afb072201b4013800f001a0b44167836d0cc209e45d388171cf61b0c1b88bd517122f3c22a808d06fa1b8c003856108f615c4229ce7d09b50f9622d837c8653153c2878469209902b6005804116ce011c5a68279174e205c1f28bd1011e06ec22c806d004e003400480ad17aa114c58e862b0d660ca41f18824963b009c0208459008e2d345b3800b04f22e9c40b808f163902b60478afb0cc2199c33d86b30c6202b4055817302ea036c5e584bd1712138c10186f906520a5411a83e102e2036414381ac97ab09e45d381cf173a0a140f18b7a87cb023c0208047169a2d9c22c806d004e08941f28b1d815a05d4412c3b51795158625784ad16f6014c5dd43e589be122c112808f03762bdc57c82cf0c5618cc31886b30e42199c193832909fa14041b883e307ca14bc302851d1db22f3c26a874309421c242b0865a864b09dc14a829d0649205e108822504322f445c4875189d6184a192cd93171102a60848b5d16b62d84047817507c60df437186dd0c661b0437a80a9064a0d24208473f86122cfa38dc4dd09c62cdc116820d053a09ec59d46c389d608b425e90090419184e14e820c897b17941ca445980da0b9a213c5b707dd0e56275822d0a2d0dfe275851286e3) (q (ReplayFast.packedGroup 6 0x4a415a82b3035a05041148ad5214e248a114caa512d2244c0d78125029a190c75786870d3205f411485c9050541ee83d81f521763502844c1d513a534f603281e0969f2d3c0f58b62926b24d44e141d588c2117c296833b0cf63fac69e846108be3ed47538bdb01320ad415981d5008a030a0eac0a504ba07545b2c4f913ad07565b2908903a934f6843845f0bfe3b648478d3d20f633cc05280f7217a0754022908d2145075623e849f1d9a3b440ea433b867619ea860c5fb0bfe17f41458f10a17f316c29a8c5c9a7b117c76c908f0a7341ec844821719e20c5467641d584ba350468e8d271a7a317429c802f0742075457d433b86ca0cea679ce850a6a2fee679821517f542f629a90bb842e33c285ccd330cee088c5ed8bf28cd719ac264433b89b20cea840c71b20f72d9410b8b509a471254736831916cd2fa6111821717d11b8e1b88b6686770cec45b90b50dc62314520c25b068a2772371c45f16ba34c433b83151db23a9c69146779a66085c677461796ba420468b433b89b2421a0d0c5fb148105762bf86e28253069483d8246820f2eec5e7830d1765024633b8af080d715fc30180cb087206d42d1873d0e66192436581a1203e1c240a681510676041c04885ad024a04a4035815d0c2d42de0b78165058142d6462825114b942ce03183d1061142a614f8276a12b2ea445bc9c304b622da753d0951d4d4276854909d116d42a612d89c3213b0da41838ba89d4f17fc1848ea700264272661d0a9198542562ff83d1194a004c06b90949757327c5d58cd0a15314ec29b8cce9987330c29a8cc09f3704ac2c08cd10a6a334a78fc12b0b020a0a723c4f90afe391a6f9c6030afe168a33dc4d91f3642a40448a3d133e118422f8a0f098a19ec4fe8f5119c608dc6788d3b9fb6082a33dcd4101b608d406982670d2219ec6f98e1d008200f469d8bf89be73b642e28cf1007a37cc5fc4def8bfe00f40408def1e3d42c623090af88be14b2856c05900ae0a4a854cf9b09b242a2855c60b036e112a854c8fd147a267c50790a780f213145b150a59a82349c1868d1ca12f265c13088968cfb1a4c33e488fa12e095c130888ea1470a2c0d64ff380863fca478c8f104ae237a7cdc4d91f35428680f8732a13f0494822509d80c642567b88e83048d422e11a852c9f37421c230845f1f36425429a808901b603e407d8bf91a7601042e2852d1c3b021c2ff801321161d4a69dc49f1a363b347688d3b18b60e840578f9d1c39422e8458fb4a12b350484a84c3132542564c884c114213e6e84384650bfe3e6c29a8b63212a3fac07b8a052132346c022908d035a397404c8cf10516338c7da81e9213708dc4c6509981ee118422f85ff061e349484783030a5a3ed41e88e8317b5425e43b8259131942561b29086a12701d403c88769f3735045b281f51f35421e8498537210d424e6a0853b1a6542461da8f72a11f0194183508d812e060c061508b85463dc2844cd4120de2d92843c5351a6142160058f22a107264413088908d8f0384449431f863e1b1a840c30f1a4541fe1878a04a0fb0f741ef83ab20ed41ce4ca907313214066230845f203141ee15180a11ee141e6151820ca0e70bcc4cc506f862a349a2b0c60b0ac1419e62480e1179d41362fd904ca0bf217c13088dea0bb0acc106505b831604e282ccf250895415617983c898470ad413b489f9f66227a5f0cc4917c209f4611504d8b0215fc5168a41147d412e33d86f89fe317ec2bf8ff1147d40fe2ff81890ce719cc09a502b835203f280ccead0a59381618a831b1c093bc6778807c948310842f34a31948219dc44f4a2f946215fc5174ff3831204d400d80ba9eaf04940d78f569fe3179c0c680c08ac315842254955825625527f7c26110dd3fae230845f01fa034c2964623805e188a7f4c05b1dd9188e03e86230e093f4e4d1826111413f2e29e85a71f731cdc3934fb581a6091a7d4c7010e1e14f27d1c99f1f37268425f89909f3309042964f7f813202fa791c013010520960d280fc8d8300bc18d804b0d82209403e4eef81f600f405f4ee780b60c1a003c00705bd3b66230845f04820784009820a9daf09041044ed5836e3c8a336c47f0cd901b6301806c9d7f0ff47f44e8f86923ee2742cff11fdd39ee3038fb49bf737fc6fd4c278232309a599c3ff1665398e019905e95f7120c57d4e3f806a0b8a223c433088d1c0e24887029be708746f9477f8b3e1dfa33fc02d0cfd388601d907287170ebc1c544498366112270ec2c91dad1c8e16487228df306fc37c443d845e3f4a20fc43d083d383e0d281008fbb0c4418b8d148fab1f743f383410fa937fe12a82510f4937ee3ab824f0eb51b0e24186c29beb27241a489d09be7023427082009bdf0264115805500b23a146c9cf71040d35d601f813a9ad7016c7774d2f895212ac3004cc9883a3322690c099012a092a664c381197f05941f94cb988da11942684cb180c60c12652c4b1060d324602f81ac987f30fc4618345155d30fe1a78341117930e661c834f069a231261cc8c306a22b3a5dac0d103592eae1cf83a519912ea65d48bab187e0c5461c4bab97522ed45d58311175d2ea65d48c3f192230e25d4cbb51751324661f831d1bfd30e661c8e0e987f0c6461f4c8d861a0c5c6914c8b99160c341858e40991738c418b8e2298df) (ReplayFast.packedGroup 6 0x2252029c16b052e075c59a889b043e08846078ed91802078c7f58f2d186a014c25380db08c2117c845866f03b12cd644d821f0442303c76c908f1fd603e42ff84d91d0a433470e8129166a06b41438c24966b00fc13c8be29137287c44d81f111ea11847f5845f0a5a38748478041166a18245104b359e5a01a419f84d9093e15ec5028a15144216a40c8873d02561a8c50b8f350efe286244dcfeb08c211f422f889b0a59250e08c90a89137036c11a8e1d04c6009c3498663039d19c67b487028c5f00cc35c862f039d075e14b816b1136088410981d703c607bc5b690bd08c2117c38d8f511a95075e14b816b1136084c11080db08c2117c5d3852d046a42f46b98009004e01140218ca516f23b645ed829d056a274c23089b9166a324c24a81d7169609e45d241d7809616343bf81d70ce2189c03d893f024a32b418a8cce927f24fc4a1894905e612fc7174d61824a333a5bccfb518e20a1413c8d848d8302c40c186c0966b358459a8b7896db2e1c76c8b78966b0c3c6b2489b852e05ac230845f132607c40f181ef0a5a2e9c2308b35056a2f6c85e8d731f6a010c44d4b35974e0b0485e8d7300862cd444dc28509b2226a59acfb5166a0a7413c8b6c9ae7030c846809921823ed25d3c46108be02c40c186c10a5928ee1b09018936f0dc45a68279174d226e6b98b488d83034c8608ffe852f05ac14b86c103c6226c1108c0f043e3b64600489b91361b040f781f1136e256c44e8a271b3a28ec47e8125147a37bc74785eb029e39dc2d24e8f832237be2bd904c9b3b0d2447e8125147a30be3058ed4936f07bc0f882bf147e23f444e81b5136e28f42bf86031cf228cc1ea8a2d025606424dbc89d036a289c51d83490c0e266c51e489b8d82226c4db857b04ba21b40f781f120be049444f8609032126de130825d03e221b40f7905f024a436c44f8609032215fc2c08fd30342225a44dc6c104ba098444a81ef03e2118c15982bf1fa6181482f89b70af61254617889b113e1634211815f04ee06440448d7384f22e8a617c57b0c0a06dc1a3898f113d26de360825d057e3f4c3028261056607bc0f8846320be26dc44f857f185e06462d481538e7a19240a7c1530322053a617c1210256225c211815f04ee136462a49b7857e3f4c3028895113606dc1a3889f133715fc4c7d00f08951b064c7899b0d82267c110821f128e23ac09289b68d83263c24e8495111e08d44c98221181e087c12f8e85185e3b6460086c10d7a3cb461a830d10f933ce0968706946306640bc499b931e223c23184610566266c4cf8221181e087c106801b04ee309413c89b79da22f8a4cdc2b3093a125411a846113260884607821f04be3a146178ed9041a300400586c119e61af24c7c9930442303c10f898f053a312c13d8c24931f118c2308221181e087c1068c4b003609ec13b8c2490f705244cc429782d6223c7f9829703e2078c0f7887b092a266c0e4898f12b637bc4db88fc933712540f781e303e23fcc12e899b10da37bc82f89b7824a2d224cdc495131f060c8608def16ed21ee14b81ef03c6223c7f9898f039221ec4ad8a3d1fe237bc47e8125169921ee15f818314623fc46f7887a931f0a5c0f781e303e20974060888f057e060c7e9889f0afe21ec01e908909b235ca43dd0c116f50a5e7f98d9d10f6267c1108213018215ec23082bf056627cc5ed89b718e216bc13c829713e21a7430187430b9921ee6ce857b1fe611844c782210426097c06082bf056622345ed887b0c0a31c42d782790b9a164414b498f9b3a223c0608877092a15ec22f82bf0566060c0c68fd3131e16bc7d9858d0c0a265443b8def20be266c4ce83d506063fbc8398075097e2eda6cecff308c23a3c4cf82210426324e649827f04f236743098dfc9927334c638827b17b60a746494e8f9d1e03020bec40b08923ac40be4e8f88c20acc0c48bdb1d1e08841098c7104fe3672747c18d03060acc15f8877132a3f4c4c786050b5e227c2bf905f13361ce44ce499b836a17ec28d8e8f1d6e0c8c1fe83f51335436e436825d04c2417c44f889b112a049430483471da93fbe4c8825f10f921b6436825d1fdd21b6436825f126d223e865888f133e227412a89fca1b34354230845f0a5a435e18380d7048d43560328ca4a15f12fc7234bfb9116097c4f84be997d22fea679c5ff211233cc040416b89b205aa337c66f04d1423e230845f1d8614b2686c3b505d1314e6948c5304fa3432552caa51a39349e67682171a4d024604888cc99e704a43a9467b813602fa0eac731052505ae0ea867b215e33cc847416182c205ac1604cf388c2117c679852ca1a7015c1e950cd84a6097434384bf135933ce07c80fb1e5a38740058041007e33cc54890a5a19a3a1418690a504462fba679ce8519e614d476c90a51ffe097485f90d191c6433e092893aa19b2fc41118d269bdf00f48448deea19742d4864c25f04a6097443c50af88c2075484790c3215d431e2ff85fd010e00543a990a9215943163bf83dca1873b0c85ec03d1c3942ee01e908c9c3b034c2e28e1ca11f02240ea508980b2020283dcd3304462fca552c21719d5075626c81d4949f1a1c4e1824f149d1a1e129825d13490cee18a8bf0845305bc15741d588c2117c296867b0676075480c8feb01ee029423085ff211241ec0fd8ed917b6)))) (q (q (ReplayFast.packedGroup 6 0x263e48583411231022e029908311e2014c045898f19cf093c4e8498f8a4e296a045cce70116263a2e8cf930ba1022e478824f011626e41a089c88117093c029808b092a152469a857f13a934d672182211a69022e0db845f0bf6156427b89b913aa01b42bf89cb1916022c1814ebf841242e4565c2130442365a4c7c0530a4e06dc3038a4514be294c4d3857f068213144c743238e3633d2045c60708961bf438686fb0d8a1bfc39b85c31d7e022c5598acb1f0642dc1c0832307ed022e2bf808aa113014c841c8f12103149c83ec8e5049e240a7eac125128135b61ee8d6d07bd2f862ff85fd1a7a0c1c149801500be2f82478c8f114413dae2ac852708be2de47a88f6a9e4f082c04e80fc9cf730dc6af4d3183e2078c5bb4ce79b2a117c2ff8ce71dce0c1c859800900be06b484680fc99cf014c2a6854b0b8641f424f90c50b19322e24c8c8b1cf5266e6458e190622381a478cce700a6266c2ac84bb0c0623c422783f9132615fc2d487350e1a173c2d68a0511ea286c03c8fd5082a25540c84ce79b2a014c1af88f09337014c2a5849909ee180c6ca852708be23c42278ed507f215fc2ea87490e6e16a44cd899296f34204698499b83e2339a478c8f100a6266c2ac8497092a117c2938d951daa036c297847d0afe2de46b7ca1d140a0d0450a4b799c2234d46b7803b03c62de24cdc33f0c06264c50e8a0511ea06dc262899a9adb0e0483b48f180a6152c249849911e134c669881e31ad93b567a88f2691e3180c4c98a15143a281447a84c5068201e46988ed504fe23c2840c1f103d6337a671c1f503d207bc671505fa1021af273dc4990936152c708406d836e01b42be85f11cf5413603a8f36981f3ac42ea4be9981e2fa281fd0430b4538be7b781250336067c7174f6f836a029c0928f6ea03b182c225500f868a2852222cf2508893a9e451824f10f9365675380530a4e403c12d824f1149362e6ca831b1b1540660a48292a01f014c753887f1fa7149c12889a69ed7124c2a58ef09d4f014c4c988930a4e09544fb4c2f868230ba6fac1ef18b535ce7b58b3699cf07ac6734d11935e09444464c6f888237d2437c86f04aa2532478ce4103e234d2450c8a104aa27fa029c05318de248a470c8f104ba094c4704c5798ae417a687cc2b18a60c543714c6f80a631bc12e88e498df014c47a4c5784ba097c42e487590ea251a62ac9f304b6233a4c2c125025626125ecc6e301c22f4c5f2827b17b12556092895481230afc0484c3b81c205da4ceccf5042a2ff243ac95b04b621d2440c88104be2652443c88704be26725fdc89f04ba2fea5d5c1f503de2eaa615cc5517573a3c6888d42936f31bc69a8c5704fa343a371c9b70dc5022e2e685f10b45014e0458bab1856014a594c9f104b6233251dd0d51d4d223e0e490a681172eac51d80530936124c22f888f01120da47268ef1133e270c444909d212a359403a80090026035c86c90d5043e3ffc0458b28975728ec5488a3b13a6014c230845f0a5a034c28a82b5057e126c249849908c601e45d58e9f186a35cc5ed800d21b2308c1b881069757014c51d8fd308c2117c5d5851518760ad424d84930932118c8638ee701f6002c006803f041a308c5eec1c918a62f7480e830d1fe308545f74bab933e01e424d84930932146c61d8a3d067e131451385150d920afc2f28a3312b60f540928a2d02722eaa7e9c3611877118c80c908f007a431a5f0d0a903592f760e48be1042a33c251dc05314762f74615cfd30a292f7651d8feb111e0224029849b0926117c1b48e4d1752359477882f121b2435418382430012004c7ff886d011606bc615821f133a265443b860d08963edc5ee4c2b965230ec18d8c2a9fd7420c12e8fee9f7314f47dc85a8947728ec5108d9d84ba2752571c9c504ba284251dc05309ee146c51d85150bca113c19f8ae31b3a3f9612e89b89b3b18244c884c11b3a14f42ca872714161cdc1ea85a90b022822571ca3b00a642c406985150bca113c19f82bf0c12126c249849909ee118c28d84bf0a7a1c9c32287370b523f947f58ae3186a35cc0068c2318a93f960348e1d029e00346118d1184fa09fc6884a3ba16228ec70e803d06c2423a7e9c5e50e713f2e1858d1a984b0d346124fb38b0233327d4cb631f4f09ec5d14aeb82562baa6a5c12715d716046f74ae39a963faa375cae31e6e2baa364c2f31db23cdc37581930d920cf27b4cc8d1a613cde0a18ed91d233a440a84d1799163842646cc8d1a2d3b660a18ed8975f346c0f78bae9de33bc40fa81f116b93bc669881ef17853b66179859507913ac638687349d3318342254e8f98aa316a629cc6318a538be0d78f37029937be639821318bd36763048fca9b0b067c19e4d1586360c5468a4d6596ba345c18d8d309a972d8c84c8d1a984b12fc612405388ce014a656c1290359324e01d82e2988f01347789052986b010c81f4c258c1a3ea42254c019f4e05325e6c11903592e9e73b8150974b125424b8bb296f3073c332869504d52db67f283de82cf05bc0b3838c83af075c0e74b4b805a19fc18a804d1d312cd67108b2f9136073a590cb2118120c54606489b8cca1a5413246718772416a337cc47165e0c5461a4297979a385c1878e2e82d705ac503834b1121076601d867083af412c3304005894e00120b5c3510686) (q (ReplayFast.packedGroup 6 0xe02222c44508120ffc5168381870228da645c07114c7298c4fb49f98fa209543d447cf9bfe1f3a191c40d0645225e44b89f898b7180c0d98a489873055c762452d88e214b2505c52f19a614d45054c2f8b5e0ff475b4be188162a025e1c04302692ede2728510975713bc38d4aa59e02169254ec0711326095c4fb4a81835e3cbc37f86fd0c8a3abc518ca3102992926205857f114322847974445836e04940bc8199088928a680f85af0e86173a506c30720ed282e6688a0989521342500c4e50a25265e0da904c8b47180c2be85a2913b052444e907691ff004400f80c291fb0e1c65f48fb87aa286247cd0130341045e08b8ed891ef04ac2c0903e913b15dc14947ef838e0b5c2bb847a8fd31fbc3f8847a8fcf1f9c3f4847a8e6b2eac37145a9807a021a1f0c595028606dc2258f750dfe07d41f04195836e049c7928e1482d734941878d1a80e314ac2d4816b15c628ec03881950a4e23f446f84c311ee0d0c029852b09aa23fc3f5860911f60bcc2ca8d250b4e07bc39e86a31e6906562938a1f0b52014c0b58ae30a5628ec44e80710e6a01e4261852709aa17ec28d8997086e28047708a09145218242ca88f91cf2169c1db83ad0b0a06540d787331456254c38482b3197e2a02504c05302d62b8c28d85a90a5628ec038873500f2265c1a186c9144128063ef87f106861b224cbcae30a5628ec3f58a1891f3280470e803d007e01047618c2b089a15dc1e147358a4e26843f585eb0c12266452481178b2a1b9c836407182d6014c293852b0b52135403888fd145a2f84095814f0c921cf451e85eb0b021692038c16b0b52014c06d8527046a146c03888f5098614ac51d852709aa01e40698ae30bfe0f6c0a49077035a0b5c08b81291dc20a142b68c2b1aea2802038c8df132a098c4d0899706861a4c2f586090b02198c47c85a500e21cd439d86990e1e3c7c29e848b039d28065b18bcf04fe034c74f8c3516912276295816b14762b8c029889587be0f743f5d07705ae0e0c77047d787060f7a0b5c52700a614ac2d484d50a361fac3eb8a3b154a424c044889f0bd62edc50083d520e605ac44e8a2714660d14364416b84c205ac44a86c911312806044889f153a0f6c83b85810ada2f3a47cc12b11f11f5e2d48527154a424c04480530a56135461c83691786227c2f5c4bf098a267a2d4ca090fae28342d48a07087226442938a0f11e6284426086090a360f5450585951cf2169c0ca81af0e661c244a782b3057e28042d78a128b5316a44c888f30a4e014c29584d500d217ac74f81250d82253a3ebc0530b522b8c3eb8ee10a5628ec5038527141e28241a388f3036e18344c88a110982407437f87370b4e16545058c0f870641da5f0c527133e23f403485eb1d3e0494360895a95c707140e18fb49413149c50785a900a6149c295899109aa23cc504812b0bd62b8c553c12b0982182447cc5810321234e4aa88f9025a234a2f5c0d300d207bc0fa8e9f186a316a2d4c527154d16962d485eb0b492b2e1f7816d065d2a9e7f58a0e8fd7149c294852b00a62a9c3ae82610fd61fb4770475d8eba1d6c23d4aa78f4a1ea47704aa598ae23f244fc89f14792a7684b8a2c8cef2b2c33b4a7186c61562535ca6b04b6093c4534a6b935a094444549e58b0215fc4f24a2f8b0228ba528c60b0afe2942531c99304aa224a528c8a1088523c64a98341129d21be437893691431bfc37e87370e1a168c2f88ee4912f225c12a8996811722844d1405380a623c4045908091e3022c47a41d5813a082a045c0531b2a23c41af90150a4e118c22f808b08420f6c76a81d494972a9c2c08a9c91e323c40298d950a4e118c22f808b1daa07541ee48f180a6149c1ef808b0a9617ec2c385e708be118c4784a49932a268476c899891e30f741d4814917c241da045c8f1011629224a0c12b12812926511824f13ad23c604580530a4e23c424a8549149629240d08a609493014c6ca8a4b202a117c29388f10a9a3b5424a808b08c60f6c52481d58bfa0ad40a48be103aa0f4a524c9ff14e229244d74a4b80a623c42a484970116149c2308a5114960ad46b789a7041207245528a4500f20c2c82f8fe91a4d294623080530a4e23c42a4854d14a20ad475f89f694a3117c02985271b2a23c42a68ed50116118c2fe8a6314a229c44d78a6b00f20f746178fd902822f841e982930e620494159895e9497298c528834114d523c604580530a4e292c02985271b2a022c478833f0a960d7c2fd8a5b14c206dc15f82b50b0e257c52185e7024a055c1fc8d7291e3022c029852711e2292e2ac850914c12926532905b025607242c08c5e91e3014c6ca835f07bd022e04590888647173c3a581788117014c6ca808b202a23c42938461149212ec2a48a4b1d9a0fe46078221042e15fc1914c0f8afe303a191c3231cad303e3018c0f0b51292664580531b2a022c1af855909364054478852708c6117c76a8a491497297c12789d49493156427b8ecd07f2149c3018a49049e15fc2ea87490d361cdc08d8a4b07aa0c0c4cd89be949717f41ed814905262f84136899b050204ac4de4a498c0629241ea83030afe17544cd874914961cdc08d4a498c060f6c2bf81490baa2f843a4899b0d36269452481c91e3d322e0298d9501160d7c7b5855913722754293846308be15fc64590b317c1) (ReplayFast.packedGroup 6 0x12fc29e415d80a6149c5db8129012201c409c837d0ada236c497812d02b915b609480530a4e2edc504858d027201c42b6861b025a235485788dc8c37243c85789308adb16340298a0b0e1e15fc25f8a4a86fb23641be856d12590666094852700e20664383456d825a186a0cccc57025304a40cc852715a90666094819882bb149c0298bb70b1a282c504870f198614d41738ca102ba1134665415d873e2ba47df898682530574294812902ba149c0298a0900a6149c15f8bb70a5601c42fe845d0cb2022445b8a3b0eba223c770888900ea265c35e89e90306430444e415d8dd6014c2938a09025201c439d815d0a4e2804571852b14761d743f588f915222b5c55889d31586180c262811682bb014c293873b0dd604a40ae8a0115c62824295807114761d74770874b07b6113483b856d17a91cee0298527141204a42938071011222dc43a888f1112290439d46eb8122149c0948989035e014c1ef8527153e214c29589ed147601e43f586ea8e7701d40538e2e8d83088410f8be282bb014c5db8071130a057430dc1390b1a317c1108cd282531d64094852980a6149c15f8bb7056614a403886c11d3e2fa430d8e1c8e1f01c46678221217d14f630484f90afe391c2d283b70e76113c387833f0a791b261c3900882531d6457180d300a6149c504807104ba02442958a3b10da0ad40948a010d92182447c87eb0f5e1eec40e87b68d93014c2938a010a5628ec294807102723f9425f8e8517b642f47da85390d920a1411082791bf104a62958a3b0c1201c412e80530252276c4e087eb097e045c4f3486d80a614ac51d852700e22edc57180d30a4e282412e886d0fd626e425f8e85186a2d946b0893e90db04e42c689e51f363f5450547598eb20afc304807104ba149c28d88811fde0db41a184bf09f215fc7dc47598122014c2938a090eb1207625f81168eb31824038825f04ba14ac02985fd08ba22047f78759110e21b425f8ee11476045c442812507aa41dc09c85770ada3a3a094c52712b206bc038825d024a18242ff813913c2160482289e7029206b409482410d9217846f747cf817e2fa2048c09115c61104029852b14762252075c34712190246293809100e203ac383c86704b623aa075cc57012303ac2938fb10f9e02440698aa300a62824294852b00e227c451d81c90e0e38740058041007e00f485285110bc20ad47b8820d050a2f72383c0eb0a4e3ec43e787070123149c5728aa300e2233403a80cb01223dbc4c547cf81d60662383c7071d591d760088019103a1f1c043888e81d703ac383874ba1863ab2383c4410a4e0d82075c52700a628240db84411c9a0da480e87010a321c1c0388659011222dc038888f111201d406580eb16b91c1e293844106d206dc0298a0900e2097428d8fef184a13dc11090868d9342fc110821318e106666ce8070832b06540cc86c88dcb107447e46c9824e1c1a32cc9dd04b6232a296c75904be1f1a22ec1c50386071c7e343a790da21d21c0cbfb16510db662a825d04be2232139cb7303de337a0d0c34105e6112c7db8f648217266c68b407191ea2884085807111e214942918053057e145c645835f074d022e235852c80e3042c54e851b04e6022c210844f07aa0db480a854b0342161402985230a4a1d7403889f90f9d0db619f8a0f1466267c03c86c9144d022e139810b153a0db4045894f12a62574301857f07aa255c08d845d1db1022e0d785250a46042c03880530c96022c1c08603213e01c41ea8899133209544fd464b86be145c1d343818afe022a1b6c95b147e06bc301857f024a41141ea8a3282f305e43a58ee484e7042c139813900e223c429182b50412149402985fd070225541b68579a02a0d7c2f283a789ae15621b6c897018216041b643818b1e15bc2b683db02920e021b6cc7318be27dc11b8c65050a3d445a68bd903de21da139c10b11e214942918071027225542c68a2f04e60d7c7e78c731daa111484d8c6484e70b04517858d12aa23c403885fb0bfa21bc44b808b035e180c20690450fc61f3c139857906da0e9c37286590c9628c23e7c5250a4601c4029875d0f9e3c0a478ca9d143d1f8e16b82d320ee1f8a085c8f5021628823f9c607024a2f823ebc1a902051f560a18c00888b317c0f18c648217042c50e4381852634f483b410b99162a7403880530bfa042c19f8a1f0a46149476a83df088a0e0415982bf0a36288c30584330afe286450185952142046a3c6c1a902010e0647885250a46182c0db85fb1492049454083f907fe0e043ea878d1e0616142f38a1b070e3c4c17a83ee8f1b0b5c16a83ef0fc911160a482930fde41dc1f0c3071dce017c08143818fae28e485b8ea48217322c1c085250a4606dc80e86fd1d5e1bec36286ff0c8a014c30580710bf6146c222878d057e0f7c08589ff1456268c3eb8f6507c20bc46078a34821706dc80e86ff0e6e15fc0858b1d199228623ebc7f30fea11ea085c10b14a11e361c081b7203a1bec362860b00e2014c28d8937129a254c3c7878d07c2033419e8f0312ae0bc43eb9076888b14940db8071024a05340a7819900d205dc05280fd020a03442a681e119c6264a1c0c1b7203a1bec362860b153a01c428d89fd133e0f84519838120ee0bc47b28a26870306dc80e86fd1d5e11144ad82bf147e01b45288a2d07fa))) (q (q (ReplayFast.packedGroup 6 0xe846db4b3799fe37340f38d52965b15340824b298a960412593cae51b2d299600582f48cbb138c32e86f8946f299451b4aeb86c20412574c3ab1cc912ce2598f9895cb2b9410d8f5295cb2fcc10e8cee959b396410d8c04959727441a389c8940342c45004aa3873e0b8a075c0eb12252a76593830d16592a0618d830f1c6129a6304811692b325645484a67812640ea532cce31a622d3a52cc48d1a8529562478de4949312242418d409487121424584911c2d290625981e0947f37941d28c848e9b1d3424784911b6d28ee1cd8d38946f28ec5cc8a3716a528ee51d8ea319ad28ee0f981e51aad0e761ce8efc89b731ec6408c7709b631fa1cec39d074a36ba51cc00d20e128de0f981e716d528d65c281e716d128ce5cd8b5304362df24f4c9e91b5a28cc5c649e993d228cc1858b8e93d327a45c94a3386260c646d54a319b9e086c6be4a2f83663db2516d07707b928ae5158b931b9a0c6c6d64a2b94560c5c18e8b8c94572e6418c8db2944f192c0814a1b94362e645c7830d1719286e7fe8315063636aa505c3431391280e26284c315a927fe64f8319169127f64fe81ed03e633524feccf103ca35224a9c95316fe2e1418b8b8292a7362c18e8952912f071c44b49fb809a012c6a749f997de0c3c5f8438d8aee0e324f6c4891d7527a61878db893cf36d46de830f1735278683d8221187a087c83d49db99fe089460c499f9a0a35fc10d8de093372fa403849999aee086c67c498f99f6086c6bc4957931e255c6d9830b1b75263e6d68db9061a37324c3c68906f52616007801d018525867c48aa292bb07f41bd43779d3212fc1bb43ff82b20ffc59b495b892207624acc347150d1d063a08c7e92af0c4418b8daa92ab0c3c619495386323632317c2190c5d0e161ef838507b9253e1798ac4871305a41c4494d89322592443c5ff09de083c443809d035924fe20d85e6926f0f5452b406b8b2a050c035493182862e9c08d4547881a151a3a2c6030e8924be03a844d168d24b627b8f549257139428748fd8372407247cc2bd15ad225e44b802491ef41845e1438d823a0e32478cc3f1159223e3018437111d2376007801d0179236e004903491b3418413b470f8e1e0f6a465c98f124122de1868c5281d722dc0758910916f0d341a1892a914717fc2fe8293035a225c85448a187860f7a2e8c40b0ba1226624c850e912f17fc08a8bcc912b04944b445a7835e169a447c5950afe407c3999010910f0284436488582920f72440cfbb15b121e60928a8090eb12c4184438987120fda32ccd1318b910be32c8c2a87130fd41c4842e90df00b474d486d89de083a429c0b901f9213e258830280cf03440a38066903b071c23d82751eb9195e0d781250cad20260e28232900f1224311480189da0cba3f5c097012a06b23d7cc6f10fd1d762ff8241048632b23accfeb116d1d2e2ff837d03aa3a0a39dc00900160362325c05f060d14f629e82511d4d0f262ca82f31b0a0f2230dc4ef041514e629c8213044236646c88315170d15e605081ac82fb06cc0be40918b2a28a2036c071012201b483e419989da3aaa036c06d00e2186c0cc406d80e20664127806d13a914a6291851680db192c292852900a615e4036470782863d5a2d3c12502f106660cc809114ba1c1c2d3470f88464052383c5290a460244038806d06be40547e78ecd0c960afc36481390e0e2bac4b0470794aa352c038464b8a5201b429180530a4a192a364c421202919662bd85a48a5314a4038865904a2218a32cc0910a52240a2d3c09114bd14a6048852914d601c2294c0710d9214a229ec8a304b62692294c09100e2432c292805309ae0224294825b0392429c451452980e2432c7e9887880db01b429e852880db01b432c8529057e01c41278053127a182c12785fb032a049454083f907fe272c2d3870705ae0b541f787bc8b4f148c2fd85a7139d1c1e3d88f028d930944127887e8cb301c4294861b8332186a036c52900da14f20bcc5ad080a05640bc453d99ce01c2036c1990a5214f432c86c9058201c4127805313ae01b42928523036e17ec37583f907fa272c3d8870705ae32fc3de470788f623f44e746c980e2093c36446eb8afe182c45046c9856624f232cc0710c37093c4e9453d8332014c0ca853d02e60b0430581b70bf604945248a8107f20ffc30d86591e062afc3648acc8cb307140e38229109d186e16b900910a114f630581b714922b5a294c09114b614a415f809112be02440cc805314ba065430585fb024a2a041fc83ff14aa186c29e82d705aa0fbc400461b8a4617ec52c85a79d4a0e1c565453d8ff23c0a294c09114b602440cc852914ba014c1ef8a61036e149429185fb0afe257c15987fb0ff211ec3728a43185e2962294c199012214f40b9809100a60b0452d81af0a5115b676a82928a53182c0ca852918b620244038f03024a2a041fc83ff0d92299a29eca690fe629ba294ca650c1629220cac60b03290666048819886fb13bc104419980e2094c12e89a682bb050c2ca88f6825316540a190430b4d02460cc85290a4e04a4491819915c604a4048852700e2014c12e815d06fa23a4500877911f10df60948925025204e446b80530a4e28245008129121612fc387812d12350576094892502ba014c038809102520974474852714122edc28d88ef11c6) (ReplayFast.packedGroup 6 0x10ec0eb807b0a4e155c1af844d04d23c6411a8201042f03541258e730142428a100c52f042e0bd41328200842f08441188c491662121410b426585660ad42f680a918922cc46228485042e084c6088395093630c418d8a95151a10144b142018a5e18ac10084e918922cc4608848505950806315852f04020992165c213042d09966cd8bcf1c32084c16542018c5614bc0f8853117122efc04984e30426080433e82648a631214315852f042e084c60880a9017e06240068c73180609e46c342699e3208d42978d4316ce09a40fa8bfd09d2347c18d89b885b3035410642699a862d9c69f81f501c209a434886970d661b6435786c31a3e3d2c1d58e71072234e462f810907ca34b424d8a651cbd0b2e248821682a71c0c137835480f7054c0eb8527087614bc25e8e9706be339c719807b1a8a0b2c0448bd08597149c11a852f0922085c108821f1896348406080bf056606240068c030a62334a03dc2cb046a386c8178e6b092e0b646258cc305d6013401480e10a06334c71d8d45011e06ec0f7821f04ca1a4434b860f0c4e048c03d415383ae08d429784f71d2e0d7c0a9862d0d02122c11085c68d0313dc68f902f1cd60b6472b86c68c5b054c0eb8527046a14bc10886811cda347c661902f1cd60bac28182d917fa392469680e104cf0dd413386930c591a06108815309ee3a5c1af81d7046a14bc24585c7842e022416ccba5176639ac1738e5f1662000c1d58bc8842f00b4667415389ee3a5c673835f0976075c11a852f0912085c0a982bd05620aec340808905b234a45dd803b199d0b662448c630076333c5e585c705b2246446b892705e6103448e83d512350b665e582d9129e04841d086e3024a1cc41e18970929f2d340a781390c920f5439e85a5129e2aca2e3c90b15262a544b181250b8e0642631ccc916cd054e297823503ae13dc74b835f042e10ec6318cdf19ce12ec5028a1519c62eec1798a19089a0f545e58a21142e23d42d283a102a5339e77684ad0c9601947394ce389ee3a5c1af808899bf12240178ccf0d8f1b1c5fe4ccf83de2cba631c4f71d2e149c69080c1017e3bbc1598189001200347768ccf18061b8c0f78991061e318a667cb6720fe34a210bc2110446085c1108cf517fa03041598bdb199b11a423084d6999706bc0d8886299873c1412445918c0616bc7be85910b9d1a0627b8cc283af075c78c8681092a125c74b835f0a4e36dc044864d173a3bb46df8cc9861e15aa340c1d71e32149c21d86810ad2315e2c585d9184334bc26b468183ae3a5c1af8ccb03ae3a5c78c86811b6e39ac1758c21190e34242268ddf1e0a05d47398d5b034a07940c7893c8df31054196468183ae3a5c1af8f190ad60c3c7988dbe8ad722b44dc8073121509be36886aa83af149c11a84bd0aae0d7c62b8249049606940d480d505ea09bc0eb85e10d0115a62b585690c011a0621d828d0b1615ac78841d784de378c6e38d8303ae36dc66482110df21a0435786c31995075e6848485204613a41758b9d184239240f9821903ad33266848cc90636332e0448b9c999300ec242852f1996281416f82bf0d52145c30a84690392192c8298dbe84df117c23e84990a16126c3258de31b8e360c6848db71b7e0b3427181bf007633242518ccb05be0acc3538a73050a197c1378da898af149c25e855706be315c22f847d0932126c6f18d091b6e332401d84eb045a14bc50282df0d52185466582b3041a07240099053060e36fa665c0a91dbe3082664c31b061a2e747968dbe98af149c25e855709d608b41af8395056a0afc65f8c570bc2083461083d50016004c84283051cbe286c76f44bd8a4e124c2a7844f1e0a12f41244c5798ae1794661c44d1d2d315e15f8cbf18ae308409c8cc31e960b9c24b8f189987377c6438175074625c262bc527087617642f0860118ae3c6265fc2bd0a4e03046908b7d06be3ab20bdc1b1014e05ea157c5b9055d32b67a0835f1f2e328253cca791e6a29ea653c60d03720d4c2254ca181a62cea427c303109e322e25a860093cb34bc268472d93ca1cb2638c30f1b6d278e80d80251e1e0164126472d93c6160c4fa4727801e005c04246e988020dbc72245458a3a182425f85450e4e1cb43748c7099033ac42e64bdd97ba3302638c6cb079131be6d68dcb074231f262bc56920513156235864a87470e8c6d88ddf074a320261ec3a11b5d30d622f84690a2130ce200857d199930be6d88dd307363202612c04705d1303e2fd855286ef18241a68376980b17ec2aa4c0187f2111a5fdc37b1f061a36365868c97df07bc5e64be391da01d44454be19e8a30725eecc9b061a329a120c2410de92b365f48acc896713bc2594a49892229224f6c4f713d922762cf889c97b314847b24bd589de3b5a5e6c48b1cc51b962dd86e4976f12e469e4ba78066359a194c493065118f61a8863c970f016c8694b7d807a03ec5be4b839396280c5444b7d884a030a5bcc4e31a992d3e07d8558964f003400a8086959b39645668c050432307a572cae5164e30f410c8d32868f285450e8347143d2cde5bc8b3686832d3c727834115612da60078017010d2d3e7278ace968f126c8114acb89623b9a37ac0591481103e20786f50d5528ee7618a408e8328ec62f439d873a1d0477e4935959624d21d1c3a3190e0e7c63b43a38746)) (q (ReplayFast.packedGroup 6 0x10cc5574311867e113a17ec439086a10cc56f83d515b50bee0078021026d0bbe255859708f50b7661f84b884df011404d80bc84cb11a428941758d9e1afa0a9c111027502160a9808504ca2c620a9c0851632054c57f826f15f200ac36b866916122c0436e86a50cfe2bf45828211044209e404c8b1b0ea22c2a042c26f15f2021421c843302ea1adc36885b506ad05d60ba8b0d092e021421b8f0509ae2c0c2568e9d161d09be04282dd0d9a184413781751fc62c3216ec085087210cc1ab80db01110996042843308720bba0bac15315fe00e40428439086605d423e82df0d521b3c1aa82651632124c17e8b1a84cb0214219843902a62bfc01c817508fa0b7c35486cf05dd05d60a98aff010a00e421c84350866099458b83a105ba1a9c35686a90c221bdc367841106aa0d5c0b981750a5e036c57e82fb163214cc0548b1a85f70bec58784ad09a109960a98aff010a0994589843908660c4435486cf06aa14bc1ad8b1b0a660de458c42fb887210dc17d84a109a90de621a8431151a0fa44f2435b886a10c421b8433151a2a3c54583e9082e0f3449586008623054c57f808504ca2c4c01c8ec105be2c6c2418b19086a10c421b8a8d15160fa41e6845284cb00e41cd82dd1da60de2042c15315fe0214586803906320c5c1858af916322c3c256903307962c4c1cd83790c321ab41718491160102160a98aff010a2be418e831316322c3c24b84ad1cbe0024022830915fa0f2c0718b1304ca0de41c88edc84cb125c21c84330db61b3c1ad852f09a102160a98aff0082099458d8e5f08be125c58c83110a662c3c02d903307962c4c29d8619010914ee1bc839105d1021621c84330da60d6c06d808486f310d421b810906f10bbe1aa853b1611054e0a98b0d05de309217ec53716110bbe0a983bd161907661de82ee82a72c040a98af90abe16d421c843303b109be21c84370092016c17e8b0e83b31c0c137835682a72c240a9830b1ad62c3a0a9cb01092210e4219870302a61aa4367835704be09840ec4153887210cc0a945b581ce2c222afc31d06322c6472d8b0c8a6306fc32e44b991e22a3c1a48a8686e3105c22742678a0e3d7a10bc1b500e639e2100cf4106be32846568e971b023ab46908b7d09d6145a032c065042d07060298d8082d7267410f82131821057e006906a81bb003c00e80be81af11cc232851681ab16d413f827b1911031e6c48d8d062a2dfa03dc5c71a2a05aa037c52701ba3c6421d806f056a0af42ee85050c020a3416c406f8a4e031c06e8f19045a092414285570496035c10b850b04620aec108820106be099c03d82350a5e022406a806f06e2057c7d482eb09022cd40e0406f9372022468782eb143601bc446857f111501be070806f13f2123c597421789720c1a0e0c48116aa2d6c5ac8b510382157c16684a30cb9035604480d503be0a14325837102be0bac09c83911f5212040f88b57163e2d545ad8b5916a20b2471f81c10abe128c5bc40d5842e01e403b88690afe21aa063c52701ba3c642ab835f04ce01ec21d85430c9a022418380d5050a0a3430084e70a2e126c0638531143618b433ec07900ee218a316c5c703e23e9a2e3cb6316ae0c345ac45318112085c0af85310afe284412d88b88a63284c12d88ba842f3be42bf88bb00e6245a0afcb5304f62e2a063c5270aae171c78c84e70a2e11942a1830706be022419f901b0876343c3968ff3018e108c0af8133042e0092063c62d0a620b04152824b018e19f206acf190a4e02242ab833f1ce6092451b80c701aa18ac29885c7056618b433ec67d0afe252c44680751edd19f6445894917c63dba316c8ed0afe23ba313c2a51f89171e4e2857f138d16d6628827d1a150b662938e7305b20922298c9a30afe268225ec27d19ed101652585830afe2a6a0ebc93b00e623520b0c161108a160442c41618b0615fc42140dd81ba149c22684bd0aa90376133807b0a4e10ec22790150a9e0224202846101ba0afc15d82b303ae083406a816104d3428c73941d7857e0924142862d031219f42bf86e313aa189c54940dd8a4e113c202846103ae118c2a78267087603744a18285051239cc124860101aa0a741348ec70e620fc206ec44f202a0cfc133807b0a62171c2da85c30b0615fc16589d515262acc49283d500ee032c7b78ac514420ac406e462780f224920ebc50303ae0cba298c44f202a02242a7826700f6189c14585310c5a32fc8308bc30cfb249c4eb88c900e61b8a316c233159a224c50a8a0511ea28842c0899711f6285a298c627202a099c03d843b047e06b405085308c4f4054133807b0a4e10ec739824901aa14c61348ad90b020b2c1ea85308bdb08ac0604405880a11ac26b45c78afe25e22dac57f118d14c656c8ac7152a232455a8997124d037621b857f14fe25e44638a93124a049406f814301b9101621d8c210876099c227854f0a4e330c7828e7301aa09a40d481a50a06406c15284f30b823ebc1f8847b0e62400a165cabf0afe2af2134c2b5057a3bfc2da820c84cf149c21d856904ce125462b42678876149c2b48ecf1e31099624d8e5e84030bd428181d781aa092a03dc07b0a4e155c1af80890a4e01ec2ab8f190876113410b82f503ae08d4297826904020294019821f04ca38e4833826684cb087c36e81f11135085e29382168403) (ReplayFast.packedGroup 6 0x110a250c2c70fbe1f8c19b833300d511260da82d305aa0b5c41e87f5019641dc4258ef70f9a050c03981c904b605443688b5b0c8e0ccc79f436786a61d8c77b8efb0f921fc412d869286a70ac41a982bb0f250d4e1a982bb0f3d0d4e16982d720ee0d4c15d87a086a70fe42d786030afe3b943a487370576046c3cc434983561d8c1a9834905620d9c23b81b108ca0b4c16b90771dee162c22480730f6e1eb43dd843901960b0c0ab81250fa911260088173004604d423b844384ee1b8a1b3c34905621d8c1fc8ef70eea055c3c385af036205cc23b802308ca004413b81350f0a162c301857f0dc6128407085ef1a110d263ed8173003e004405d876306ce01bc1a489a10f810d260b9801f002202ec1fc834913421eda1a4c0a703620d24221825b0c9e20d2221c2d505ae1f3422486fd1d5e3cec59987ad06221ef21bcc78106221dd21b3c76302e6007c00880bb08ca11cc28880a706ce097c5f58c1f09f207243e6436793421f1a1a9c1ab057a05cc00f801101760d4c0b9837908ca007c23982b5041a144c56643538ec6110c0b983790fda1ea41308173003e00441fc8473056a179410685df06a60d9c35687da8bbf06c423b846508e611b43f388371026215405380cb0696055c32a4379803e11cc16a82d7056a177c10689ad06f23c822ded077108d14b683b882888871d8c03782bd0fb620c4053841703620fe412f882b10460564065834b0ca90da63058442835706ac1b482d305ae41dc03783dc86d31d943b5875f0eda32e430484bf0a5a1d9c1b483d50ed2045c3aa43698ebe0064168801105a60da40418ba88a5b1dac3af84bf0eca0b4c16b852d05e641dc3b4452d85a20b4c16b8e2b1c060e4c71341ab8b7a0afc0d5424b88ca007c23982b305760624106824a8357253c23b801f08e614b429382bb035514b615d88351062253c296846508e6144413087b309f21f6a3d9c2d505ae37146eb8e511bb914b623284730a220b5416b87c70f9a1ef43d4852d09f237146eb83e31bb9092e2888acd0fb506ae159820d0b820b64145824b034a06ac3d9483985a20b5416b83a31b8e377c6ec83e3108116f600f8011017a16f21a9c34906a620e22dcc01f08e617ec2dc820d049527e615e8512935b008c00f847305b208340b88f21035606a43d9c28d1e21109e16a82d7084d18f62d7840a8b7b18f427b846508e6208c3ca87b30a2e16f441a82b100de202c41685af0692102a3d9c7950f660af44d6463d8f2a1ecc4d688230f2a27e4418851d0f6609840d880cb057a20d4302863d103527e60378e97105a0cfc4fc82b110160af4328883493f31ecc4d6c7db13430724329499d8a4e0d5c2aa497f83120f0a191c12d0b060c8a20cc419129f05947d74939881a25d2495c5db0c0112d603284b500b6329412680d3011124a685b82a71d9112d649484b48ab717742a144b580b60c1c25a846b025e01b45938bb70ab6180435f82a104ed24a65db8b2700b6156c158812f194a300c35f491784a624e247dc2b1041d0c7e18f8bd891e30d7c2ab48ed93ee264c12b8a1e8817102c0d98eb88dbb13cc152820e87d30fa42e043ed87da078c36e43ed97fe07c45f340d581aa0fb2272c4e509ce180244fc45f20910b6e24882da87030e0444f489b89ca13ac7a3488b88c240da43bc6270c0121ae5218a491a3a11fc68d4869935a0964445485f806a0b7a42cc0351f3d211642281eb03e23392422cd4103c635c21c4c38908551b4e27586d2908708b47e847778eee33640f58d1a8eef07c40f18d5e8def1bdc0f881e31ad11bde69581eb19b91b760f58bf88db7033c19746d78bfa155a369c62b0412027412646d182863a4480546cd81a6093222cc45905d108be275822f17b51b1e36386cd10ee01e442f46cd80ee01d446f46c79322224403988f28d7f167c80c45ef9b5209e464343ed8bde347a198c4f107da0cc235bd0751cbe00240059039060d1ab605d8ae48d4b07cc5a546a18926153c287469783fe15a221fc43f1f09064e235846309ad03ce1c984911c7d03b6076819301e51a4e0e48b528d230d8c2ab468184fa3422334cc350e5d197628d806d047915e6103809d0af10f362a184d685970f34165462d871a41da30cc7790eee0092307c47508ce145a2f9c1c5159a1f622f7c0d51bd609e465145c789062962269c46f08ce134a2dec47308ca143a2ddc46908c213422dac5270c01165e24b8f308abf3c0c2a9454789163a4c5e6453b8036002c09a44d5894a132225cc971157e102c55d408d837e02343074431808641421cdc39b192a0e64647439b874a0e6c6fb435786c601bc1b2435591d604944a342fd881606cc75b419d88020f9a0cbcf030aad05b60d98f42810b0cfc21b85ef032e067421a84390be602142bd835502da2b7417e892906ae25fc22784530bc62b821abc43902da10d41aa843715ba0f54042833f084a16320b6c16d067e0d5a0b6c355082e1054218416982da05a2250c6a10b9d114e2068fa50a8d10c62c6808482d305a40124411a04604121bcc1a507ed0c460b78f62810b10e42198aaf06f2021421b83110822105c20a8ac5158e15f455b4411886a10dc5604379867e0de41b88439086a2ab21bcc379010a0f362c0858315b10de618883d5010a10d455c841705950d6e2dd85bd08f50d5e22783558872))))) (q (q (q (ReplayFast.packedGroup 6 0x56c4158827026e30ca0adc0831069024604180910b5e20d2048c14102e6007c00882d505ae02442c985f90bfa0fdc1f783f90346113470780c30356020c41980d7106a209c41188310c0615f421c818714510246041883301ae0b4c16a82d702b63ebc1fb83f90bf6068c41a8827104615f42c881fb1e8e1fec2909077012106ae11885548347055c06b80831066008c00c801f002220d441387630c0615f40d884530c31056e16982d703460f4c0ad4091810620cc06b8835104e20a4301857d086e02420adc0d707b5050606b83de8107020c16b841f0f2a020c21383f9035620cc09e882d0c1606cc70a86fd1d5e30e209ec0d7104d020e1618833027a20ac21a85b10282208c0ad814d01ae209c201881b0ec6209c0b980230032007c00880830c3204dc093892e82b70cfc16982d706be20c440d818704761bb436583c90a59050609e844f1056056c2d882811062208c0a087fb019a0af42f287db03fa0a6c34f868b0cba1552140c0d7104e20ac41983f90b6210d416182d305ae08ec35d83e70a5908ee30482d305ae061c38582398b2a14b209ec82b105a035c11c88271066035c23b802308ca0b4400882d7057e10a42c7813d1f6508e61fd8826839b0b4c16a82d7196632f41998ca881af035c41941cb824a0ffa06bc2d305ae41dc06b4179836e416206bc3dd01ae0f54414414d857e1e5206bc33901ae0afc06b8179047205340d78794829b16540a18011004604d411d8141003e11cc10585c307220b4416b814d0c82190c32486e70d321cf41e3900b06a60f0c213857b208a169430482c70fb60b4416a8283039a072c1408c6918d60c3417083e3081d0a0616881cd0392072c109828106e60c3463b437385a20b5482987110e2e1b64357857505c23262163c4a3058e0b4416a8c9d196a3164636830d090606ec01d84e305c21a9c354865f0c2a0dcc26481c90fc90d4e210882c84770b4416b860b036e40fc0a6857b0c8a0f0c37f8c00847304943ca4179857a035e06b883482370b5416b8709203e16b41a940d782360b1423b846508e611b406b878502f2180c6f9873306f21e0c1ea877d086e08ec384901f04710de60bc8df30e66180c162843318b61dbc20e87810b5a1c2411dc5210ef5035e11d87950576035a11dc2d108ee11942c582d70022008c0b9813507861fcc08d82351e1a0de4008802302e604d409281af04750de600c846505a211b400882d310ae113440f84d7010e2ea211dc6030afe321c8228445083508e62d68378823708e406b81410ee615fc30187f70476200c1ea87ff02361cf43768ed90ff908ee0a08c5b05761e4211cc141100905e623b846508e611b416982d70b2a41dc3be40d788ee11942c5802308e60b44236801105ae035c09a83c304721dc43f4878f18b606bc09287e702f210543f2423981ae007c239814104161194008851701862b3206bc465003e11cc0a0820b083a11dc2c5846d0566105c22480d7159a1fa43e887e50fa6180c2bf843502b61f8c786859502361ccc34e901f053608e411d8d5a88930b4416b818d12fd068629081a0883b10744a7444785a60b5c2ca85bc86f30b5416b837888870d7c2aa415d85a60b5c58e815c88370b4c16b90770f75105e2d785ad10210f66162839b8282200a1c7c2f317b10d4e426831110250d2647d82328673008c00c801f002218620d3c1a70c010bde248838e8497122438242018922073a0c3c51d1045057683b884a828305740c3824b02810586293820082830044011813508ee0d4c1588277028220ec23b84650b160b4c16b90771092314c179881e828311dc232858b0022008c09a835305a20b4c16b814102c20bdc3cb876f1dfa04ac83b83d90f1601bc62f81ef154e1e7217bc16108ee11942c582b105a60b5c17b8815101a1dd4301812d035e411483b880e85ef055c161847700460ac413b823505a60b5416b907718a60bdc0d7812519762bfc1a4883d10960ce43ea4349824a06bc0ab85af0c060c8c822883e85ef0b4406a82d318a6084423b846508e60b1c23682d505ae1e1c3bd891b0efa1034096839b0e820bdc2c88cc71976159c248853082831de423b84650b16004400c83490022008c09a82d105ae0f0c1fc8353014a08ac7a385fd0f2a0b4c16b8f570282050c1e9882886cf15fc77543538032004447f8349810e3a7a125c18702ba034c011801f08e60b4400882d505ae0af42dc82b5041a3d1c1258349084e106c1fb85e3027a4234566899b073a1f821a4c2b5003e11cc15e820d1e8e17fc0698f71004605c4851424b856a007c23982bd041a3d0423285128357105c213418782ba0aec0c3894f057e11dc232801f08e60b4416b858b056608347a08f47049601b41e181611071061e15d80d3003e11cc7ff818720ba3d1a0c3c5fd0bfe17ec14581871e21062e0da8073130505761a481ab08ca007c239815d06a61dbc0c682b3057608340c5877086a7057415f876e82bb05741a982bf0f3d0d4e0ae8763036a0fe416982d720ee0afc3cc878b028601cc0a886450dfe111c3cd806f08421e74553879682bb1d8c23b846506a60d9c2c5815d0891062e28b8acc82bb3bdc30181b507f20b4c16b9077031601cc3c587bb02ba1bac3dc84230f81062e2bf847700460b4c16a8af7177e2eec5b381bb094207243c5818b0566) (q (ReplayFast.packedGroup 6 0x18de6848e551bc9188e4f089db1b9d18665fb8fe11a0518062ee851c802300441f745ff8bfa15522f9c171035917c615182328bdf09fc2f745e9931e36f22efc48b091e334a2eac1150359174e01983748ba3089426f85468b9f09fc63e42c78cee0b1a1fdcf5b014a0fec67f82191af9172e1a189808b6f16dc0b845c78fae2ea47c8852d194916f64ab8acb145516e620885591cd640bc082441189d2126c20845b5944e27a20a2c145023d03fe20f80fe899716440f781f1179d018e2588063194901862488c9280bb018402e81ac898f120c25184cb04ba131a2d9c48d1e3916c600d813a82ff05fc0d645a381a63c2c2d1828b035916b62a9845f08d211142ee85168b473d0415180a10c5608346668f188b430a3414585790b2b02840d642fd8b5e0bf22c8cd091bc607cc5ce43f3865e0cb427883f28b1f37846da831b061a2e6c5658dbc83ff307460a831b061a2c8c5658c1680c707fc031435b83fe0d6a223c1ff088d04f60ff813c8b1307fc33944e583fe13922bec1ff125515e60ff88768aeb07fc2bc456983fe300a2afc1ff13c909a60ff82688aa307fc3f5453183fe213a296c1ff176914760ff8d2e8a2707fc74a44d383fe3e0220dc1ff0835133e0ff8752899b07fc73e44b183fe18020d6c1ff035912860ff817f0ce511ee0ff8063060d016602c8f4c88ef198c30a905288eb0c6c311447380123eaa237c3b91ae90f9635986d907c904d601f813488db12fc261894887fb275c1fe89ce88cf00f479180be88cb2bcc48f445d88e2118c28944518012418a224c2e905ce002474443c98cb209fc341433982221cfa157c49512c903be6d18dd104f633fa06ec1b901dd005e00b80dd0ec108e65a98fbd1715037606e8820833b04945eb40dd868a2062010c6bf0611005e01080168177321c63a827b189d008629787b109a60f2200bc82f01ba005c01082bd0671008600e800f0042143405e88088043073401080c90e4e071c00e81c5001e02ec11c87890f6a1e940d880a701de18d431b86891d5e0dec0fe87ab055e05545f5819d182508e60e18a37018a153c11c40218e4e070c0e28757146e03142a78020802f037400b402191ba2b34404875a802f11e4233858b038e005c233846f001e00844db88dd1cbe0c1c06a8c53089230ac1868818889311d4350823881bb0aec06e82bf0c1e17ca031c0631921111e20d818e8147028c27a820a888b07fc77a443b9fae03f2140c5af05010ece24a83b320d110de267845109990d6e2588c8a802300441ad42ef80220bba21ac0110abd05a60088168832f00440cb44338022278a214c0111f15099e0088266884f004444b442580222072210c0112025107e0089004883b0044770441b80223e5220cc0111eb9105e0088f14881f00447714403802216ca200c0111cb90096008802487ff004423d43fb87f6084c60543fb99de08545f943d987b2395a1f3c5c909fd0f8e74384ff1c1a172470443d9843e088462543cf8d0233da1e4c1c316d228da1e3c9fd146a2d421cdc5fb0aad0de6233846f09ad0c8e0d9832286e716dc49f436f8eba0c4216ac38305a9080601d820086d312442e34353877640c219ec43b0b690ce66fd81cc803f026400f4085810a2c1a19bc485174d0c8e30385d0862313bc3a542d784221d6216ac46b14190b4e3ee8c8c85a306bc3a242c7946233fa161c48909f50086010800f02690ae635f83dc8503055c191423b838628da11cc8090be507363fc81aba03617f422e419d84f205da0c3c12500e6053a0aecd0704fe32120adc3cf0611056630284f90b9905362ea85e90ba5050617986c50dce0cf42fa9054827b152c2b441378922120c68241279ba231f408dc27f19fd035e249850e8123035445b8c2a81072dc45bb830d16dd008e73d8c37062a357200fc22b0c4d006618d8d8e8023006400887948033046c04182b9101500460d58159002220b406b8091104d004616982d720ee046c09e84250282208c3ca80d7104e008c00c801f0022186409b8127039904f6411813d0283035c0ad8826827b206c09e82f3105104f608d80d705a60b5c2268e25104e06ac201814c823720d408d813d080206aa08dc18708ee119406b8589033a04f4419857d023608ec0a0882302ba0cdc301843905a60b5c2e7874304721c2211dcb15089a2c420aec2d31c5a1134711411b827a20cc2be860302ba208c21c808305aa0b5c40983d9088e0c4442685ad0b9e1d0c08d85210735061e2d681aa82bb20cc0ce813d02ba101c1b486fd0e1a1bfc39b81870c16173c2f885a282bb061c09e819d010620cc16a82d7102a0c4442883fb06d21bfc39b815c830f20cc0c3813c8357020c16a82d710160c44415415b82b6394a0d1c4bf1c15067606b882702b6068c23b846501ae162441982d305ae20d4415857d033a0dbc296419d85a60b5c0ce8e28834720cc0c3833f08ee119406b858905a20b4c16a8ee910450676185881a830f15f441a415b81060b5416b83111015050616a8e35089a38da048ccf31065020e419815b0c0616bc23b846501ae020c2c482c305a60b5c0a080910832209c415857d086a100483b88290b2a1ba40ce86f10dde1aec22687370e8608ec38585a10b9620c428d84bb09ee1542048c79502e611dc23280d701061624419802305a2004416b8091085a) (ReplayFast.packedGroup 6 0x18c25a8fdb108609445278687042605f425180490012009c020825f00a2155c51d813d000d014603180531fb6210c0be80490082097c2418027096a094452786870426128c034833f06be0f741ef83c507220b8435386a90c22185418084c7099201441278a4d1fb22402024c05300c612d47ed884304a2293c343821302fa128c5b48b2700d21714043841f027a01242678b3b134a26ec471815513822d1c16280cd087206dc12f848320a61c4438b86110d5e0c041e2814307ae052c1c88afa84a32fa40318b4704a1070627981c0845316fc114425182fa097c1868212843f13942e042138dda084c10f8c08842b0b4c7b48fcb1a4907ae35d8125122e0d520e6c551018505ae34b8fcc827b05f41f681f103d6085466a4063839a018c108822081530844004801304161f3a031c1cd0152018c00b80530422177415f80c10a0a0ad4104853d06760d6c20b806d087e0c0a054c1cd042201b42ab80a9027a3b3a0adc15b09c902a60298063042201b42a1825d015213a424d8e5f0ce6002427281e1146e09440ad833a81530844029806300da0974535816b00a6018c10880a902be0acc0c485690d5a30ac37181f504a10976275828e82d709740b5857f1a210a3e34981d5038206b414784b084bf1bbc109821f180d0706152820882fb1a84109821f1819018e031902b039a0704029821117d20c442a94063839a07042ac817d0306096c02982110aa60acc2fe85fb06fa018c14585390729070610881c1104a40ac296825f00a603f40678843067609744dc41c182fa084405880b50306070407b82bf0c1e1a0a0e0c17d039a084415f81c082fb05f410881cd044301b42a9417d839a014c0be8b2901fa034406788430442177425886d9051a0cec1ca422180a608441608543096e0c1c51b8221137105f60e6821102fa17744c28fd714720db42a584e90db212c416b828d072b28dc4dc436d839a014c32e855702063b5420f8a37008a171c4dc417d839a014c05282111fae150c0f08a3703820cfc1af84e9060e0b5c4e3893b138243440be41c18aae0704294425f8db2156c183422186760e541b641cd80a6432c1088221057e145415981cd00a640ac2ba8be88443014c11090b500a64322110c22100a607348158211056a15d407e80d100da2fa42ee84b10b3e1674184833b149d08860e680fd019e0344412902b00a6084428a82c1149e17bc110825f06b611ea129c5dd0db1073602990cb00a608440e6825305660afc05880b50306063428a82070802096c22786770682293a129c1cd042228e40298a4f04a63f5c03685b70e8a0e9c15a85690d7e0c1416b90171a1d0e9e029821100da073451c8a4f04a63f5c2db82c10a2a0e9c02282d70db20c140a4825e874f084484680c304b602640a48cb10a71094e1d38103008a107a0e6c1cd0476094c3e145b7851a078414584b10aa2096c15385b7125117be029821105ca1b12295c01b01b110f647088ea874f0b5c02982110d02289c10984690e36254a1c0c25b0aa205c21b6c07b043e19ba16bc05300f61b04109843d0031097e2fc82a10525096e07b81ac80a7096c029821104be022212dc053074e014c108825f05ae0e0412d805306da0e9e29386ea86770cec10f82150d421bb418a8b5086db014c1b682d70bde0e061c08249048e14ac32585388703014c362436d80a6084412fc06d1e8d09760e486a103ea2c7c10a8b5084b7014c10885dd00da1bc412440818a0a14242ee870880a71934029821100da10cc04080d30da50206108806d0aa60e04040800b007a00fc35d825b05660afc106836d111615fc1ec425b84b6084409283a684b7097c12d825d10cd10ce009843284470fb411188448cc72394092893c8c9b014c108806d0aa608443268e9f00a6198a337c705153a0c6c4aa466387020b5c74286bd098a12fc12f8075111119360298211003e1cfc03685530c9a198c337473f8422034c03686d38b420932337c05305ae1b6436042219d0a088435e437f8e8212c2110c37f062a19bc1108bf086ff087c1118e8520de1af2029c21109d61d0c2ee82b50e7e0dfc02984b1051a1b4a3a2ca3917851d0e10885150a4e155c2d183568e83167c1ee425f90ba097c475473f846a073429385090e111c9e7ed80fc8e170a440d647098b3212c2382cc29185a0c5459246f1851a12c2348c06f0d211bbe7f88cea8ddb2fc410a8cec8dd7155c0378f4106c50cee59082130d420cec58f4433801210ca2cdc43f0b360ffa374c47104191b9e43888bb18b622e21cac49b07291b661ad83068da31b4464f8b49061e32aa368c6d106360c3459f46d1967a0c5464b45998b3a16641ff46cb8bb212c2278c4f109611b1603285388d8301ec11080c68d771b045e9822318b90f961f286a68d5b0354371831b18551a86678821517f11a7e095814e8d331a5c767469385460284315468b854606b214bc5dd0961031e14b8e0517620c345dc4019818e1a2c00c8b808d170c341878b84885310a4341c401035910ce00a84328d0335943408b57063a346a340c31706322d8a339c49b0a2d08be15a822e8cc701147bf465d88be11ac0cb40078906001a32cc54f0209094643e8251134912de0f084b70a26150a32ac04b094a415a268c26509a102fe2a880be8bdf084428a43cf8bde0f3a327cedb0d71))) (q (q (ReplayFast.packedGroup 6 0x52444e88a2818702b45b48b271fb617f429386f5011a01c43c68e0f0526106c06182af1ade049a106cc7d04fe3742061c0ad0a4e1bd4046836c815b0ab4061820d06be168c05682a11e9a02d605a8fd685430f742cf86bf029212c41508c2704b502b6061820d06be0cfc156808d01fa03447768a21143a288c6b680ad14a109361268b7503c62d82156c0c3055a168c02c42ad818601a425d808d041a0cfc1af8b271442281450e8a1511ea06dc79b85611432164c24c420d8aaa0f34061c553055a083414685430b46030c0f042ad946e083647885570a2e154c7ed80f90a863d447a0889b041a0ab41ee4517964e23c41ee859f09331afc1bfc4b102c70a842b440b58386004c0688147016a03f2061c0d10026002440b805d01fa030c0b2816286db35bc59b421f9ade03120d0c60b036e06820b1c1a702c6087a1aac14302a2050432042d399620b4a188c6bf176e41da169cbb720060c0a148c16907e109762008025035a0464149424f9276238c4e387f3138107ae3038ebc811b02340f5835f049e08440f5835f02c20b4c80a85e50a86205c307808d04ba0b4c00381051456065c76a8a272082126451b89bb138a0d9c4e3424f85a613a408241eb84220b4c0f5849b06da02342748b2906fd07ae046825d000e08442d181eb1456155c2928ed5072907ae10885a3011a097416980070a9607ac51b828d176e1a642588a1b0b22177421441eb85a6001c10881eb0a8626e450d830708f600241aa41eb8bba0dfa0e9c5270de902360468211024703ec0f5408d85a6093c2a58e0f0a4e1bd412e8007042214bc06d8acb0b723f6c5938b6912ae186c40083fb09920b2409b8101121629144dc8517083e106c0e9802706220b7c35381c902462fac0468ce8849f093c12e8556849f03e41af8fdb0a5a117c230846305223d041ee8f51049d0a46169821101623f4431381ad1e160a44258452d85a60d7c108836d06fd14a667c8db704f6367a28bcd511a9e05d46a343cd89260f32275c7291719097612e82d28993001c60a8cf9043235da188cc7b18f205d463342d385a60c442ac44b7894a19ac30f44a3800e3d3c66b4483808a343480a4359890a00b41ac443f83da19521acc1f3188d05d6199835902ea299a1e2c00714610c461888e6b05a610fc7a084b7078a001c2418d068127138c049448386220f14251843f090633341698007180a33a466b84e10a3a3aac67e80930bd23fa4513409381260ccc36f82fe898f133c2d443c5878a10fc7a084af05a63b521e2c4c7078a10fc24180db0326001c19d8d590922012c0f289c5209e0e442c090291bc9131e21f843906220b4c10881eb8b5207ac26743c5887e3d0416983c5096f12bc76a43c58a5e120c21f8f4109460f1425b80db0436001c6a3833b0096079440344b7887e10e21e2c21b000e036c02c8d47067600ec76086a70d521844367835d08823fa42f48e9d078a0f72251c43f05a60b1a241c2d3087e120c00382c708720c4c18c85e90b2e0cea241c43f06220b4c163902f0676001c18585e900b616a219dc007067510fe666821106220b4c74b871a86230b4c108878d159a3a5c1888554887b127472f42ad8292167c0d682ad096110a6549857f15290b4e1af8211085203dc21e82d31e82154c1ee83df0292096c846800914820b5445142d3887a403421482110b460b4a21ec42906be08440c9843d1e820f740a4859f04b6250c846829300123d3221ecccd0422168c38d433b867636d221cc007146510a6566842909de33342a94429959a10a410885a31e4d10a607d8211159a10a415282a30872168c2a98fdb0c3510e607c82110a9a3334258870b1e1634ea214c0fb159a084421482110b460df42a94429999a3f6c106441796a60c6467c44038632201a1ebcd0519f60c3467c42ef8a0a1b2417783da874f141428484030e110db62ee84e70a2d0d5684688248677001c4cc43238292167c35f825b0a26309a180c039189d0b862458a5481530ad47bd40078422001c0be80a88413176428e40b1814241e2054c00709b20b8405480b117d107067648b6d07a502c600380b104220224535907d0152070428e86bd199a14f479e820900ea01e41ec82b50afe2232054c00709b20b84054415f8dce22d2054c0b104223fcc0588007011208440368ccd0a7a39ac0af80c101520afc1598eed00c615a402942e1933a02c600384d9016208442d140b1800e097410880b1000e33345f4820b03aa1c9a147c28f0cd109360f781e919c102c6058821100da3484069806d049a3d1c16bc28d0af102d60c180b50a5a10a2169c099175615e2058c0b109b2001a147c6010e5d097e28e8ea88163001c058825d842205f2128c7ab0f961efc191878884473c1480140b18446001c1bc82510162060c05a840104b50946111800703260d7c10883dd01ee3f5c7a6824f82921afc4a181ac844708440368554842706243a241eba1763e420bec493199a135c30085168297182c3018aec827b123424889ed1a89035624a85d90abd018e24a86970b15014e62980d5061e1b8a003c211000e018c028c03d0b524234267400780c6001c04440498d1615d2003c00700c6014c1088b271fb62da45f4820b040e11a41518f510446012421e82b3083607aa024c21100c63f6c029800717d2186c2a9400780a6) (ReplayFast.packedGroup 6 0x9aa0a5c6090295088e0d98746841f00ec7fc42058a12141402c801707fd07ae13f833683bf06bc22941d38c123fda074c00701d10706112854682c3371c7758a671b05042e3d789d0818733e46da82251829024e0038c4f190a08945eb408d99f633f466b8cff012633a2038cdb719f209fc63b405980e20af4046835f00b20a84046807106be01642ac8231011a0d7c02c88f11676015451d80710ab2148c36d878d1c1e2b2c208850b0a4a0e6c36b8b69032e0a4c44e87ef0ade1c3c1fb817112ae042c10a80ad93aa15fc4eb4059815a0f3c03880ad018608c4038850b09ae02340b0805906be1e3480140c380e202b428584d70956152421d84cc815b02341af80c3015a110c0b087d70952074a056c08d202a01c422180c3165a02e41af81030a461b6c6028f9101a2071c20c811d07ee10b41db85ff014a16e4254851b07f2058476a84d70fae068408e83d3097609c40b885b503d6070405689cd13ae223c4d940ad83be02b20f5c925123a249c447890483bf01e40e081df0afe25ec3838ac683bf2dec0f18d2283832b14383897882e32a5454989631216169c54640c3811a0d7c0b0805900e2030c0b880f5016602dc2ff8379215a09720b8c071011a110c59d80cf02c208cc158886c8187064c046844300e2030c05980f5016e109c4a184ce81870234221852302c201c459d80cf02e1023603880c3046201c4061822b1e8202e404682b103be07042ac41df80e20ac4061822b1e8202cc05b80b9011a0de4200820508be070404681d38bfe15b20e0c3dd02921afc5db83751ada0e02061c07103be141c0e9902b011a142c594850d09ee070474f82bb01fa0ac406880c304760942061c5990526019406181e083bf074c0e080711d3e154c158836683a7023403881eb0a0e2da42858599215a074c2a584b10a1a077c1ee838502921afc1338123176e0a9c06141eb811a074c0ef807107ba08cc0a486bf1ea2048c23481ea83a70704046878d0dae0a4c0e9855683bf149c2198f0b03be2b8c03884090a4e07042a942058446135a0e0c1c1020a01c42a78233011a081459683dd0b3e1afc2588f4d00261b72102c1c11d3d07ae2f883a6838302340e080590571070603882bb038201c47ed8b27040a3fa41918885024507060e0878d011a07ac02c90031e0d07ae0e080710a163c1478541c1811a1e342ff829303a615520b8c23306da083a046c17100e2070405981c7016e10040f5808d04b507ae03882b10e6205c415e82af038202e405b86e104da02cc0f581c7180a040c2aa851d01a2107c2918801084a0e2424b88a084db01c405981c7016e100407a808d035905c60e081eb169e0a1414480710166071c05b855901ee0974033840104b604640aa833f181e02e4052826d057a154c29882b1146e0664205817107de0fe41b884828933004c0f0436d853a08ca191cd6d02e107060f5807105120a141438f0b05620704191854d0962309c091836c864707ac03882851e160ac414383230aa5070603881c1046507ae038823100e2142c0e385070b3207ac2a4854f099a041421dcb2702c507ae038850b038e141c2cc828505621cc415d850d09ee09b421d8105104a2ca451b80fd067e12c426986db0b5617041f883f9090607ac4fa88ef1296182c43c4483928a27bc4748657136910ee59382770ad22b2c44e83dc82cf15dc0b3873088170f2c08e806708311026133838587ba0b541ef437587ba0e1483b430b86ea3e1c74341c18f1a221c2aa40879fb62c9c04383dd099e2e1c5b6817081870f7406185f90381085610a8b3703e2078c3bb830b1ac50f3e03882310cb10f364bc8ad90ca229fa1d3c0a1041d09361268b971aaa07946814371945e252c528894885df1104177436d80e208cc07e80cf0db90d9e038902b0647221c11942ef8972101c204897a855b1b7411941eb83d6102c0db88d685433d8403841a19dda3fa47ac412381f206b2061c59b096102d609083ce811b064c4a1407180e202344c940ad8c2e078c0f78b7280e301c405a81230a4e02b452080d1057e10ea056c0ad024615340614123815a0d7c03881230542068466684af055a07847a08bdb0e82144a156c009211a0172150c123016a20940d084af0b46087e02e81e08343048c0e180710aa60e9c2ee8444824702b41af807102460c8c1ee4123815a0d7c05a80710186064c15a80fd01a20f741ef8eed0d7e3a2c83b40c3816a28da056c0b500e21f5c05685fd0a4a149c06183710d923b5451383db0c5a0a4a061c0b5043e02b205ac071016a0d7c0b083710d92030c37a8acb07b618b435f40c3a02a0d7c2ab85551b022da4177857c816b048c05a80c315960a82061c5a301863d4402c85ac818701c459382b50ad2168c04686bf1442287447a89f7142a28140d08a18816b01c415a85a30f1a02b42fe86f515960a4c3988a2c815b155c0be855480e3023405685230a4a01c406180b506be40540828eab144e120c2da8a111426281c7668366816b030c0568527055a15341b68a37016a29021b6c0ad055a1534061852701fa03445208a36855b030c056821f811a01c429385251daa087a061c0ad011a01c42918acb1fb6030c1af90151d960cbc5108a2306ce2852061c0ad0bfa0ab456582a101850ab62d484c7215a060c14f82c08543149c37a80f907ba)) (q (ReplayFast.packedGroup 6 0x381c18a8e1885df0bbc49c8ad28667082479e4325813a1652024c1d500910a861cf85c905410c8649e80a710fd0a86150871285f7016443f42f580b222b2161ce8105bd0ae60dc81b310b50a8674082c2853f16142c383fe853703747c680c913510a562a880bc842f26cc49e89d70ca227420c2c4c31479000e591800317290606222821e82df01641b141558a3a0ffa09acb9b16a6089459141239226130448a405d80ba3d3208bc00709f21502080c0d303a903ee08c8276810f2d944e9405180a20c2202dc12d0256235a02bc287053e06b2028cec906b500f6848844e803b007404485a9099e015c02d80f501f62c9c7ed803d089e06140808050807b0224028801d017200f41ee859f0562021a028c05100390406080841507d641dc1ed40f98c12085a05dc18905f5022e2518d5880ab060c0d6404188be3c6a018c277011615a2013c95f04ae25da00ec01d16d23f6c5938134803b00740448fe300aa015c7ed80410b8a2d1c01882b92046118423188a30d9a0d241e7401d857213640138031003a0f6c2c6859f057a17640c0401d803a02240138031096a0ae41ed8117029202ec83b409193aa095c56a4069952226e412b8a44804f00745938fdb16d20ae426c8391011203e406d8031096a0cfc034812307ba113404882bd05760ac40b783ad1116104c197889910d608cc19881fb0542009c2178a93124a2acc562897905e6049465540278e7a1ccc351869d1fba009c1f783f10b56055414d8a7914e5009e003810102e210041458321004e0fb419282e282df113426c83c302de045e1988c2a8123007409183dd089a02247ed82b901f200c425a800700da024408b82b50bb212c41468f71079d045e1988a051432288c50a8a2111ea045c50f409189b20f0c0b78090822f181408b4123803a2c9c7ed82b909b2022407c8031096a0f543bf814920ee35b40918383052a0bb615d8100852b001c4a180919856024410ac99114221304507416f850e1cc4101816f0245060603684b080633f6c0184167852a0caa09ac167026900c60188b27026a2da40b3c46f0301042663b839318fd02ee0b38122815f117c23483a6806302bc7c780af003a0ae426c808901b60f7c22680bb02120cc46d98c831bb60e8401841098bc2163205dc4d907460852057c0bb05da02ec1c882b909b2022406d83b702120cc4018c86b006236cc60e8e851906376c1718f9d015d042605d83ad076e00c41c882b909b20bd41988db3183a34146418dc31bb6375424882e302120f9208cc1190ba902ee15c84d901760cc61af8a0313a612fc4ea4101856217ca027c29d1599007608080410112013c00d801d0711013e08080891c1e01040278f8f1a1a0eac1f9410186820ae40448ec30662013c08080cf06660f3a198c2b909b20d040448101019e3b0c06d83311b5a013c6e68dcf0912306401a8cff0c460ccc1a380a30c6635f4358872120ca18bc2618702868f306431183330d72028c6be43418112040406782f5009d0cce11984f506910cc60278fdb06660f7c1ed844f0b3e0cc2199cfdb009e0ae407586f9089d0a5627684f0830306042234215970602ea09bc125029d00c60188039006a2f5a027c13716d2022459383890082383c2678fdb08363b0c15c84d9009e12d41e7829513722f7415d8662826f0ae409b81619372282c4e9413796d20224593838900820ae426c804f1c1e133c25a8ec301d60f3c22781611d9a085409b4295966e058608080cf1d863d440b08469069109065678ad70fe625da0b0cec3051a28ec7a88297113d05764458898826f0f4c07283ec809f02245b48fdb164e036c7078ec30712106c26780270082013c6e08c7d026e1b7436c824112ae2cdc4dc4137983233fc1fd8d7d09c6193c13c827f052a368c2098dd0809f2da40448b27071201047078fdb08360ae402780eb089e3b3403880bb062e2a44299812f82ba3792075c341070d013e5b48089164e0e2402080271c1e133c7ed841b1d86013c22785e51d9a210c097874d00e2255c16f86a70d6605842028423082a05c2027cb6901122c9c1c480411c1e3f6c20d82b907ba0f7c7e1804f12ae1dfc19989b8809f0f742cf80891c1e133c1c28b69164e0e2402080271fb6106c06d82b900ca3b9c56586bf08be11a414b8277129a14441598071017608440278317026e0494075412f80ca04bc56586d908761afa199c0bb09822ac4775857f15ae0f6415e8333068e072467d43d999fa09fc63d43d3800e1ddc37b83ed06d2023c42c885e817702ec68243cf800e23b21baccfd1b4209ec6e3413798ee2f5c63d813706e90e9e4fc850e8703001c1c040bb990609fc6f140b5816a02ea06bc5bb01ad0cc6400833109610906146824109610e2620f8100870f256454743819126264c1308a1e86f30e1c008404f809e259c2e5898886eb023c7d0436d88da262c262894686cf0db41b3437186e2095c13088a886e3233c12a8a6e86db0db412b8261114d0db6536825511990d9e43489f0806330540188c7686bf26e454984c115210d664bb84c112f10cde13f8db684cb117c13243238982231a15cc05901110a9e6418d0504f23692150cd2b1be209e465b427187b218da136c0070bd109ae003899e84cf0c541ac42638686151212ec1ab081d089e003822684a3001c131423b800e) (ReplayFast.packedGroup 6 0x7bc00380e70bbe00b40e786650e3a334c2978e868477334410586b7195d017e00e8b4d00b207d418d830f19a232bc2568eed2166017c02a88da83eb321c00e823b1699039e64380e7003a2d340f481f518ca3344100c4af1e0d039e18c8be518be321c003801d169a13a465180e704023314333854f0d5e1b0c6684319803a2d3464380e105f5039e18c805918be321c00e8b4d01ce07bc43e431986320fa600e8b4c8383121429984570381076e62f8c6503da012c252802d07d218fc0ed866087d3001c64343db8b7a155a1c7c3db082a0f721c1c54f089d0d260038619183608946ee431181a600c2156c0450cf50aae1fe89d0834f134c0d34247824a2502121c3a50b6508ee00381ef12b5086633286950475082e24281f30cfe0c5423b41d58c623a320d1c0590d2105fe20e886c82ab2a94855414980ea21fa0a0cbdb0162063a099c627048612c2098c4950bae14142a4869702a9048e0c98f2a818b048c062410782de0d8207fc19f0c39031e823838e8187032c3a781410c69008601089b8806300740814023803a0412010c6710046113c14980231ce2016426c801d00423a7c06183bf07aa0aac08380311435030e057815306220f6a057c3af204900c602c83cf057a02b2011c031003a00841ee83df048e05240578e9f176e1afc0e380230dc102be07b84a104b500c600e80591d5a13641ee83df077a2ea40578bb700421afc0e381110dc2107c0bf80fe804700740108131083e0a4c07e4021804604cc01f8043104a03f474f8047001601640188211057a08cc1a482ad111604e4158903d08d211c42dd83e30722008451b8f17018d00c602c84d90062008c0998043007e03f48158e9f008e002c004805901b607542ba82e50b7628dc4358993000e030c0278139072239d41f48a1b034500c6011803f00863a7c02c8acd030a281447a83cf1fea264a011c059008e008c099851502720e44005803f00863a7c7e888252056011c006800900b2036c15a85e10bba00c41c1818107d228dc4c98a370432082a099c059057e0aec28a805900860aec09982bf007e0024205840f09b228da207ce9f00b23d342c683cf05961642205c043007e0aec15983ef159a264a076c63b01d9102614484b0806700cc0e743ff889a05bc35a434b952222b41a58a8687ef36945c581f319ed0fd63639073171d0fbe81580fd01a615d2043c08713250f9651f8db487c70a341f242138462084a149c189021908de1de81388417001c264874d03470a4c11c410f89e6082a063c23701b60fd40b880c700f6041c3378e21039e0bdc3338665021e18c438e85c90ba60f8c0d18ad887db124c01184d087d717d42b042f988920f5417c40a1850e02840d642a987aa0e3200fc5fb003e3d1a139cc2b0a6a0aa2091c12304e50fa635f900306110ab606782ac821f043c68c436d86da24ec4b584c112d10f4627083d08793016426c42a9879237f46a2827919a504f609e8eba8143028415486e901f50f9625984b087a3121c2808e811cfd08566528a1a830b3e8c10a85eb0309086603d8019043219ba1d1c1ef1a550e4e02c8aea8573332c15c8974870b0df456641e389d61ca45ab81e316dd0dc61d18bae84a32ce41288b9c852727ec82741478bfa1afc149814710e90da613b852b114508a611482891d4104ee021813a8187001c061436789ce0e120a5c4410295090e277824286c7005c02c87c28607016416e41638bf6058a15cc1b70571090e12181d484b30c5470f425184fe2d4a011c01d0045091e1d78a2c846f0d8c1b48d1f0902346a0c5ca8901f30f5454540af87a20f72041cdbf18e22e72011c18b046203e40118a1b048e2094057847a8047062c1238231104a3a7c11682bd01b603e41088303113e057451b847b020e01ec00c848f1c42073c332869504a208dc0118082848f062c07c822d06ca2ea41238a2b06ce0af412c857f02ba0e22186c30d174109661b889af13e60964446438987120e4c18b8319179d0f6664d8cc106362d0a123c24700ca117c86b43959a12356c0f28b9c81f303e40c5c2bd01ad048e0f481e316b903e611882bd01f23a7c181839481f3048c15e82b10576062c1ec83d501f10f6643e89c3138e24ec4e288e321a206c4302857f208a0f544df418b8316163409c83d3946e0a140e943b78996350c3798b66831721f44e189c7127626c44de860503620a02010c4730ae20082091c1230462041419f80fd01a23a7c15d82b1057a227c0f08a37042d048e15d82bd1c9a13dc0af81230315074e39a80b48317074c45a41238372052c127844b0dfe1c0409186450a3201cc7f3814f033e062c44a41d393822a7c4888aa100e613041308b988247244c471812303a624521d3c27917150e8e0fa81f116ad0c0e07e80d10605097661783971879043e12e8e12821b2f0c47b810d021e096a12ece010d4a2eb2123c06504ba31541234303913e0782169cef119fe37340f98b9285570c0c169853119620c14235805f0555069e14382890556069c0d6439397660c7470c414b8296181c3068af087133904708831b178903e65498a91115a242c545833101f10e1e00585b0870b176c2b983e88707147439742ab835a0aac07d436386d2123c2428e1886bf3fb44f94347921e26f403988b0868305941f842c3858613f2083c1071502)))) (q (q (ReplayFast.packedGroup 6 0x181c1e6833f01ca24b474b410b804e001c0348a2113aa2b6408588c704c22b5429385571e3201bc15882bb067e13dc5688a7f0c7a25e2085c9d5000e2884013805901a6249400e885312f23ab474f810d024a0cc405140918a4e068a034c007057a2882013c091057a01a401380591192298412a89d682031944158890480d301a4013805901220aec080810b0fe621ca085c02701220aec2e1810b021e01a408081250c0e09548038a4482030404472410f81220aec4af8255127901a6087802701220aec2e1805900d2180c2bf81a110c606964398ccb024a03d482283d511810686034857f0c06043c04882bb0b860684080825500e606d44af8931126e03d20d0c57f0c06170c49e88e50cc606c40bac0f5208a05d2087c02700b2043a0c4c3d501e9043e46189d104aa296a080c02700b2240c12a88628123009c02c800714c501a60138059118e275412a8a5e804f0f3c01383cf02020af403480910312043c4e88c5b13a9043e12b810e8313296c62d8a5e821f0af40b98240812306845304069879e043c03482bd020202445308a5d134e130c0c48a5e812304041e7810f00d20af40d08331031202420d0cad704ae275a0c4c125035e180c2bf9045032201e40bac3d51399043e1e7810f023f0af407a410f879e009e15d802712790406491890304ae239207ac17300b604e42c682cb0051016e0b9812500b6246a068c2bd0181033e1d18bbc814737d45a4408f803a28da046c08f1e662f32042c39f005101f602386e080bb0224515404d8422016402681010b76013400380f501ee029402e8cff1a0e341429980cf01a60344108817503f6001c02c82270d0a26ac4c389dc80bb0844026810108c211a406980cf040e071400380f501ee06a40d2805d0b6a392c022841f077a0eac14e811e80bb001c03e81bb019e034c07a80d1042201340ba810109ba028c10381fb01ee021402c80db00ba2bd45cd8b9917262e4429982cd053a043c5c58b6b1356277425284d506f60cd438887170e2a1a3c32f86d50e3a15942b1835d09f6181c2fb407d891612146f0405d842201340808469000e03dc046818900ba012c1178d5880bb03dc003804d011a06246e7802d019e034c07a80d1042205d406d807d00ba18820c4c0d30422033c103800701ea03dc06d81a1053a043c6d18d5303da09e40778dad18fa06241e08138834314cc06780d301a208440ba805913a5043e06980cf021e01641f1408d819e034c07a80d1042201340ba810f040e001c07b80591bc2373414e808d00960f8c6ab417585ca28da046cda501b6100c153827b1b66062409c83c11bc50176308802d04220134080846901a6028c00380db03e601f431286290e3a1c6402e8dc519b6192c6de405d83e600b4108810108e2118426e80d301a2033c06d8533087e10dc27d80070422170c2bf858b05ca356a026c00701ea034c07b80db058e10e402e826b063a02341178bb708d209b40268175005a07cc133807d0a6618843088cdb1d5637120bac0f50872034c0468bb704da03dc1178469058e0174135831d000e033c06d8d0719d214cc0ba832f19f9023607a843901ee0b1c02e826b063a001c02c80db146e022c0de84a5009602346838ce9080614cc23f866d09c20cec3e28363087e1c44022865f083e00ac6278339022633dc2b38d00811b012c06d802d00fa1884730861e80bb03d421c80f7058e001c06980cf034a016406d805d0116012c0d0826d0626077c046802d03ca01f4310861105fe35ec10d8dc48117001c04541df8b760cba085c10b13920ac40ef89b88217198c02c833f0216113c78b8ecd015a00a20efc9d7136616bc49e8157042e016443f89a7019206c4472807506aa27344ea80ad07aa180c0ef89ca863328dc4c9416f82de0daa096c91b025a234218bc3cb1de50bee33e856a8587153403142a985f6222211dc06d1e8e0f3a118c8c5064621fa0ebc1d710e102ae1ec89ff07b20c7405541ed809607b423a40c7818e3b620f3c1e70462408c59c423183ce08c46418f051d65079e24b8c4f03ce320a118cc4f03cf07cc0f38b3912663182117c3111da905fe0e2817e845b1224743421988d60862054c0590151087e24482c28433118c1bc420b84fa09fc67b420387b6035a0fec321132503f61548202815308b428a80a901a6007411780fc81533f2415e80a883eb07f41e341db895a3c1a07cc3b5089d035e07c805901ae076c50240d781f2016411882bd113e035c07389b881f307d415e82bb056222b44b181b114e62a5454986030afe0a04485856b1512316c49880f9151d07d6502800703ea2a5440b89b903923b3c684857f152507d645682bf12c6030450289a11371076e1088515057e258c13280071216049414789b90392313c3a280e7803a28dc070ce9f104a087a055cb49062e2cf202fc34f20420372014cc5f00be00a40fa8ca280bf00a4651801d169a017c18d84d919a100a6014805f09b100a601483e8811f0c740e04029990e00a45f28cd109d2334c29a800718be082c657806503b500a66688007005203840738cbb011e02ac31886670cfe317a073ccd101c2001c35b8caf0d4a317a02fc01d169a321c02f8be501c2039c669852f18be07bc10c8bee80bf317c02f8ca3063232ec7358c87000e00745a6852f04750c6600e8b4d190e) (q (ReplayFast.packedGroup 6 0x22c3eb80930116016404b8935012a02e400c80871b9d02560458045087a01647338e6b08be025404b8935085608dc5f640979cd601541694095855608bc0474093857e0af40e6408d850a0512045cf7301260f54733847d09d239c4022843d1cd6000404682bf057602fc00c8f7f0516023c04a852f07ea10e4136808b04d60c5425b4095811e0064043812e811b39c4022843d1cd6000404a808f0516023204ac0bd012e02540d6828701c7343c4dc40939ee60eac27490911ce2005c022843d1cd60004049826f0182236c1488a7106d6393416982bd055626e45e082591c79024e27482bf14e20dac72682d301260aac5f6409386820aec156408d817e0a52007cca50aad0006000849b1cbe002412980010936397c0048093001e165c183846b011a065a049c89f02b6143a000ce7100020d4c00c812e800311241de800106a6023400c8126811b0be4083400180020cfc001c0f900a900061a98f7305ce0ba422c8c251dba3e3c22f800906120f2c049808d00060002046cbf516be34dc071853305ea2a42000c001011a2cac5e68f33038102360468c4304fe2f7a000cc41178e0894000400382a207cc0f880028127116476e8f8f05d20024173845f06120f2c049800d08c630947b983530286054600c8dd482870c7459581eb1689024e5af831d1a6d013e0278093041609c209fc58d0e5a04e40144133867e0552019cacd00710006071848b006621bc333800103a9030e0a181b500ea030a074c6430c8e3abc28c80e8816f25e4099805910e6235c05b897312c6265c4b7413585e60d1418f4133927a0d6446b80190266258a05bc96312f2006405b887300b225dc46b84bf127a04ce26c80db80f204c205bc96312f2006406d89750c160d3c80080b711ad036e06d896311ae01d446b801901120f544b8813902562ce2061c345018504c600e8b9881db03b447e412d848e04b2091c2050bcd046600a82ae81a30afc0684115917e2aa41a28a8881ff001c09a40f3882e33fa036c48d1545016e07f8fd8803707bc0f48c4c802b00542b789430036016c12d81151845016e2f18015089e17641ee83df0efe0d6c1f0401b86a600642b789430bc6006c02d813f0512059a02dc56f023a308a00dc56f1286178c79c801b075a0e3200dc2b50bc60afc73a856f12863ce402d82890ade161c3658277003605fc2f0801500b2176414282bd003a097c566831880b703cc02d4015857a178415f8e750262048c2f185d90ade071c15a8c230e62006c00a8115050a0a242048119026601b456680f306d2108450b41318ade0ad413b800d0879048e15f8123056e0302091c56f057e2362087c44503c1042e6d38d0704f2321201bc037060233e201bc03b006e31da04ec09d0c55042614280b481e709740848c2e81d7069c05a40e5830611ea070c3ad062d035624a8f0481a70f5455540cf864e39bc11640bf857602fa05bc075036a1bfc38086450a3205440cf806280b7136c02d8970816707240fc40a3864a189a042c3fb0ea2188a034c3a10109018e0da8f7680ab0c0c075403991ea264c01c8079140900e600e801916a6015426c80590a5e264c3ec803911ea048c2e182bf0262178c060895117360934591812509fe2ce438f83b31cd21abc5ca80f303c5015600e8993003200e41ca8b53144208e413f857f1672288c0888193184500e6257803900aa018c754899300320a1400e88f5047201cc070889280c700e44c981d10976006402c8893003a23d40398b5303ee19e4324814f00320a141d34055851612bc00c855108620a1405a8ea900b2030422882bf00aa3d3412280628073080401c84d900b211440868f4c807308041458acd06de0c9416b4027857e00643a28331004e0cc415f874514720ad42e180190826308c2b4828708c611740e6836f141237840228d7f04d6320c6f183d11b65009e15380d5016900961bb84bf069a0faa00fc351068622f200cc0e5004e043c069801900da08ec2d086cc8033006400e8027021e3a7c069806901ca06ac0038a1f12460af442980b70166007c56b8977080200942d38b4115910066085806909820af400c401f83ba08ac7da4019803a009c0878e9f1d5a034c08580e5035608d40038293003e1364047806501460f4c14581dd07c605742c6888b202e06b402a855104763fec1c8832f06e202dc067803902d21c4c0b886a720960062087c069021603941c082b102ea0624462823110c6182415e810f0afe16bc0d088c3057606920d0c60902aa169429b8c8083130394085838104c2248c03981b511f2039449180690b86180c2bf89311586068415d818912ed06862e18923057609020baca7d04c222aa087c8c904c22b5a085c8e500d203944e98609000e264c08582bd057602b449e8663035e05d2085c0071326009c158801d021621fc06982bd10a63ab419f8216821701a44e8800713260ac44d980e513a6182465386ff0dfa1cdc386810b057e275c05685af0b4a14d42e6410b93a203944e98ca70dfa3abc37f864511ca06dc49e866302ae30ec09b40e58216001c4c982bb127a01a407289d1057a316c4eb410d80b22672085c02701ca149c02c82dd020e3ca46c08f0501120312072c06f004d01a603489d502160f2456c80071442009c463826115aa01bc15882bb15a2220453f89790572) (ReplayFast.packedGroup 6 0x6408b853f067e0d4428f88630622240a043c04d124623942618027124e23d427c80851236181400c8583010e1c9408b853f067e0d4428f88631ef2240a043c027124e0134491870d02b216bc1598904810b013449189190032249413183d51239009e47282bd11ea072415f80b7003a013401382b5009a248c49284c111ea00643298d0510c60a3c1f78acc809b013415f80b700b2218c15e88f5014e030400c8beb03922392026c04d124e0164492857f00bf006404480671739013602f8921009a163202fc9270032017c15d82b311ea241404383f9080e119448d81650dca021447281c91a120efc1598905057623d402c818f08a23b3c020888b1e56050478c88e508ce240c0f081f4810f16bc02c886303723adc042c57f1249017e02c88630372249c05b8fdf04461bec37e869d1d5e017c47a82b1120a0bf414c827d1e11017e11186fd1d5e181c02c88630032029c0bd819b00be242a026c90b11ca2494262805900ce01bc481886307aa247409a891880930bbc25c40038006126c0ec8e5f06a601242a5805900320d5c39d80ea8093126c22a81d9000200345a38049104a063c05b80190662022c6ed404986ca000e00c800b0936000c1734007800e2572023c01912ad00fe00c803f008e00241dc804307aa0e0c1828a1b01ad010e00c810700aa002a016c5270a4a1264400401f8696007c55883451189009601088928047287c02c88928043008c1e48049008600b415d82bd00b202dc1988019004a04940108c82804701240268043005a0aec15e8023152615fc30280b701ea0f540d78125208a2a2a011c023151d01360248043005a0aec01182bd00b20f240438285009a023c0d78125138e27d41af813f13de18240948084810f00b415e8a95008600b415e8023057601240268125003a0f2404389ef15de130c03c86091f520642043c043005a0af415d8049009a049402c802513be27d41af813f14d202161ea89ea809b252c012896c8093010c1e480591522006419880db13a5010e02c8923121600b415e82bb11ca009602c84d9003a130c51b828500ca006405b82a714360ef407a4023805a0af401180430092055c0128441003a0e4a012c17300b2052c05280251fbe05b2012c17302961104012888102d900960b98441048206cc0124049857a0ac4024890718b62422024c2b103660af402c87f3150a2a0c012c0190049010e01682bb016d008e01682bd00b2010c02482bb11aa25b44b5857f06da04cc01140498172258a021c02d057a010c1588a7718b629d2021c02d057a00740ab81b3088201641c980a5121604940bb8eaf0dfa2a5416889610ca100b60168059003a0f2402181850032341451b828507ee09ec2c88a37050a006476882a68087264c016c02d00860264054804d042201246c98bd50b4101260168211008602a402680a1003a040c149805909b2001c15182b5035a0a2c04780870215010e00e802d000e084481588251d3e0fbc0518049053a0ad40c08ccd011e008444580b4805b00b402c84d9066209aa016c01d0422016428a85dd0bc21174132828f000e00b474f80e70042280420480b4805b178415f80070422084c51c8c230169005600c800b8016005467f820d18fa0e4405d809a801700547688dd10016011c6d6839f0ce2372a00ac01518fa00b40218047001702bc005404380160ebc089801d1b5a28ac67f82d31da20b6c1c3813b01de0844042402d803a005463e8e5b00160ebc1d98dd1005a27a409c82bf080900b60c9838a802b02540908015003a2e4c6e68db9062a0b4c67f800b041a0eb44de4015824200546d1827919fd0056005811d01c2049a005c01d001600b46e883bf07760e4402182d30029010e005802d1ba20efc04a8c7c805b002c67f802d077a173a016ccff008615ec005820d003a2e4c67f802d0af6025c6e682d30c7e03bc10883390c460fec14e809d0141025e00e8b9319fe36b42bd839101de044419c81630512306408280971b9e0bec05e4097899a0fb2021c6670d5e002c1c8801d172633fc016848f00860b8c6d640438af6002c1de820c8017025c67f820d003a2e4c67f802d012e37440058dcd05a6010c13d863f1b460844088838702760212021c00b1b9a025c6e88dc9003a2e4c33386af1ce20b3c6d6400b812e03bc6e48097050a374472d8dad0732002c0218152801700740628e5b1b5a33fc17b8211010a002c0a940bd844a0bda04bc0bd1b923b4463e8397012d02f600e80bd018a035416940bd817a3b4463e40bd8242005405dc49d19fe09e47b38da2802b36b467f8c7d04f2368c2b780151d9e222c17b82110c46184c1e2409b9d9a31ba04bcecd1b95025604a8cff04f204646d1409582363742049c44d079205ba046c2730169022e19884d917c1019e2b582fb02922392022cec90a3900f628e84d6801b006424b82eb1cbe003426b84a909560d4c1bf80b48063043c0474001803a022c01e80451cd6000419f8f910062019c049808f038608bc20f845f15d20232049c08b000201640b04067867e00c402283bd0176107c089867101250006738808b007a011421e80010032042405a8067038e0a1c0b4825b024d024e1f8809b07e500f6022843d011639ac0008093007a39c473380f708c602541e980e2812b015c07d409389d2022c02c8361008a))) (q (q (ReplayFast.packedGroup 6 0x8a005cb53007a005c1d4800a804733e4164857b16a6005c66b80031a0e121c27081bf189e34042ae80230cb6129c7768cfa804733e45a9802b0d5e1c4a00dc2850979003e01080091d9a003a00bc01b03c60e941ca40119d820cdc63b400f803a04240264009801201bc00880210002007402c8003057a005c0118731050a0f0c047800e8047074c04689d2802f000c000849f0042007402d802f1e32154c00b833f00620664007809507860b54083805101fa00a2004c06f00220084000801d00b2016c00182bd00463d3426c800907861cc481386bf07ba113c19f805300250026004800e8047043426c4009849a078c0248069089e246c19f84d90012008a037c2b100b1008601088f680bb008402e400980420022036c02103f9019e01082a8803f008400f406380420c8200bc0170869017e01085ec80b7008446d405980420302023c02110fd004601080c1056200848308413008223dc000801d11b6000c008802f1e32154c607833f021e051c014c01300f61b4413c80288023008439c8010802f008400b403980420d92002c2bd0072000c00280411e32011c2a98acd056a0df201cc003000a01041108059002e022436382bf0aa61494291829f0272234c59c40058006001460785e707fe00ba002c2bd0072000c0028e9680730ad415e8047000600342aa8385007101361ca825104fe006a018c003181e00c2023c05901a100a604b8de91bce0c545cf40238032004c01480470196018c31a86890c721914061806f0a5e037c0a780b702560aec159800b07aa295c53d895d0045011e010806f114a231c43f80c7098a23041ea800b0d3e1604026402980262acc01088bd003206d403780290c72018c0648a528053191433a8f490d3e04dc069897d13b20aec26280b31449004e0108019002601bc02388af1376243401481b500e603c431c86451e921a7c54c83d5152d011e00980210032021403388ad036a1d3c31c86451e921a7c0c5401380260aec00a8021001a011a009ca8f002625ac0108871037200640eb805f11a9004e013805b1526004c0d9801900be01cc15e824e80bf42ac380851900d9004e010801280b70084001805b00be21f443088b921561bfc37e86450d363abc09b815f039204940ca81cb05060024459857b06e5017e02d80a700be009c00c807313aa42ac30587010a3203740cf90d102f1017e053801901da2754041891480b70064010889111e62844363860b00b5011e0018a70808b000c806404381ca286a01fc0030aa5008e5028a150046030c50c403d876240b2017c0030ab100a606480cb148d004e15e815e801f04e40094003810e0084007850d00060ca42a5816b0052143401e802e805300a4021800f057601bc010803f08e6162429d80d8807b02241e94029801e1434001854b02d60ca415d8021011204e400982cb076d004e396812d0051000e007804305621434001844f03b6004a007c043003205f4007844f08b6080a007c00f02fa008400b854b011e1a64040802f815a017a007c04302fa00640378bb7051a1394017854b052e19cc00780d6805f010c0378bb702fa113c22d80988027124c01e84d7008a0d9c83b838e80230084017400f803a286a005c00f0032004c00589cb157a2a2402c88bf00ee1314098800505760042009c00f00b20452008c11f016d003e013801d00322e0c4e58021117e01cc26c8b9880130d1c004807900ee2192004c88300ea239a001c0030ab2142c0088e5f0012003a008c01121aa155a008c08f0ab2007428585070a1a0e6c02c80170aae0aec0a3819706b632943f78965050e09d4325801308e620041768011008e02ac340827f0711000e7948002808f14344e389d51d960aec2bf90d11e2e00a2001c09b0ab2000c02389b881371564285839b011e2edc08780091cbe026602380d6812f025c1868ba2812f0c3c18d8dec810701cc0c3812501d1015602a801480db3eb47ec40419e7a0824020404f851202d2017c36b1c9a0052006c00507920d92002c00506660b0a002c019001a0074002802f012e2e32017c01d0a5e153c00c8005009e00bc02c806d012e2e72036c019010601b4355871d07ce1b1c5cd408380321b1c5cb404f803219c401dc09704a100166668099013602c401d80590a9e00640028ccd0132026c16c829d01060d24338804e81072b9c05a4005999a003404c809b0162006401d82d9053a14a400e800d0132026c66680b100760b6414e8ce70032153c297802f000a279c04182a109be140c1ba4005803a00640178ccd0132026c0588005007708fc134402f805e00ec5a940058a9e003409e82df0d4e39841fc801d0132026c11a81930032333416c8ce7054a147409184291ab636fc1ca8004813700642a7854d00b22b341248ff3021102662a78059003a026403384388133153c02c8ccd003a1c6c03380fe812f0164363409588f2086200dc01b1d65021e198801d09b2021c045c02100cd021e00c8b98809b39dc2d24027804e249c0268923010e23d427c851500323f044724087810e0aec05b80851242009c0808926810f232c042c90b0042021c042891b009a248c01389270c0a0aec05b82b119960a044824087804e249c042891b010e02dc20688f5009a248c27c808b0e4a1c342c1814c8117013449188e50986009c49384f90c0a) (ReplayFast.packedGroup 4 0x67446f4005800a006402080b500ae0b02011c0050006000411982290581008600c832b065a14ec00281671116013a00dc503000600045664017819a005c5fd82f10ba20f5a00bc52117b21a3411e4011a01e0092007c003181d002e00c829a801300cc000c0190016021c017833f0026002c04380010012000c00e80430a4a154a005c009031a002c227805480170aec00640098032002c02c800f002200840008009002e007402d800300ba08542a986b4802f0844766895b00e100460008009003a005c008809313d1004600580590422003c001804105c2008401b81cf0cce1abc00e801b004600441f240238422000c02082e1006e073c33386af041e0cda00bc00b00b208440078021006e016c00b401b80062ce4642824b18ed005e001804105c2073c33386af002e31dc813839d00c1005e001804105c2073c33386af04fe37946db9027073a1c4a007c00b001200740108c4f001e010473580170212335a00bccf916a6012c00b83ff01e5005e0208d090056090c3588629219e01fa007c01d0042313c004800116a633e400783a5002d003e67c8d050e461a9c7308ecd1a1209f467b82850c3e335a005c009001e002c00bcecd1a11002e010800f189e002c00d808e8017003c2bd801d0042313c02f8ce90012016c00d800b1cd6)) (q (ReplayFast.packedGroup 3 0x1e4ea8047005e0cfc47e86fb0e0202443448519134e002c4e4800700c60acc4d94011805e0cfc0094005857602dc01380190422001400080030a5e022c0088b9b17222c8c5c6872b09be00d4067830b043e0d1406580de80230064001808b173600145c8800116460aec05b80270a5e2d4c2e8812503ce01f473482388013004450240058a06006c00080030a5e08cc0028eb5057e002401f802f0122146c0168801067e023c04f8067131a1e9c3d1899511be27544d181ad058a01ac43d40098006140c00082330011001601080030a060004119801b004600b4400809f0a760094002808e804b254400c800100da) (ReplayFast.packedGroup 2 0x2000c00a4001800200e2001c01f00030074003800506a6000473880190075000600180010015001e0038005001a005400080030012002e04580fe800f0014003808f0032019450d8010800f00bc19f800f008a000c00c80010a5e264c00389d1007e0cf44dc81ff1392269c2c7821d002d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25145 : (runProg 6 (evenMask 217) (s25145,get4 s25145 0) p25145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h82 h88 h90 h91 h92 h94 h96 h100 h102 h103 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s25145 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4352,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1046,(R Z5353 u100 100),Z1046,Z1046⟩,⟨Z2354,Z6930,Z2354,Z2354⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7737,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4776 u84 84) u103 103),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z5682 u103 103),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u49 Z2543 49),(R Z7091 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3524⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4956 u76 76) u100 100),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1789,(R Z6231 u82 82),Z1789,Z1789⟩,⟨(R Z2778 u38 38),(R (R Z7209 u82 82) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3761⟩,⟨⟨(R u94 Z703 94),(R Z5168 u103 103),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2110,Z6784,Z2110,Z2110⟩,⟨(R u26 Z2981 26),(R Z7409 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4590 u38 38) u102 102) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1089,(R (R (R Z5388 u38 38) u102 102) u124 124),Z1089,Z1089⟩,⟨Z2386,(R Z6958 u88 88),Z2386,Z2386⟩,⟨Z3351,Z7779,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z237 65),Z4798,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1480 94),(R (R Z5784 u100 100) u124 124),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2594,Z7135,Z2594,Z2594⟩,Z3595⟩,⟨⟨Z459,(R (R (R Z5025 u38 38) u76 76) u102 102),Z459,Z459⟩,⟨(R Z1844 u44 44),Z6716,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u63 Z2826 63),(R Z7257 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3817⟩,⟨⟨(R u15 Z741 15),(R (R Z5206 u84 84) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2154,Z6809,Z2154,Z2154⟩,⟨(R Z3092 u44 44),(R Z7493 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4656,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1168,(R Z5417 u124 124),Z1168,Z1168⟩,⟨Z2454,Z7024,Z2454,Z2454⟩,⟨Z3432,Z7831,Z3432,Z3432⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4870 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R (R Z5802 u38 38) u102 102),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2665,Z7155,Z2665,Z2665⟩,Z3665⟩,⟨⟨Z512,(R Z5066 u84 84),Z512,Z512⟩,⟨Z2035,Z6740,Z2035,Z2035⟩,⟨Z2882,(R Z7290 u82 82),Z2882,Z2882⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5273 u84 84) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2182,Z6865,Z2182,Z2182⟩,⟨Z3175,(R Z7539 u88 88),Z3175,Z3175⟩,(R Z4240 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4741 u76 76) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1201,(R (R Z5480 u38 38) u102 102),Z1201,Z1201⟩,⟨(R u113 Z2526 113),(R Z7054 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3488⟩,⟨⟨Z365,(R (R Z4922 u76 76) u84 84),Z365,Z365⟩,⟨Z1736,(R Z5831 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2707 49),(R Z7184 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3704⟩,⟨⟨(R u79 Z646 79),Z5095,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z6760 u82 82),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u49 Z2926 49),Z7360,(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R Z966 u84 84),(R Z5294 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2295,Z6898,Z2295,Z2295⟩,⟨(R u94 Z3221 94),(R Z7564 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4368,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1071,(R Z5375 u100 100),Z1071,Z1071⟩,⟨Z2361,Z6937,Z2361,Z2361⟩,⟨(R u63 Z3269 63),Z7744,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4781 u84 84),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u92 (R u91 Z1371 91) 92),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u92 (R u91 Z1371 91) 92),(R u92 (R u91 Z1371 91) 92)⟩,⟨(R u49 Z2547 49),Z7097,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3536⟩,⟨⟨(R u1 Z415 1),(R Z5001 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1817 u103 103),(R Z6399 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2790,(R (R Z7214 u82 82) u88 88),Z2790,Z2790⟩,Z3765⟩,⟨⟨(R u94 Z714 94),Z5187,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2116,Z6792,Z2116,Z2116⟩,⟨(R Z3012 u124 124),Z7444,(R Z3012 u124 124),(R Z3012 u124 124)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4600 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1101 u30 30),(R (R Z5395 u103 103) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2396 u102 102),Z6992,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3359,Z7786,Z3359,Z3359⟩⟩,⟨⟨(R Z269 u38 38),Z4812,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1490,(R (R (R Z5789 u38 38) u102 102) u103 103),Z1490,Z1490⟩,⟨(R u113 Z2621 113),Z7139,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3633⟩,⟨⟨(R u26 Z473 26),(R (R Z5031 u76 76) u103 103),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R Z1896 u38 38),Z6724,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2847 127),(R Z7264 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3829⟩,⟨⟨(R u79 Z751 79),(R (R Z5214 u84 84) u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 Z2163 108),Z6839,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7500 u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R Z4192 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4688 u124 124),Z88,Z88⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5466 u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2478,Z7035,Z2478,Z2478⟩,Z3437⟩,⟨⟨(R u15 Z308 15),(R (R Z4875 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5808 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2670,Z7167,Z2670,Z2670⟩,Z3684⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R (R Z5071 u84 84) u124 124),(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,⟨Z2039,Z6745,Z2039,Z2039⟩,⟨Z2886,Z7304,Z2886,Z2886⟩,Z3876⟩,⟨⟨(R u26 Z875 26),(R (R (R (R Z5277 u38 38) u84 84) u102 102) u103 103),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z2214 u44 44),Z6873,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3194,(R Z7546 u88 88),Z3194,Z3194⟩,(R (R Z4248 u84 84) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z4749 u76 76) u124 124),Z141,Z141⟩,⟨(R Z1207 u32 32),Z5503,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u113 Z2530 113),Z7072,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3496⟩,⟨⟨Z374,(R (R Z4933 u76 76) u84 84),Z374,Z374⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5852 u124 124),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2732 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3719⟩,⟨⟨(R u79 Z657 79),(R Z5154 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6764,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u113 Z2940 113),Z7374,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4028⟩,⟨⟨Z976,(R Z5300 u84 84),Z976,Z976⟩,⟨Z2327,(R Z6902 u82 82),Z2327,Z2327⟩,⟨(R u63 Z3232 63),Z7594,(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5380 u100 100) u124 124),Z1076,Z1076⟩,⟨(R Z2370 u38 38),Z6945,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3318,Z7753,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z212 1),(R Z4789 u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u91 Z1387 91),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u49 Z2551 49),Z7104,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3545⟩,⟨⟨(R u65 Z440 65),(R (R Z5017 u76 76) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1824,Z6649,Z1824,Z1824⟩,⟨Z2801,(R Z7224 u82 82),Z2801,Z2801⟩,Z3793⟩,⟨⟨(R u15 Z727 15),(R (R Z5198 u84 84) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2136,(R Z6798 u88 88),Z2136,Z2136⟩,⟨(R (R Z3017 u90 90) u124 124),Z7459,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4612 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1122 94),Z5402,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2401,Z7000,Z2401,Z2401⟩,⟨Z3378,Z7795,Z3378,Z3378⟩⟩,⟨⟨Z275,(R Z4861 u100 100),Z275,Z275⟩,⟨(R u96 (R u94 Z1528 94) 96),(R (R (R Z5793 u38 38) u102 102) u103 103),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u113 Z2632 113),Z7145,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3641⟩,⟨⟨Z492,(R Z5041 u76 76),Z492,Z492⟩,⟨(R Z1922 u102 102),Z6730,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R Z7275 u82 82),Z2860,Z2860⟩,Z3854⟩,⟨⟨(R u15 Z760 15),(R (R Z5248 u84 84) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2167,Z6846,Z2167,Z2167⟩,⟨(R u63 Z3140 63),(R Z7527 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R (R Z4218 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4708,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1185,(R Z5472 u100 100),Z1185,Z1185⟩,⟨(R u49 Z2509 49),(R Z7043 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3452⟩,⟨⟨(R u79 Z331 79),(R (R Z4904 u76 76) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5812 u38 38) u102 102) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2694 u100 100) u124 124),Z7171,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3691⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5079 u38 38) u102 102),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z2049,(R Z6749 u82 82),Z2049,Z2049⟩,⟨(R Z2906 u128 128),(R Z7312 u88 88),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3885⟩,⟨⟨Z917,(R (R (R Z5281 u38 38) u84 84) u102 102),Z917,Z917⟩,⟨(R u108 Z2224 108),Z6883,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3201 u30 30),(R Z7551 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4256⟩⟩,⟨⟨⟨Z156,(R Z4758 u100 100),Z156,Z156⟩,⟨(R u91 Z1273 91),(R Z5508 u124 124),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨(R u113 Z2534 113),Z7080,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3505⟩,⟨⟨Z378,(R Z4937 u76 76),Z378,Z378⟩,⟨Z1765,(R Z5872 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R Z7199 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3737⟩,⟨⟨Z669,(R (R Z5158 u38 38) u102 102),Z669,Z669⟩,⟨Z2090,Z6770,Z2090,Z2090⟩,⟨(R u113 Z2953 113),Z7395,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4060 u76 76)⟩,⟨⟨Z983,(R (R Z5310 u84 84) u124 124),Z983,Z983⟩,⟨Z2343,(R Z6908 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3237 63),Z7609,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4554 u38 38) u100 100) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z5384 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2378,(R Z6952 u88 88),Z2378,Z2378⟩,⟨Z3324,Z7767,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z226 65),Z4793,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1470 u30 30),(R (R Z5762 u100 100) u103 103),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2572 113),Z7129,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3564⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5021 u38 38) u76 76) u102 102) u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1831,Z6707,Z1831,Z1831⟩,⟨(R Z2805 u102 102),(R Z7253 u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3800⟩,⟨⟨(R u15 Z731 15),(R Z5202 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2144,(R Z6803 u88 88),Z2144,Z2144⟩,⟨(R u127 (R u91 Z3057 91) 127),Z7486,(R u127 (R u91 Z3057 91) 127),(R u127 (R u91 Z3057 91) 127)⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4640 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,Z5411,Z1133,Z1133⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7015,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3394,Z7816,Z3394,Z3394⟩⟩,⟨⟨Z287,(R (R Z4866 u100 100) u124 124),Z287,Z287⟩,⟨(R u94 Z1536 94),(R (R Z5797 u38 38) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2636 113),Z7150,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3654⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5058 u84 84),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1990,(R Z6734 u88 88),Z1990,Z1990⟩,⟨Z2877,(R Z7282 u82 82),Z2877,Z2877⟩,Z3861⟩,⟨⟨(R u15 Z767 15),(R (R (R (R Z5268 u38 38) u84 84) u100 100) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2175 108),Z6854,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3154 127),(R Z7532 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4228 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4732 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,(R (R Z5476 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u49 Z2515 49),(R Z7049 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3458⟩,⟨⟨(R Z349 u103 103),(R Z4917 u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1712,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1712,Z1712⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),(R Z7178 u82 82),(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,Z3697⟩,⟨⟨(R u15 Z622 15),Z5084,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2053 u38 38),(R Z6755 u82 82),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z7318 u88 88),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩,(R Z3984 u84 84)⟩,⟨⟨Z940,(R (R Z5285 u84 84) u103 103),Z940,Z940⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6888,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R u94 Z3210 94),(R Z7556 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩,(R (R Z4278 u38 38) u102 102)⟩⟩,⟨⟨⟨Z161,(R Z4769 u84 84),Z161,Z161⟩,⟨(R u26 Z1296 26),(R (R (R Z5672 u38 38) u102 102) u103 103),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2538 113),(R Z7086 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3514⟩,⟨⟨Z386,(R Z4945 u76 76),Z386,Z386⟩,⟨Z1785,Z6027,Z1785,Z1785⟩,⟨Z2768,(R (R Z7205 u82 82) u88 88),Z2768,Z2768⟩,Z3756⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5163 u38 38) u102 102) u124 124),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2105,Z6777,Z2105,Z2105⟩,⟨Z2961,(R Z7402 u88 88),Z2961,Z2961⟩,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨(R Z996 u28 28),Z5320,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2348,(R Z6914 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z7630,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4334 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4356,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1048,(R (R Z5354 u38 38) u102 102),Z1048,Z1048⟩,⟨Z2355,Z6931,Z2355,Z2355⟩,⟨(R u63 Z3265 63),Z7738,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4777 u84 84),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),Z5706,(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u49 Z2544 49),(R Z7092 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3525⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z4957 u38 38) u76 76) u102 102),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6291,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2779 u38 38),(R (R Z7211 u82 82) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3762⟩,⟨⟨(R u94 Z705 94),(R Z5169 u103 103),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2112,Z6786,Z2112,Z2112⟩,⟨(R u26 Z2984 26),(R Z7410 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4592 u38 38) u102 102) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1092,(R (R Z5389 u38 38) u102 102),Z1092,Z1092⟩,⟨Z2387,Z6968,Z2387,Z2387⟩,⟨Z3352,Z7781,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z239 65),(R Z4803 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1481 94),(R (R Z5786 u100 100) u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2597 49),Z7136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3613⟩,⟨⟨(R u26 Z462 26),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1871,(R Z6717 u88 88),Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R Z7258 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3823⟩,⟨⟨(R u79 Z747 79),(R Z5207 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2155,Z6815,Z2155,Z2155⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7494 u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4189 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4668 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1171,(R (R Z5445 u38 38) u102 102),Z1171,Z1171⟩,⟨(R Z2475 u44 44),Z7026,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3433,Z7832,Z3433,Z3433⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4872 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5804 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2666,Z7156,Z2666,Z2666⟩,Z3670⟩,⟨⟨(R u15 Z519 15),(R Z5067 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2036,Z6741,Z2036,Z2036⟩,⟨Z2883,(R Z7291 u82 82),Z2883,Z2883⟩,Z3873⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5274 u84 84) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2187,Z6866,Z2187,Z2187⟩,⟨Z3177,(R Z7543 u88 88),Z3177,Z3177⟩,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1203 u32 32),(R Z5487 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u113 Z2527 113),Z7065,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3489⟩,⟨⟨Z366,(R (R (R Z4927 u76 76) u84 84) u100 100),Z366,Z366⟩,⟨(R Z1737 u38 38),(R Z5832 u103 103),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2719 49),(R Z7185 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3706⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z6761 u82 82),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u49 Z2927 49),Z7367,(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨Z971,(R (R Z5296 u84 84) u124 124),Z971,Z971⟩,⟨Z2300,Z6899,Z2300,Z2300⟩,⟨(R u94 Z3222 94),(R Z7565 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4480 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1072,(R Z5376 u100 100),Z1072,Z1072⟩,⟨Z2364,Z6939,Z2364,Z2364⟩,⟨(R u63 Z3270 63),Z7745,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4782 u84 84) u124 124),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u92 (R u91 Z1375 91) 92),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,⟨(R u49 Z2548 49),Z7098,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3540⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1819,Z6447,Z1819,Z1819⟩,⟨Z2792,(R Z7217 u82 82),Z2792,Z2792⟩,Z3769⟩,⟨⟨(R u94 Z716 94),(R Z5190 u124 124),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2133,(R Z6793 u88 88),Z2133,Z2133⟩,⟨(R (R Z3013 u90 90) u124 124),Z7446,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4604 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1110 94),(R Z5396 u103 103),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2398 u102 102),Z6994,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3372,Z7791,Z3372,Z3372⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4840 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1492,(R (R (R Z5790 u38 38) u102 102) u103 103),Z1492,Z1492⟩,⟨(R u113 Z2622 113),Z7142,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3635⟩,⟨⟨(R u26 Z475 26),(R (R Z5032 u76 76) u103 103),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1918 u102 102) u103 103),Z6725,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u127 Z2850 127),(R Z7269 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3830⟩,⟨⟨(R u79 Z755 79),(R Z5219 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 Z2164 108),Z6841,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3124,(R Z7522 u88 88),Z3124,Z3124⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4692,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5467 u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2479 u44 44),Z7036,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3439⟩,⟨⟨(R u15 Z309 15),(R Z4880 u103 103),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2671,Z7168,Z2671,Z2671⟩,Z3686⟩,⟨⟨(R Z586 u28 28),(R Z5072 u84 84),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z2040,Z6746,Z2040,Z2040⟩,⟨Z2888,Z7305,Z2888,Z2888⟩,Z3879⟩,⟨⟨(R u26 Z881 26),(R (R (R Z5278 u38 38) u84 84) u102 102),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u108 Z2217 108),Z6880,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3198,(R Z7548 u88 88),Z3198,Z3198⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨Z146,(R Z4750 u76 76),Z146,Z146⟩,⟨(R Z1208 u32 32),Z5505,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u113 Z2531 113),Z7074,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3498⟩,⟨⟨Z375,(R (R Z4934 u76 76) u84 84),Z375,Z375⟩,⟨(R (R Z1761 u100 100) u102 102),Z5857,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2733 113),(R Z7192 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3721⟩,⟨⟨(R u79 Z658 79),(R (R Z5155 u100 100) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6765 u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2943 113),Z7376,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4040⟩,⟨⟨Z977,(R Z5302 u84 84),Z977,Z977⟩,⟨Z2328,(R (R Z6903 u82 82) u88 88),Z2328,Z2328⟩,⟨(R u63 Z3233 63),Z7596,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,(R Z5381 u100 100),Z1077,Z1077⟩,⟨(R Z2373 u38 38),(R Z6946 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3319,Z7763,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4790 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u113 Z2568 113),Z7105,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3546⟩,⟨⟨(R u65 Z441 65),(R (R Z5018 u76 76) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1825,Z6671,Z1825,Z1825⟩,⟨(R Z2802 u102 102),(R Z7225 u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3794⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5199 u38 38) u84 84) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2141,(R Z6799 u88 88),Z2141,Z2141⟩,⟨Z3018,Z7460,Z3018,Z3018⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5405,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7006,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3380,Z7796,Z3380,Z3380⟩⟩,⟨⟨Z276,(R Z4863 u100 100),Z276,Z276⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R (R (R Z5794 u38 38) u102 102) u103 103) u124 124),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2633 113),Z7146,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3642⟩,⟨⟨Z503,(R (R Z5052 u76 76) u124 124),Z503,Z503⟩,⟨Z1978,(R Z6731 u82 82),Z1978,Z1978⟩,⟨Z2871,(R Z7276 u82 82),Z2871,Z2871⟩,Z3858⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5249 u38 38) u84 84) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2172,Z6847,Z2172,Z2172⟩,⟨(R u127 Z3151 127),(R Z7528 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R (R Z4220 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4710,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R (R (R Z5473 u38 38) u102 102) u103 103),Z1186,Z1186⟩,⟨(R u49 Z2510 49),(R Z7044 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3454⟩,⟨⟨(R u79 Z334 79),(R Z4905 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5813 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2695 u84 84) u124 124),Z7172,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3692⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5080 u103 103),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z2050,(R (R Z6750 u82 82) u88 88),Z2050,Z2050⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z7313 u88 88),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z3886⟩,⟨⟨Z923,(R (R (R Z5282 u38 38) u84 84) u102 102),Z923,Z923⟩,⟨Z2241,(R Z6884 u82 82),Z2241,Z2241⟩,⟨(R Z3202 u30 30),(R Z7553 u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩,Z4268⟩⟩,⟨⟨⟨Z158,(R (R Z4759 u38 38) u102 102),Z158,Z158⟩,⟨(R u91 Z1274 91),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨(R u113 Z2535 113),Z7081,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3506⟩,⟨⟨Z379,(R (R Z4942 u76 76) u100 100),Z379,Z379⟩,⟨Z1770,Z5960,Z1770,Z1770⟩,⟨(R u113 Z2744 113),(R Z7200 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3739⟩,⟨⟨Z671,(R (R Z5159 u38 38) u102 102),Z671,Z671⟩,⟨Z2095,Z6772,Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z7396,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4064 u76 76)⟩,⟨⟨Z986,(R Z5311 u84 84),Z986,Z986⟩,⟨Z2344,(R Z6910 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3239 63),Z7611,(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1083,(R (R Z5385 u38 38) u102 102),Z1083,Z1083⟩,⟨Z2380,(R Z6955 u88 88),Z2380,Z2380⟩,⟨Z3325,Z7768,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z227 65),Z4795,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1471 u30 30),(R (R Z5772 u100 100) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2573 113),Z7130,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3566⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1834,Z6711,Z1834,Z1834⟩,⟨Z2806,(R Z7254 u82 82),Z2806,Z2806⟩,Z3810⟩,⟨⟨(R u15 Z732 15),(R Z5203 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2145,(R Z6804 u88 88),Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z7487,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4644 u103 103) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1142,Z5412,Z1142,Z1142⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7019,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3395,Z7817,Z3395,Z3395⟩⟩,⟨⟨Z294,(R Z4867 u100 100),Z294,Z294⟩,⟨(R u96 (R u94 Z1540 94) 96),(R (R Z5798 u38 38) u102 102),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨Z2647,Z7151,Z2647,Z2647⟩,Z3658⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5063 u84 84) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z2001,Z6735,Z2001,Z2001⟩,⟨Z2878,(R Z7287 u82 82),Z2878,Z2878⟩,Z3862⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5269 u84 84) u100 100) u103 103),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2176 108),Z6855,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3162 127),(R Z7536 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4733 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1194,(R (R Z5477 u38 38) u102 102),Z1194,Z1194⟩,⟨(R u49 Z2518 49),(R Z7050 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3460⟩,⟨⟨Z353,(R (R Z4919 u76 76) u124 124),Z353,Z353⟩,⟨(R Z1733 u38 38),(R Z5818 u103 103),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),(R Z7179 u82 82),(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,Z3699⟩,⟨⟨(R u15 Z634 15),Z5085,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2054 u38 38),(R Z6756 u82 82),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2912,(R Z7319 u88 88),Z2912,Z2912⟩,Z3986⟩,⟨⟨(R Z941 u27 27),(R (R Z5288 u84 84) u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6892,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3211,(R Z7561 u88 88),Z3211,Z3211⟩,(R (R Z4280 u38 38) u102 102)⟩⟩,⟨⟨⟨Z162,(R Z4772 u84 84),Z162,Z162⟩,⟨(R u26 Z1297 26),(R (R Z5674 u38 38) u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2540 113),(R Z7087 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3517⟩,⟨⟨Z392,(R Z4946 u76 76),Z392,Z392⟩,⟨Z1786,Z6028,Z1786,Z1786⟩,⟨(R Z2774 u38 38),(R (R Z7206 u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3758⟩,⟨⟨(R Z695 u30 30),(R (R Z5164 u38 38) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2107,Z6778,Z2107,Z2107⟩,⟨Z2965,(R Z7403 u88 88),Z2965,Z2965⟩,(R (R Z4092 u76 76) u103 103)⟩,⟨⟨Z1023,Z5321,Z1023,Z1023⟩,⟨Z2349,(R Z6915 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3254 127),Z7631,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4336 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4364 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1051,(R (R (R Z5373 u38 38) u100 100) u102 102),Z1051,Z1051⟩,⟨Z2358,(R Z6932 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3266 63),Z7739,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4778 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u92 (R u91 Z1369 91) 92),(R Z5707 u124 124),(R u92 (R u91 Z1369 91) 92),(R u92 (R u91 Z1369 91) 92)⟩,⟨(R u49 Z2545 49),(R Z7093 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3527⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z4993 u38 38) u76 76) u102 102),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6347,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2781,(R (R Z7212 u82 82) u88 88),Z2781,Z2781⟩,Z3763⟩,⟨⟨Z706,Z5175,Z706,Z706⟩,⟨Z2113,Z6790,Z2113,Z2113⟩,⟨Z2997,Z7421,Z2997,Z2997⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4593 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R Z5390 u103 103),Z1095,Z1095⟩,⟨Z2390,Z6969,Z2390,Z2390⟩,⟨Z3353,Z7783,Z3353,Z3353⟩⟩,⟨⟨Z247,(R (R Z4804 u38 38) u102 102),Z247,Z247⟩,⟨(R u94 Z1482 94),(R Z5787 u100 100),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2598 49),Z7137,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3620⟩,⟨⟨(R u26 Z471 26),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1893 u38 38),Z6721,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2837 127),(R Z7262 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3827⟩,⟨⟨(R u79 Z748 79),(R (R Z5212 u84 84) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2156,Z6816,Z2156,Z2156⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7498 u88 88),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1174,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1174,Z1174⟩,⟨(R Z2476 u44 44),Z7033,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3434,Z7839,Z3434,Z3434⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4873 u38 38) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5805 u38 38) u102 102) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2667,Z7157,Z2667,Z2667⟩,Z3680⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z5069 u84 84),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨Z2037,Z6742,Z2037,Z2037⟩,⟨Z2884,(R Z7292 u82 82),Z2884,Z2884⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5275 u84 84) u100 100) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2189,Z6868,Z2189,Z2189⟩,⟨Z3189,(R Z7544 u88 88),Z3189,Z3189⟩,(R Z4243 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4744 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1204 u32 32),Z5493,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u113 Z2528 113),Z7067,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3491⟩,⟨⟨Z369,(R (R (R (R Z4928 u38 38) u76 76) u84 84) u102 102),Z369,Z369⟩,⟨Z1758,(R (R Z5835 u103 103) u124 124),Z1758,Z1758⟩,⟨(R u113 Z2727 113),(R Z7186 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3715⟩,⟨⟨(R u79 Z648 79),(R (R Z5149 u100 100) u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z6762 u82 82),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R u49 Z2930 49),Z7368,(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4020 u103 103)⟩,⟨⟨Z973,(R Z5297 u84 84),Z973,Z973⟩,⟨Z2312,Z6900,Z2312,Z2312⟩,⟨(R u94 Z3223 94),(R Z7566 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1074,(R Z5378 u100 100),Z1074,Z1074⟩,⟨Z2367,Z6943,Z2367,Z2367⟩,⟨(R u63 Z3272 63),Z7747,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4783 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 (R u91 Z1376 91) 92),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u92 (R u91 Z1376 91) 92),(R u92 (R u91 Z1376 91) 92)⟩,⟨(R u49 Z2549 49),Z7100,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3542⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5013 u76 76) u100 100) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1821,Z6567,Z1821,Z1821⟩,⟨Z2794,(R Z7218 u82 82),Z2794,Z2794⟩,Z3773⟩,⟨⟨(R u94 Z717 94),(R Z5193 u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2134,(R Z6796 u88 88),Z2134,Z2134⟩,⟨(R (R Z3014 u90 90) u124 124),Z7450,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4608 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1111 94),Z5400,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R Z2399 u102 102),Z6998,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3373,Z7793,Z3373,Z3373⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4859 u38 38) u100 100) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1493,(R (R (R Z5791 u38 38) u102 102) u103 103),Z1493,Z1493⟩,⟨(R u113 Z2623 113),Z7143,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3637⟩,⟨⟨(R u26 Z478 26),(R Z5038 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6728,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z2855 u103 103),(R Z7271 u82 82),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3831⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z5220 u84 84) u124 124),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u108 Z2165 108),Z6844,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3127 63),(R Z7524 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4208 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4696,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5469 u100 100),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2491 108),(R Z7037 u82 82),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3445⟩,⟨⟨(R u15 Z320 15),(R Z4901 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5810 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2672,Z7169,Z2672,Z2672⟩,Z3689⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5073,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z2047,Z6747,Z2047,Z2047⟩,⟨Z2891,(R Z7310 u88 88),Z2891,Z2891⟩,Z3880⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5279 u38 38) u84 84) u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u108 Z2218 108),Z6881,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3199 u30 30),(R Z7549 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4252 u84 84)⟩⟩,⟨⟨⟨Z148,(R Z4751 u84 84),Z148,Z148⟩,⟨Z1235,(R Z5506 u124 124),Z1235,Z1235⟩,⟨(R u113 Z2532 113),Z7078,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3500⟩,⟨⟨Z376,(R (R (R Z4935 u76 76) u84 84) u124 124),Z376,Z376⟩,⟨(R Z1762 u100 100),Z5870,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2738 113),(R Z7193 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3722⟩,⟨⟨(R u79 Z659 79),(R Z5156 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2083,Z6766,Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z7380,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4044 u124 124)⟩,⟨⟨Z980,(R Z5307 u84 84),Z980,Z980⟩,⟨Z2329,(R Z6904 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3234 63),Z7602,(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R (R (R Z5382 u38 38) u102 102) u103 103),Z1079,Z1079⟩,⟨Z2375,(R Z6949 u88 88),Z2375,Z2375⟩,⟨Z3320,Z7765,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z221 65),(R Z4791 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1447,(R (R (R Z5760 u38 38) u100 100) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2569 113),Z7106,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3547⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5019 u76 76) u100 100) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1828,Z6697,Z1828,Z1828⟩,⟨(R Z2803 u102 102),(R Z7248 u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3795⟩,⟨⟨(R u15 Z729 15),(R (R Z5200 u84 84) u103 103),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z2142,(R Z6800 u88 88),Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z7471,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4156 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4620 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,Z5407,Z1129,Z1129⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7007,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3392,Z7802,Z3392,Z3392⟩⟩,⟨⟨Z284,(R Z4864 u100 100),Z284,Z284⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R (R Z5795 u38 38) u102 102) u103 103),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2634 113),Z7148,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3644⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5053 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1980,Z6732,Z1980,Z1980⟩,⟨Z2872,(R Z7277 u82 82),Z2872,Z2872⟩,Z3859⟩,⟨⟨(R u15 Z763 15),(R Z5254 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z2173 108),Z6849,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3152 127),(R Z7529 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4222 u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4712,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1188,(R (R Z5474 u38 38) u102 102),Z1188,Z1188⟩,⟨(R u49 Z2511 49),(R Z7045 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3455⟩,⟨⟨(R u79 Z340 79),(R (R Z4911 u76 76) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z7173 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3694⟩,⟨⟨Z618,Z5081,Z618,Z618⟩,⟨(R Z2051 u38 38),(R Z6751 u82 82),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z7316 u88 88),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,(R Z3976 u76 76)⟩,⟨⟨Z927,(R (R (R (R Z5283 u38 38) u84 84) u102 102) u124 124),Z927,Z927⟩,⟨(R u108 Z2269 108),Z6886,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3203 u30 30),(R Z7554 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R Z4274 u100 100)⟩⟩,⟨⟨⟨Z159,Z4765,Z159,Z159⟩,⟨(R u91 Z1277 91),(R (R Z5670 u100 100) u124 124),(R u91 Z1277 91),(R u91 Z1277 91)⟩,⟨(R u113 Z2536 113),(R Z7082 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3510⟩,⟨⟨Z380,(R (R (R Z4943 u38 38) u76 76) u102 102),Z380,Z380⟩,⟨Z1774,(R Z5973 u88 88),Z1774,Z1774⟩,⟨(R u113 Z2745 113),(R Z7201 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3745⟩,⟨⟨Z689,(R (R Z5161 u38 38) u102 102),Z689,Z689⟩,⟨Z2102,Z6775,Z2102,Z2102⟩,⟨(R u113 Z2956 113),Z7397,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4076 u76 76)⟩,⟨⟨Z989,(R (R Z5312 u84 84) u124 124),Z989,Z989⟩,⟨Z2345,(R Z6911 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3241 63),Z7617,(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4580 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1086,(R (R Z5386 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2381,(R Z6956 u88 88),Z2381,Z2381⟩,⟨Z3327,Z7775,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z232 65),Z4796,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1478 94),(R Z5773 u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2575 113),Z7133,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1837,Z6713,Z1837,Z1837⟩,⟨(R u63 Z2814 63),(R Z7255 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3813⟩,⟨⟨(R u15 Z734 15),(R Z5204 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2146,(R Z6805 u88 88),Z2146,Z2146⟩,⟨(R u127 (R u91 Z3062 91) 127),Z7488,(R u127 (R u91 Z3062 91) 127),(R u127 (R u91 Z3062 91) 127)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4648 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1153,(R Z5415 u124 124),Z1153,Z1153⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7020,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3399,Z7827,Z3399,Z3399⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4868 u38 38) u102 102) u103 103),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R (R Z5800 u38 38) u102 102) u124 124),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2653,Z7152,Z2653,Z2653⟩,Z3661⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5064 u38 38) u84 84) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z2002,Z6738,Z2002,Z2002⟩,⟨Z2880,(R Z7288 u82 82),Z2880,Z2880⟩,Z3863⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5270 u84 84) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2177 108),Z6860,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3164 127),(R Z7537 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4236 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4734 u76 76) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1195,(R (R Z5478 u38 38) u102 102),Z1195,Z1195⟩,⟨(R u49 Z2524 49),(R Z7051 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩,⟨⟨Z356,(R Z4920 u76 76),Z356,Z356⟩,⟨(R Z1734 u38 38),(R Z5823 u103 103),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2700,(R Z7180 u82 82),Z2700,Z2700⟩,Z3701⟩,⟨⟨Z643,Z5087,Z643,Z643⟩,⟨(R Z2056 u38 38),(R Z6757 u82 82),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u49 Z2920 49),Z7353,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3988⟩,⟨⟨(R u91 Z960 91),(R (R Z5289 u84 84) u103 103),(R u91 Z960 91),(R u91 Z960 91)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z6893,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨(R u94 Z3212 94),(R Z7562 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R Z4282 u103 103)⟩⟩,⟨⟨⟨Z164,(R (R Z4774 u84 84) u100 100),Z164,Z164⟩,⟨(R u26 Z1298 26),(R (R Z5677 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2541,(R Z7088 u88 88),Z2541,Z2541⟩,Z3519⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4949 u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1787,Z6099,Z1787,Z1787⟩,⟨(R Z2776 u38 38),(R (R Z7207 u82 82) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3759⟩,⟨⟨(R Z697 u30 30),(R Z5165 u103 103),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2108,(R Z6779 u88 88),Z2108,Z2108⟩,⟨Z2977,(R Z7404 u88 88),Z2977,Z2977⟩,(R Z4098 u76 76)⟩,⟨⟨Z1025,Z5324,Z1025,Z1025⟩,⟨Z2351,(R Z6916 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3257 127),Z7632,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4340 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4366,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,(R (R Z5374 u100 100) u103 103),Z1070,Z1070⟩,⟨Z2360,Z6936,Z2360,Z2360⟩,⟨(R u63 Z3267 63),Z7740,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4780 u84 84),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u92 (R u91 Z1370 91) 92),(R (R (R (R Z5753 u38 38) u100 100) u102 102) u103 103),(R u92 (R u91 Z1370 91) 92),(R u92 (R u91 Z1370 91) 92)⟩,⟨(R u49 Z2546 49),(R Z7094 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3528⟩,⟨⟨(R u1 Z411 1),(R (R Z5000 u76 76) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6375 u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2783,(R (R Z7213 u82 82) u88 88),Z2783,Z2783⟩,Z3764⟩,⟨⟨(R u94 Z707 94),(R Z5176 u124 124),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2115,Z6791,Z2115,Z2115⟩,⟨Z3008,Z7422,Z3008,Z3008⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4596 u38 38) u102 102),Z35,Z35⟩,⟨(R Z1097 u30 30),(R Z5394 u103 103),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2395 u102 102),Z6970,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3357,Z7784,Z3357,Z3357⟩⟩,⟨⟨Z261,(R Z4811 u124 124),Z261,Z261⟩,⟨(R u94 Z1483 94),(R (R Z5788 u100 100) u124 124),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2610 49),Z7138,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3632⟩,⟨⟨Z472,(R (R (R Z5028 u38 38) u76 76) u102 102),Z472,Z472⟩,⟨(R Z1894 u38 38),Z6722,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),(R Z7263 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3828⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2159 u44 44),Z6817,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7499 u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z4191 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5465 u100 100) u103 103),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2477 u44 44),Z7034,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3436,Z7852,Z3436,Z3436⟩⟩,⟨⟨Z300,(R (R (R Z4874 u38 38) u102 102) u124 124),Z300,Z300⟩,⟨Z1659,(R (R Z5806 u38 38) u102 102),Z1659,Z1659⟩,⟨Z2668,Z7162,Z2668,Z2668⟩,Z3683⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R Z5070 u84 84),(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,⟨Z2038,Z6744,Z2038,Z2038⟩,⟨Z2885,(R Z7293 u88 88),Z2885,Z2885⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5276 u84 84) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2212 u44 44),Z6871,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3191,(R Z7545 u88 88),Z3191,Z3191⟩,(R Z4244 u84 84)⟩⟩,⟨⟨⟨Z139,(R Z4748 u76 76),Z139,Z139⟩,⟨(R Z1206 u32 32),Z5502,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u113 Z2529 113),(R Z7068 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3495⟩,⟨⟨Z372,(R (R Z4930 u76 76) u84 84),Z372,Z372⟩,⟨(R (R Z1759 u100 100) u102 102),Z5851,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2731 113),(R Z7187 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3716⟩,⟨⟨(R u79 Z656 79),(R Z5153 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z6763 u82 82),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u49 Z2932 49),Z7369,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4024⟩,⟨⟨Z974,(R Z5299 u84 84),Z974,Z974⟩,⟨Z2318,(R Z6901 u82 82),Z2318,Z2318⟩,⟨(R Z3224 u128 128),Z7588,(R Z3224 u128 128),(R Z3224 u128 128)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4492,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,(R Z5379 u100 100),Z1075,Z1075⟩,⟨(R Z2369 u38 38),Z6944,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3317,Z7751,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z201 1),Z4784,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 (R u91 Z1377 91) 92),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u92 (R u91 Z1377 91) 92),(R u92 (R u91 Z1377 91) 92)⟩,⟨(R u49 Z2550 49),Z7101,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3543⟩,⟨⟨(R u65 Z437 65),(R (R Z5014 u76 76) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1822,Z6599,Z1822,Z1822⟩,⟨(R Z2800 u102 102),(R Z7220 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3774⟩,⟨⟨(R Z719 u80 80),(R Z5196 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2135,(R Z6797 u88 88),Z2135,Z2135⟩,⟨(R (R Z3015 u90 90) u124 124),Z7458,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,Z4128⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4610 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,(R Z5401 u124 124),Z1112,Z1112⟩,⟨(R Z2400 u102 102),Z6999,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3375,Z7794,Z3375,Z3375⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4860 u100 100) u103 103),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1499 u95 95),(R (R (R Z5792 u38 38) u102 102) u103 103),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2624 113),Z7144,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3639⟩,⟨⟨Z481,(R (R Z5040 u76 76) u124 124),Z481,Z481⟩,⟨(R (R Z1920 u102 102) u103 103),Z6729,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2859,(R Z7274 u82 82),Z2859,Z2859⟩,Z3832⟩,⟨⟨(R u15 Z759 15),(R Z5221 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z2166 108),Z6845,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3128 63),(R Z7525 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4216 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4706,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1183,(R Z5470 u100 100),Z1183,Z1183⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z7039 u82 82) u88 88),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3451⟩,⟨⟨(R u79 Z328 79),Z4902,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5811 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2673,Z7170,Z2673,Z2673⟩,Z3690⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5078 u100 100),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z2048,(R Z6748 u82 82),Z2048,Z2048⟩,⟨Z2897,(R Z7311 u88 88),Z2897,Z2897⟩,Z3881⟩,⟨⟨Z887,(R (R (R Z5280 u38 38) u84 84) u102 102),Z887,Z887⟩,⟨(R u108 Z2223 108),Z6882,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3200 u30 30),(R Z7550 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4254⟩⟩,⟨⟨⟨Z154,Z4752,Z154,Z154⟩,⟨(R u26 Z1242 26),Z5507,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u113 Z2533 113),Z7079,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3501⟩,⟨⟨Z377,(R (R Z4936 u76 76) u84 84),Z377,Z377⟩,⟨(R Z1763 u102 102),(R Z5871 u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2739 113),(R Z7195 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3733⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5157 u38 38) u102 102) u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2084,Z6769,Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z7382,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4052 u76 76)⟩,⟨⟨Z982,(R Z5309 u84 84),Z982,Z982⟩,⟨Z2342,(R Z6907 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3235 63),Z7604,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4306 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4553 u38 38) u100 100) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1080,(R (R Z5383 u38 38) u102 102),Z1080,Z1080⟩,⟨Z2377,(R Z6950 u88 88),Z2377,Z2377⟩,⟨Z3321,Z7766,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z225 65),Z4792,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1469 u30 30),(R (R Z5761 u100 100) u103 103),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2570 113),Z7128,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3550⟩,⟨⟨(R u65 Z447 65),(R (R Z5020 u76 76) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1830,Z6699,Z1830,Z1830⟩,⟨(R Z2804 u102 102),(R Z7250 u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3799⟩,⟨⟨(R u15 Z730 15),(R Z5201 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2143,(R Z6802 u88 88),Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z7472,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4636 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1130,Z5409,Z1130,Z1130⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7008,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3393,Z7814,Z3393,Z3393⟩⟩,⟨⟨Z285,(R Z4865 u100 100),Z285,Z285⟩,⟨(R u94 Z1535 94),(R (R Z5796 u38 38) u102 102),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2635 113),Z7149,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3645⟩,⟨⟨(R Z507 u76 76),(R Z5057 u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1989,Z6733,Z1989,Z1989⟩,⟨Z2875,(R Z7280 u82 82),Z2875,Z2875⟩,Z3860⟩,⟨⟨(R u15 Z765 15),(R Z5255 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z2174 108),Z6853,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3153 127),(R Z7530 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4224 u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4716 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1189,(R (R Z5475 u38 38) u102 102),Z1189,Z1189⟩,⟨(R u49 Z2514 49),(R Z7046 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5815 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R Z7174 u82 82) u88 88),(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,Z3696⟩,⟨⟨(R u15 Z621 15),Z5082,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2052 u38 38),(R Z6754 u82 82),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z7317 u88 88),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,(R Z3982 u84 84)⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5284 u38 38) u84 84) u102 102),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6887 u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3208,(R Z7555 u88 88),Z3208,Z3208⟩,(R Z4276 u100 100)⟩⟩,⟨⟨⟨Z160,(R Z4768 u84 84),Z160,Z160⟩,⟨(R Z1286 u90 90),(R Z5671 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2537 113),(R Z7085 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3512⟩,⟨⟨Z383,(R (R Z4944 u76 76) u103 103),Z383,Z383⟩,⟨Z1782,Z6025,Z1782,Z1782⟩,⟨Z2753,(R (R Z7202 u82 82) u88 88),Z2753,Z2753⟩,Z3746⟩,⟨⟨(R Z692 u30 30),(R (R Z5162 u38 38) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2104,Z6776,Z2104,Z2104⟩,⟨(R u113 Z2958 113),(R Z7401 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R (R Z4086 u38 38) u76 76) u102 102)⟩,⟨⟨(R Z995 u28 28),(R (R Z5318 u38 38) u102 102),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2347,(R Z6913 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3247 63),Z7622,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4584 u100 100) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R (R Z5387 u38 38) u102 102),Z1088,Z1088⟩,⟨Z2384,(R Z6957 u88 88),Z2384,Z2384⟩,⟨Z3328,Z7778,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z233 65),(R Z4797 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1479 94),(R Z5783 u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2593 u82 82),Z7134,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3594⟩,⟨⟨Z455,(R (R (R Z5024 u38 38) u76 76) u102 102),Z455,Z455⟩,⟨(R Z1843 u44 44),(R Z6714 u82 82),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u63 Z2815 63),(R Z7256 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3816⟩,⟨⟨(R u15 Z735 15),(R Z5205 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2153,Z6808,Z2153,Z2153⟩,⟨(R u127 (R u91 Z3063 91) 127),(R Z7491 u88 88),(R u127 (R u91 Z3063 91) 127),(R u127 (R u91 Z3063 91) 127)⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,Z5416,Z1167,Z1167⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7021,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,Z7829,Z3420,Z3420⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4869 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R Z5801 u38 38) u102 102),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2664,Z7154,Z2664,Z2664⟩,Z3663⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5065 u84 84) u103 103),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z2030,Z6739,Z2030,Z2030⟩,⟨Z2881,(R Z7289 u82 82),Z2881,Z2881⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5271 u84 84) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2178 108),Z6862,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3166 127),(R Z7538 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4735 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1198,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1198,Z1198⟩,⟨(R u113 Z2525 113),(R Z7052 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3465⟩,⟨⟨Z359,(R (R Z4921 u76 76) u84 84),Z359,Z359⟩,⟨(R Z1735 u38 38),(R Z5828 u103 103),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2706 49),(R Z7181 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3703⟩,⟨⟨(R u79 Z645 79),(R (R Z5093 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2076,(R Z6758 u82 82),Z2076,Z2076⟩,⟨(R u49 Z2921 49),Z7359,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4012 u100 100)⟩,⟨⟨(R u91 Z961 91),(R (R Z5291 u84 84) u103 103),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z6895,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨(R u94 Z3213 94),(R Z7563 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩,(R Z4284 u103 103)⟩⟩,⟨⟨⟨Z165,(R (R (R Z4775 u38 38) u84 84) u102 102),Z165,Z165⟩,⟨(R u26 Z1308 26),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2542 49),(R Z7089 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3521⟩,⟨⟨(R Z401 u80 80),(R (R Z4950 u76 76) u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1788,Z6167,Z1788,Z1788⟩,⟨(R Z2777 u38 38),(R (R Z7208 u82 82) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3760⟩,⟨⟨Z702,(R Z5167 u103 103),Z702,Z702⟩,⟨Z2109,Z6783,Z2109,Z2109⟩,⟨(R u26 Z2978 26),(R Z7408 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4100 u76 76)⟩,⟨⟨Z1044,Z5326,Z1044,Z1044⟩,⟨Z2352,Z6929,Z2352,Z2352⟩,⟨(R u127 Z3260 127),Z7734,(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4348⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25145 ok25145)
