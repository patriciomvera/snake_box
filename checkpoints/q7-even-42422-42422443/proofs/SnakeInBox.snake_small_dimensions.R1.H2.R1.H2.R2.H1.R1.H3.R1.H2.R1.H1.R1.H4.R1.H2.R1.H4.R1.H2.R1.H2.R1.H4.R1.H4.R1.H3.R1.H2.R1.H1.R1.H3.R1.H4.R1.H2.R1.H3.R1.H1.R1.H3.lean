import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s22201 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 107214866546746) (lf 155653) (lf 155653)) (node (lf 12617859212) (lf 1117009263874179144) (lf 12617859212) (lf 12617859212)) (node (lf 134705007206611) (lf 103358119936036) (lf 134705007206611) (lf 134705007206611)) (lf 16846250171)) (node (node (lf 1155211) (lf 7084306414808068325404) (lf 1155211) (lf 1155211)) (node (lf 35737953558569) (lf 107764958527508) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766813) (lf 1044956066809086000) (lf 139103053766813) (lf 139103053766813)) (lf 3391773)) (node (node (lf 1237129) (lf 6863008542915004121128) (lf 1237129) (lf 1237129)) (node (lf 516155) (lf 1004423675128807474) (lf 516155) (lf 516155)) (lf 66528037642313) (lf 3490135)) (node (node (lf 417827) (lf 8855301942174068244526) (lf 417827) (lf 417827)) (node (lf 7315529803) (lf 828737101985251336) (lf 7315529803) (lf 7315529803)) (lf 8255332435) (lf 954870333855924252))) (node (node (node (lf 1089541) (lf 107215269396544) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 1135039055815114848) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 115461874925604) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1153060609204125884)) (node (node (lf 9530605704) (lf 9297942725255005323292) (lf 9530605704) (lf 9530605704)) (node (lf 16711622825) (lf 13154902052) (lf 16711622825) (lf 16711622825)) (node (lf 12986944728738600452128) (lf 8560226100085774745656) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162411)) (node (node (lf 14698111123) (lf 9150422822457658785832) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151800) (lf 122609640964178) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1117020816129425576) (lf 3211625)) (node (node (lf 100617059360903) (lf 954863182198407222) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300559) (lf 990866690986606600) (lf 114912858300559) (lf 114912858300559)) (lf 16980549875) (lf 92369916067880))) (node (node (node (lf 4764803079) (lf 954876383787122766) (lf 4764803079) (lf 4764803079)) (node (lf 16308986035) (lf 909832137216704520) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439131) (lf 8117414160427787976742) (lf 121510733439131) (lf 121510733439131)) (lf 1958079)) (node (node (lf 14161240211) (lf 8855301932278463594524) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 1004403883113906214) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 108864805371974) (lf 1892515) (lf 1892515)) (lf 3277117)) (node (node (lf 85837127663781805736230924) (lf 1116985074618269736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 108864469827654) (lf 1630279) (lf 1630279)) (lf 7584211023) (lf 3375481)) (node (node (lf 57727112241161) (lf 102261024423994) (lf 57727112241161) (lf 57727112241161)) (node (lf 7584096337) (lf 8117504215927661133832) (lf 7584096337) (lf 7584096337)) (lf 16712130743) (lf 1134999476013858856))) (node (node (node (lf 1122437) (lf 1117010368419266646) (lf 1122437) (lf 1122437)) (node (lf 134153036562580) (lf 1004403881369075724) (lf 134153036562580) (lf 134153036562580)) (node (lf 6241869909) (lf 101162317971504) (lf 6241869909) (lf 6241869909)) (lf 17249018097)) (node (node (lf 14295408773) (lf 981870487116922908) (lf 14295408773) (lf 14295408773)) (node (lf 12685107357) (lf 990896932791222314) (lf 12685107357) (lf 12685107357)) (node (lf 16443547845) (lf 1099005865581510760) (lf 16443547845) (lf 16443547845)) (lf 3342667)) (node (node (lf 1269911) (lf 981877084186689576) (lf 1269911) (lf 1269911)) (node (lf 57729796874249) (lf 1098993770618060882) (lf 57729796874249) (lf 57729796874249)) (lf 62129722695729) (lf 3408255)) (node (node (lf 101166412513416) (lf 9298086860234290741312) (lf 101166412513416) (lf 101166412513416)) (node (lf 8043744303020015894674) (lf 882806691966943252) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114361) (lf 1135014320159031342)))) (node (node (node (node (lf 1106053) (lf 981891933633462330) (lf 1106053) (lf 1106053)) (node (lf 1540236) (lf 138546787385416) (lf 1540236) (lf 1540236)) (node (lf 14832803989) (lf 120952453464100) (lf 14832803989) (lf 14832803989)) (lf 68727329366109)) (node (node (lf 1171595) (lf 7895963154052764991516) (lf 1171595) (lf 1171595)) (node (lf 1405189058262908968) (lf 909832138022010900) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1135028616763703452) (lf 882808893406150712) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3359007)) (node (node (lf 1515669) (lf 7822239234749645635624) (lf 1515669) (lf 1515669)) (node (lf 1564859) (lf 122608701341752) (lf 1564859) (lf 1564859)) (lf 108807751488355205487820840) (lf 3473755)) (node (node (lf 1315073083908046852) (lf 1080959575597318190) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7315480589) (lf 1044909887320260616) (lf 7315480589) (lf 7315480589)) (lf 16443662547) (lf 1080971123422527516))) (node (node (node (lf 1409392645) (lf 1135012670153392192) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446953) (lf 860268901815189512) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430036119) (lf 134153572876324) (lf 14430036119) (lf 14430036119)) (lf 2105595)) (node (node (lf 1204243) (lf 9150404801462079504412) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 111063492804644) (lf 16711688377) (lf 16711688377)) (node (lf 843877) (lf 909834889485434940) (lf 843877) (lf 843877)) (lf 3506479)) (node (node (lf 8043618171440365453450) (lf 7822284270745919422504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 127558315704424) (lf 581699) (lf 581699)) (lf 7315742795) (lf 3285391)) (node (node (lf 8486322021408760414342) (lf 927841585239539766) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297806) (lf 8560117987306438590472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712114389) (lf 954855490918711336))) (node (node (node (lf 11208351879) (lf 1080977173353726030) (lf 11208351879) (lf 11208351879)) (node (lf 16443187379) (lf 1044940126038065160) (lf 16443187379) (lf 16443187379)) (node (lf 138003407855771) (lf 1044926380263669798) (lf 138003407855771) (lf 138003407855771)) (lf 8658067569)) (node (node (lf 1243008891726479364) (lf 85768350007324) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7010609527555859234970) (lf 891817740720455718) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 111063828627530) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 121508719730829) (lf 8855364989270316662824) (lf 121508719730829) (lf 121508719730829)) (node (lf 47833655336967) (lf 1004423676739420234) (lf 47833655336967) (lf 47833655336967)) (lf 16175194347) (lf 3473785)) (node (node (lf 31338833158153) (lf 1135009369001033786) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 107761535057932) (lf 1728595) (lf 1728595)) (lf 16577650871) (lf 864786796906020910))) (node (node (node (lf 2885902347) (lf 1117012567442522202) (lf 2885902347) (lf 2885902347)) (node (lf 93694038668630720082395158) (lf 1004411577950584844) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321749) (lf 108864805060656) (lf 6510321749) (lf 6510321749)) (lf 3162371)) (node (node (lf 3691175955) (lf 1134992876326617116) (lf 3691175955) (lf 3691175955)) (node (lf 139100906021021) (lf 122607894986800) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 1098999263142969436) (lf 7047274535) (lf 7047274535)) (lf 3408207)) (node (node (lf 1237135) (lf 1134999473396383784) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 122610311331932) (lf 1663051) (lf 1663051)) (lf 111225898279995991998988336) (lf 756694358065217564)) (node (node (lf 127555698237576) (lf 9298113881832055013440) (lf 127555698237576) (lf 127555698237576)) (node (lf 1744981) (lf 936856484565352468) (lf 1744981) (lf 1744981)) (lf 9445854497302812360888) (lf 927848737836482614)))) (node (node (node (node (lf 1204359) (lf 1135009371618508858) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 9298140914424935563348) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206597) (lf 936849882931986468) (lf 134705007206597) (lf 134705007206597)) (lf 139105067245789)) (node (node (lf 11745222795) (lf 9150341751067296202780) (lf 11745222795) (lf 11745222795)) (node (lf 16711622839) (lf 1044940126843371540) (lf 16711622839) (lf 16711622839)) (node (lf 794719) (lf 909834889216999480) (lf 794719) (lf 794719)) (lf 3227941)) (node (node (lf 3959660571) (lf 9150404808059149271080) (lf 3959660571) (lf 3959660571)) (node (lf 35738222010417) (lf 1004411581171810364) (lf 35738222010417) (lf 35738222010417)) (lf 132506789404841) (lf 3408225)) (node (node (lf 1315106069256880132) (lf 1080959575597514798) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1495245659191197708) (lf 8117315064743311228936) (lf 1495245659191197708) (lf 1495245659191197708)) (lf 16846315699) (lf 783718705078321192))) (node (node (node (lf 10000343173) (lf 116561319460936) (lf 10000343173) (lf 10000343173)) (node (lf 63225878470707) (lf 1004393985495842824) (lf 63225878470707) (lf 63225878470707)) (node (lf 2040021) (lf 936839987327270950) (lf 2040021) (lf 2040021)) (lf 2105535)) (node (node (lf 5570224147) (lf 837755299040804892) (lf 5570224147) (lf 5570224147)) (node (lf 32439015923739) (lf 127556167467044) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 107764756873276) (lf 1892581) (lf 1892581)) (lf 3162419)) (node (node (lf 51129237020685) (lf 8855301938875533361192) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 134155385471092) (lf 1630403) (lf 1630403)) (lf 16040943787) (lf 3457393)) (node (node (lf 31338833174565) (lf 963870382258569270) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465225) (lf 846751503984590856) (lf 5436465225) (lf 5436465225)) (lf 9298276040563618513108) (lf 981877088682983464))) (node (node (node (lf 13356032135) (lf 981901280086278228) (lf 13356032135) (lf 13356032135)) (node (lf 12685090965) (lf 860268902083624972) (lf 12685090965) (lf 12685090965)) (node (lf 9224371956933029675162) (lf 990899681570291754) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658034785)) (node (node (lf 1243039678521843716) (lf 927827291588378652) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 35738222026781) (lf 990896932522786854) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 114362363510864) (lf 7315726437) (lf 7315726437)) (lf 3522881)) (node (node (lf 990895282651873420) (lf 8043735271623384268840) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035945575865442498) (lf 122609103372362) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16040943823) (lf 3219847)) (node (node (lf 57728186064937) (lf 105559559307328) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020455122562727954) (lf 909834886264209420) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 13872528070710259515496) (lf 954870335063883822))) (node (node (node (lf 11476770955) (lf 136352529055840) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 1044940126306500620) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 120959433146416) (lf 6510321693) (lf 6510321693)) (lf 3293443)) (node (node (lf 1499287) (lf 6715398561528040243240) (lf 1499287) (lf 1499287)) (node (lf 12953559197) (lf 122609103093808) (lf 12953559197) (lf 12953559197)) (lf 15638257863) (lf 3162451)) (node (node (lf 1826959) (lf 819750796135940142) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 1099005867393450088) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140753663541480) (lf 878301993364799516)) (node (node (lf 10994736881380117200906) (lf 1116998268757999680) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045589) (lf 1098986071150985236) (lf 64327672045589) (lf 64327672045589)) (lf 8255135803) (lf 100062001127478)))) (node (node (node (node (lf 1335435) (lf 927848738507571264) (lf 1335435) (lf 1335435)) (node (lf 91277957943849737030778894) (lf 9298276022413756923988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 1044938474622779428) (lf 1761367) (lf 1761367)) (lf 1153060609606975676)) (node (node (lf 9597722761) (lf 7822203199355556839452) (lf 9597722761) (lf 9597722761)) (node (lf 12953526441) (lf 105014769303588) (lf 12953526441) (lf 12953526441)) (node (lf 1827035) (lf 1044942878038360120) (lf 1827035) (lf 1827035)) (lf 3162407)) (node (node (lf 10537361547) (lf 7822257249148155150376) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 122609104093258) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136904835899561) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 864791188845625398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 828737101985349640) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13724936103172250681444) (lf 837761900606865448))) (node (node (node (lf 13221666949) (lf 13087014984) (lf 13221666949) (lf 13221666949)) (node (lf 12550856883) (lf 107764958429192) (lf 12550856883) (lf 12550856883)) (node (lf 67626072694859) (lf 7674674288259443916838) (lf 67626072694859) (lf 67626072694859)) (lf 2056383)) (node (node (lf 14161191059) (lf 7600923335263932383260) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 134155384815652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 936857587298205766) (lf 1876131) (lf 1876131)) (lf 3211577)) (node (node (lf 85837127537679366701088780) (lf 954855485617012776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 116561454579844) (lf 1004418178912763974) (lf 116561454579844) (lf 116561454579844)) (lf 1126030764498567338) (lf 3178869)) (node (node (lf 26940786663433) (lf 9150666024534118629430) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434569) (lf 990899679288590344) (lf 62127843434569) (lf 62127843434569)) (lf 8121147447) (lf 1080956280485314600))) (node (node (node (lf 1188989884648439812) (lf 1135023667417153620) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134153036562610) (lf 860278797688422412) (lf 134153036562610) (lf 134153036562610)) (node (lf 53332555817045) (lf 107764488011824) (lf 53332555817045) (lf 53332555817045)) (lf 8657838145)) (node (node (lf 10537312389) (lf 954848889352650780) (lf 10537312389) (lf 10537312389)) (node (lf 1423205656265465914) (lf 107764958707754) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7315693605) (lf 1044956072983199836) (lf 7315693605) (lf 7315693605)) (lf 3424585)) (node (node (lf 270351) (lf 9298113868637915480104) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 122609506025552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040714415) (lf 3441021)) (node (node (lf 101716168335497) (lf 7822347334334842257472) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410819158163) (lf 107761535647756) (lf 120410819158163) (lf 120410819158163)) (lf 16712130793) (lf 107214061436974))) (node (node (node (lf 11476885643) (lf 1135043458626453624) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925142) (lf 860278798225293332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 936857579513495600) (lf 68725718556701) (lf 68725718556701)) (lf 3178773)) (node (node (lf 12282159239) (lf 7822203205952626606120) (lf 12282159239) (lf 12282159239)) (node (lf 2072765) (lf 891817741525762098) (lf 2072765) (lf 2072765)) (lf 16577781959) (lf 3359063)) (node (node (lf 6510092321) (lf 864786790799114286) (lf 6510092321) (lf 6510092321)) (node (lf 1053955576127045770) (lf 666607514057605128) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1990771) (lf 878307490923020316)) (node (node (lf 12550758539) (lf 9298276011418640646208) (lf 12550758539) (lf 12550758539)) (node (lf 14832804051) (lf 990883183660941348) (lf 14832804051) (lf 14832804051)) (lf 16980598971) (lf 1135014320695902262))))) (node (node (node (node (node (lf 90119) (lf 927848738104918074) (lf 90119) (lf 90119)) (node (lf 1540266) (lf 1135023662652096584) (lf 1540266) (lf 1540266)) (node (lf 134704470319253) (lf 13153730596) (lf 134704470319253) (lf 134704470319253)) (lf 16846119099)) (node (node (lf 1155205) (lf 756690504137375772) (lf 1155205) (lf 1155205)) (node (lf 66524816023607) (lf 122608701046804) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053717661) (lf 120953527566384) (lf 139103053717661) (lf 139103053717661)) (lf 3440925)) (node (node (lf 1515671) (lf 7084369471799921393704) (lf 1515671) (lf 1515671)) (node (lf 516151) (lf 1098983324385181746) (lf 516151) (lf 516151)) (lf 66528037642281) (lf 3359067)) (node (node (lf 1368227) (lf 9150449847353957941294) (lf 1368227) (lf 1368227)) (node (lf 5436432397) (lf 846751500763168776) (lf 5436432397) (lf 5436432397)) (lf 8255332403) (lf 963877533110681628))) (node (node (node (lf 872488965) (lf 1080969474624847936) (lf 872488965) (lf 872488965)) (node (lf 35737416622121) (lf 9298276037806919712880) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134471) (lf 120959433146404) (lf 14430134471) (lf 14430134471)) (lf 1007727)) (node (node (lf 13959807116) (lf 7084369465202851627036) (lf 13959807116) (lf 13959807116)) (node (lf 2039993) (lf 14966882340) (lf 2039993) (lf 2039993)) (node (lf 12987084341976450695200) (lf 8560235107285029503032) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326251)) (node (node (lf 12550627467) (lf 9297996775047603634216) (lf 12550627467) (lf 12550627467)) (node (lf 140750441922748) (lf 120959433957468) (lf 140750441922748) (lf 140750441922748)) (lf 1117024664621465768) (lf 3309929)) (node (node (lf 6715398561535624495238) (lf 100062001168438) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405666967751) (lf 1044909887320358920) (lf 131405666967751) (lf 131405666967751)) (lf 16443662549) (lf 107213658587176))) (node (node (node (lf 4765048839) (lf 963883583041880142) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 1004418174752014344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 936856485773312038) (lf 121510733373595) (lf 121510733373595)) (lf 9445859000902036996286)) (node (node (lf 14161436819) (lf 9150449837458353291292) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 1004406082137194534) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 936859786321461322) (lf 1990891) (lf 1990891)) (lf 3309885)) (node (node (lf 86322065875085) (lf 1134999473396187176) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 122608834936902) (lf 47834058006599) (lf 47834058006599)) (lf 7584210991) (lf 3408249)) (node (node (lf 31339370061861) (lf 1135009369000837178) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192777) (lf 8560280116893024223240) (lf 62128917192777) (lf 62128917192777)) (lf 16577880279) (lf 1135014319756378152))) (node (node (node (lf 1384585) (lf 1135024766928781398) (lf 1384585) (lf 1384585)) (node (lf 1499191) (lf 107764958461964) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 891816085010481200) (lf 68725718605909) (lf 68725718605909)) (lf 17249018049)) (node (node (lf 1745045) (lf 9298140883638609985564) (lf 1745045) (lf 1745045)) (node (lf 16980091067) (lf 1044940128319766570) (lf 16980091067) (lf 16980091067)) (node (lf 134155989721284) (lf 134153572876396) (lf 134155989721284) (lf 134155989721284)) (lf 3391821)) (node (node (lf 1269903) (lf 8855419032465845207080) (lf 1269903) (lf 1269903)) (node (lf 1477224663142154248) (lf 1099000918718709842) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 62129722499121) (lf 3441023)) (node (node (lf 127555698237606) (lf 954868680561950784) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929188018558074372242) (lf 8560117993903508357140) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17249018089) (lf 878304194132918326)))) (node (node (node (node (lf 1138821) (lf 107214866743354) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1080977167783559246) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 127550328537124) (lf 16443416773) (lf 16443416773)) (lf 68727329366077)) (node (node (lf 1171591) (lf 8043537106642709839900) (lf 1171591) (lf 1171591)) (node (lf 12953526455) (lf 1004413777510744084) (lf 12953526455) (lf 12953526455)) (node (lf 138553297944732) (lf 7305757431078695960632) (lf 138553297944732) (lf 138553297944732)) (lf 3490079)) (node (node (lf 1515657) (lf 7896026211044618059816) (lf 1515657) (lf 1515657)) (node (lf 1564855) (lf 1004411580903374904) (lf 1564855) (lf 1564855)) (lf 108807456308923179341512744) (lf 3490139)) (node (node (lf 1315106069458231330) (lf 8855364992568851546158) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 7315628113) (lf 74774038741000) (lf 7315628113) (lf 7315628113)) (lf 16443662515) (lf 1116999920441557020))) (node (node (node (lf 2483134469) (lf 1135014321366990912) (lf 2483134469) (lf 2483134469)) (node (lf 1369155862660497448) (lf 105012487553032) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9076798001593970114710) (lf 1044949469739221028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105591)) (node (node (lf 1543675923) (lf 837755297430192156) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 122609640030244) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 936856487249707068) (lf 942181) (lf 942181)) (lf 3522863)) (node (node (lf 1286173) (lf 7896071247040891846696) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 13154902124) (lf 614467) (lf 614467)) (lf 7315742763) (lf 3375473)) (node (node (lf 8486322024707295297670) (lf 954863183003811894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125265038) (lf 828737105475076104) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16980549861) (lf 954870334661230632))) (node (node (node (lf 13355835527) (lf 1117005970372755534) (lf 13355835527) (lf 13355835527)) (node (lf 12685041813) (lf 105012488142856) (lf 12685041813) (lf 12685041813)) (node (lf 138003407790235) (lf 882806693443338282) (lf 138003407790235) (lf 138003407790235)) (lf 8658067553)) (node (node (lf 1243039678521843730) (lf 1080949679992668188) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 9224227824150620029082) (lf 1004411579695415334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1597603) (lf 1098989372907094090) (lf 1597603) (lf 1597603)) (lf 3440961)) (node (node (lf 846763051944411276) (lf 9150512894450206359592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217785703672605851654) (lf 1044946177043005514) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194343) (lf 3506553)) (node (node (lf 57728185999397) (lf 9298276008120105762874) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618231379) (lf 846753699786522636) (lf 50033618231379) (lf 50033618231379)) (lf 9150697582724241866934) (lf 878307492130979886))) (node (node (node (lf 5033517067) (lf 1135026965952036954) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855654) (lf 909832137485139980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057749) (lf 111063828348976) (lf 68725987057749) (lf 68725987057749)) (lf 3187075)) (node (node (lf 5838921751) (lf 9150666010240467468316) (lf 5838921751) (lf 5838921751)) (node (lf 1581245) (lf 13154902064) (lf 1581245) (lf 1581245)) (lf 6912794663) (lf 3440975)) (node (node (lf 1564823) (lf 9150666016837537234984) (lf 1564823) (lf 1564823)) (node (lf 6107553867) (lf 1099000919389798492) (lf 6107553867) (lf 6107553867)) (lf 111225898279995991730552880) (lf 878294296783290396)) (node (node (lf 1400875) (lf 963875879816708160) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 945863683820109844) (lf 64327672045651) (lf 64327672045651)) (lf 2056315) (lf 954870335600754742)))) (node (node (node (node (lf 1335431) (lf 1135014320964337722) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 1117009263874277460) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007206549) (lf 990893079265738788) (lf 134705007206549) (lf 134705007206549)) (lf 141304224719069)) (node (node (lf 11745222791) (lf 9297915703657241051164) (lf 11745222791) (lf 11745222791)) (node (lf 12953526455) (lf 122605479493652) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 936856486981271608) (lf 778331) (lf 778331)) (lf 3260709)) (node (node (lf 6107144219) (lf 9297978760649094119464) (lf 6107144219) (lf 6107144219)) (node (lf 35737953509409) (lf 108864806051910) (lf 35737953509409) (lf 35737953509409)) (lf 136904835915945) (lf 3440993)) (node (node (lf 1368103) (lf 1116988373153349678) (lf 1368103) (lf 1368103)) (node (lf 1495254456089575436) (lf 8560036922513145774088) (lf 1495254456089575436) (lf 1495254456089575436)) (lf 16309182643) (lf 878297596123529256))) (node (node (node (lf 13221568645) (lf 117660831105096) (lf 13221568645) (lf 13221568645)) (node (lf 11289668611578869858322) (lf 860280996443275272) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16644751572) (lf 990883183661023270) (lf 16644751572) (lf 16644751572)) (lf 2056439)) (node (node (lf 10134659219) (lf 8855274910680699322396) (lf 10134659219) (lf 10134659219)) (node (lf 94902964506261946789871642) (lf 12818677796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 8560235109484052758588) (lf 1925349) (lf 1925349)) (lf 3195187)) (node (node (lf 51131384569877) (lf 9150449844055423057960) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 909835989198389318) (lf 1663171) (lf 1663171)) (lf 16846250187) (lf 3482023)) (node (node (lf 22542605918217) (lf 1080963973644025910) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223439) (lf 891820487486259208) (lf 6510223439) (lf 6510223439)) (lf 2023543) (lf 981891932425502760))) (node (node (node (lf 7305658333200028598407) (lf 116561319559252) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443220153) (lf 1004384090159480844) (lf 16443220153) (lf 16443220153)) (node (lf 9224371956933029609626) (lf 1044942877098836010) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034753)) (node (node (lf 10537312403) (lf 9150512887853136592924) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311931) (lf 1044940128051331110) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 990907379896516690) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 990895282651824268) (lf 954855486422417448) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 963883583311200390) (lf 990906280049344592) (lf 963883583311200390) (lf 963883583311200390)) (lf 16040943791) (lf 3375485)) (node (node (lf 57727649128457) (lf 1080969471201968192) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020456222074355730) (lf 936856484028481548) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 13872528070710259515448) (lf 963877534318641198))) (node (node (node (lf 13624254603) (lf 138551552344160) (lf 13624254603) (lf 13624254603)) (node (lf 100617327796375) (lf 1044957718492545036) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 127556503011376) (lf 68725987057693) (lf 68725987057693)) (lf 3326211)) (node (node (lf 1761431) (lf 6862972514117985091624) (lf 1761431) (lf 1761431)) (node (lf 16980123837) (lf 122610311200816) (lf 16980123837) (lf 16980123837)) (lf 15638257831) (lf 3277139)) (node (node (lf 999903581216882830) (lf 8855256906177794457646) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 129207314800843) (lf 134153237332076) (lf 129207314800843) (lf 129207314800843)) (lf 132507124957392) (lf 837759151358033948)) (node (node (lf 12550791339) (lf 1135012667535917120) (lf 12550791339) (lf 12550791339)) (node (lf 1531287651155091538) (lf 91262686642212) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980599027) (lf 107214598307894)))) (node (node (node (node (lf 1597579) (lf 954870336271843392) (lf 1597579) (lf 1597579)) (node (lf 855780147877691534) (lf 1117010363385905238) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672326) (lf 103361341259812) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 9445872513900345000124)) (node (node (lf 14026924173) (lf 783712103512260636) (lf 14026924173) (lf 14026924173)) (node (lf 1581241) (lf 12818186276) (lf 1581241) (lf 1581241)) (node (lf 1827031) (lf 107764488437816) (lf 1827031) (lf 1827031)) (lf 3211559)) (node (node (lf 12550643867) (lf 8043618178033072422952) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288176160) (lf 114362364190800) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 136905372803241) (lf 3539297)) (node (node (lf 100617059377319) (lf 7822284278442500816950) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 846751500763267080) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13724918087124272316500) (lf 878304193193394216))) (node (node (node (lf 882786900221427845) (lf 131954482479176) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12282388627) (lf 122608700948488) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961242) (lf 8117396146029278461990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023663)) (node (node (lf 12013723795) (lf 7822284264148849655836) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 105014500917286) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925351) (lf 945864786552963142) (lf 1925351) (lf 1925351)) (lf 3359035)) (node (node (lf 85837127663781805736280084) (lf 981877083783888936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125357547602052) (lf 990900782491205702) (lf 125357547602052) (lf 125357547602052)) (lf 8389533805) (lf 3277173)) (node (node (lf 57727649128487) (lf 864793387868880954) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192783) (lf 1044942874817134600) (lf 62128917192783) (lf 62128917192783)) (lf 7986667575) (lf 1080971124227833896))) (node (node (node (lf 9740205152082650513412) (lf 981902379597906006) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1098981675520901268) (lf 1004393985764278284) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6510321755) (lf 891813885987192880) (lf 6510321755) (lf 6510321755)) (lf 17249050873)) (node (node (lf 1286293) (lf 8855392004271011168284) (lf 1286293) (lf 1286293)) (node (lf 1423205656064114716) (lf 122608701227050) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7852564517) (lf 120959433277532) (lf 7852564517) (lf 7852564517)) (lf 3457353)) (node (node (lf 221207) (lf 963862685677174824) (lf 221207) (lf 221207)) (node (lf 57729796874311) (lf 1004423677276291154) (lf 57729796874311) (lf 57729796874311)) (lf 8855513644349823500462) (lf 3506557)) (node (node (lf 128105521160359) (lf 927847082797678656) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953375891) (lf 107762071928852) (lf 120410953375891) (lf 120410953375891)) (lf 141303956283625) (lf 1080971124630487086))) (node (node (node (lf 13624369291) (lf 6420223628153316507676) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 1004393986301149204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 1044943972181000240) (lf 8389369885) (lf 8389369885)) (lf 3277077)) (node (node (lf 14429642887) (lf 7895990182247599030312) (lf 14429642887) (lf 14429642887)) (node (lf 16980091037) (lf 1004411580500721714) (lf 16980091037) (lf 16980091037)) (lf 16577781927) (lf 3408215)) (node (node (lf 303139) (lf 7600923345159537033262) (lf 303139) (lf 303139)) (node (lf 1053962173196812426) (lf 882786899952041992) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 7852679251) (lf 89620667236380)) (node (node (lf 15772115115) (lf 113256140750920) (lf 15772115115) (lf 15772115115)) (node (lf 14295916741) (lf 1044926379994693668) (lf 14295916741) (lf 14295916741)) (lf 16846315739) (lf 864793393975787578))))) (node (node (node (node (node (lf 155659) (lf 954870335869190202) (lf 155659) (lf 155659)) (node (lf 1392780) (lf 131948912312392) (lf 1392780) (lf 1392780)) (node (lf 14832804037) (lf 108856349163556) (lf 14832804037) (lf 14832804037)) (lf 2072701)) (node (node (lf 1286285) (lf 7600815248872875294748) (lf 1286285) (lf 1286285)) (node (lf 66524279136297) (lf 891817739512496148) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553297944788) (lf 134148204101680) (lf 138553297944788) (lf 138553297944788)) (lf 3490077)) (node (node (lf 12416360585) (lf 819747495990444072) (lf 12416360585) (lf 12416360585)) (node (lf 516143) (lf 107764958822456) (lf 516143) (lf 516143)) (lf 62129453998121) (lf 3391835)) (node (node (lf 1400995) (lf 9298023799943902789678) (lf 1400995) (lf 1400995)) (node (lf 7315628107) (lf 107761266622472) (lf 7315628107) (lf 7315628107)) (lf 7718199347) (lf 981891931620196380))) (node (node (node (lf 1409359877) (lf 1080971125838446656) (lf 1409359877) (lf 1409359877)) (node (lf 62125695688745) (lf 13154902111) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577650899) (lf 127556503011364) (lf 16577650899) (lf 16577650899)) (lf 974959)) (node (node (lf 13959807112) (lf 7822239228152575868956) (lf 13959807112) (lf 13959807112)) (node (lf 12953526441) (lf 108864469516324) (lf 12953526441) (lf 12953526441)) (node (lf 106390194929471084095471648) (lf 8560280143281303289912) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3359023)) (node (node (lf 14698111115) (lf 864783492264230952) (lf 14698111115) (lf 14698111115)) (node (lf 140750441922744) (lf 122610312052828) (lf 140750441922744) (lf 140750441922744)) (lf 1117024664621449384) (lf 3342697)) (node (node (lf 8486322024707362447522) (lf 1116992771199664182) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125297862) (lf 6936804508817045258248) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980582645) (lf 927833893154439208))) (node (node (node (lf 11208302727) (lf 981897981551394894) (lf 11208302727) (lf 11208302727)) (node (lf 12685090995) (lf 990896930509520904) (lf 12685090995) (lf 12685090995)) (node (lf 138003542139035) (lf 8117504232420335550502) (lf 138003542139035) (lf 138003542139035)) (lf 2105473)) (node (node (lf 7748434236364146507923) (lf 9298023790048298139676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 107764958674982) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 945866985576218698) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 121506572230805) (lf 7822347321140702724136) (lf 121506572230805) (lf 121506572230805)) (node (lf 43435608825863) (lf 1099000917913403462) (lf 43435608825863) (lf 43435608825863)) (lf 7449927759) (lf 3424633)) (node (node (lf 26940786647049) (lf 9298113878533520130106) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174948559) (lf 666609713080860684) (lf 16174948559) (lf 16174948559)) (lf 16577880247) (lf 878301994572759086))) (node (node (node (lf 2885787659) (lf 119859854442586) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796967) (lf 122608700981260) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 1044938474622779440) (lf 8389369947) (lf 8389369947)) (lf 17248952513)) (node (node (lf 14295474325) (lf 1080949679992864796) (lf 14295474325) (lf 14295474325)) (node (lf 12685107357) (lf 105014769844266) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 8117504250012521594950) (lf 1892455) (lf 1892455)) (lf 3457357)) (node (node (lf 1564827) (lf 1080956277062631464) (lf 1564827) (lf 1564827)) (node (lf 12101532530700077023240) (lf 1044956072647655516) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 62129454063665) (lf 3473791)) (node (node (lf 127554691580040) (lf 8855392024062220468288) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206032956583854226) (lf 8560136008302017871892) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 17249018041) (lf 878307492667850806)))) (node (node (node (node (lf 1204357) (lf 1080971125435793466) (lf 1204357) (lf 1204357)) (node (lf 26941189349415) (lf 1117005965339394126) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295802005) (lf 846777889042399268) (lf 14295802005) (lf 14295802005)) (lf 114852675792889672658288700)) (node (node (lf 1433743) (lf 756690505747988508) (lf 1433743) (lf 1433743)) (node (lf 12416639145) (lf 1004417076045676564) (lf 12416639145) (lf 12416639145)) (node (lf 1135028616763703452) (lf 8560136028093227171896) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3178789)) (node (node (lf 101165137297544) (lf 819747497601056808) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564847) (lf 107764958855228) (lf 1564847) (lf 1564847)) (lf 108807751456828358694338600) (lf 3318163)) (node (node (lf 10773348921001831055364) (lf 8855392014166615818286) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315529741) (lf 747672308155727880) (lf 7315529741) (lf 7315529741)) (lf 16577880243) (lf 1134996726765027356))) (node (node (node (lf 2483200005) (lf 113262784528456) (lf 2483200005) (lf 2483200005)) (node (lf 1369155863667154984) (lf 122604673597448) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1761493) (lf 828753594659766310) (lf 1761493) (lf 1761493)) (lf 2105583)) (node (node (lf 3422724115) (lf 7600896313666168111132) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 120959097602084) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 990899682778251324) (lf 942183) (lf 942183)) (lf 3211569)) (node (node (lf 33537319477269) (lf 8043645199630836695080) (lf 33537319477269) (lf 33537319477269)) (node (lf 680003) (lf 14966882412) (lf 680003) (lf 680003)) (lf 7181262891) (lf 3408241)) (node (node (lf 1384489) (lf 8855392018564662329398) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 882808890184925192) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980549845) (lf 963862690173468712))) (node (node (node (lf 11208417415) (lf 1135020368882270286) (lf 11208417415) (lf 11208417415)) (node (lf 16443220147) (lf 1098983321566609416) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956933029675210) (lf 891820489767960618) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067521)) (node (node (lf 1243039678052057092) (lf 1134992876326420508) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9224227824150619963546) (lf 945860936248999974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 990906280384888912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729)) (node (node (lf 990878240020267148) (lf 9298086847040151207976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821732469624815622) (lf 1044957722653294666) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194319) (lf 3539321)) (node (node (lf 57727112224777) (lf 927847081589669952) (lf 57727112224777) (lf 57727112224777)) (node (lf 63228026216531) (lf 107761535156236) (lf 63228026216531) (lf 63228026216531)) (lf 2039929) (lf 107214061240366))) (node (node (node (lf 9597722763) (lf 131954482479200) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 1004413776973873164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 114362363281456) (lf 53332555767837) (lf 53332555767837)) (lf 3219847)) (node (node (lf 1237139) (lf 9298239962830412316700) (lf 1237139) (lf 1237139)) (node (lf 12953559197) (lf 14966882352) (lf 12953559197) (lf 12953559197)) (lf 16040927463) (lf 3457359)) (node (node (lf 1826967) (lf 9298275998224501112872) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 127558314983528) (lf 58829979639883) (lf 58829979639883)) (lf 132507192074449) (lf 783715955829489692)) (node (node (lf 10994736881380318601250) (lf 9298122889031309770816) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 51132995624981) (lf 990899680093896724) (lf 51132995624981) (lf 51132995624981)) (lf 8389615707) (lf 963877534855512118)))) (node (node (node (node (lf 1597575) (lf 105564055601216) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169870) (lf 1135023662652194900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470204565) (lf 1044936275599491108) (lf 134704470204565) (lf 134704470204565)) (lf 139104664395965)) (node (node (lf 13892706439) (lf 6862972507520915324956) (lf 13892706439) (lf 13892706439)) (node (lf 12416639145) (lf 105014500835364) (lf 12416639145) (lf 12416639145)) (node (lf 778327) (lf 945863686236028984) (lf 778327) (lf 778327)) (lf 3309861)) (node (node (lf 6107389979) (lf 7084387486198430908456) (lf 6107389979) (lf 6107389979)) (node (lf 70922862534705) (lf 122608835657798) (lf 70922862534705) (lf 70922862534705)) (lf 136905372803301) (lf 3473761)) (node (node (lf 30239724216359) (lf 1135002771931267118) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 747672312182259720) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 819747502097350696))) (node (node (node (lf 10000375941) (lf 119859854393416) (lf 10000375941) (lf 10000375941)) (node (lf 11289920813158002606098) (lf 105012487651336) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 1044926379994775590) (lf 1794139) (lf 1794139)) (lf 2056431)) (node (node (lf 10403094675) (lf 9150422815860589019164) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 14966161444) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 9003056046445689634876) (lf 1990885) (lf 1990885)) (lf 3359031)) (node (node (lf 51131384569869) (lf 9298023796645367906344) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 1004413780866187334) (lf 1728707) (lf 1728707)) (lf 16846250155) (lf 3506545)) (node (node (lf 57727112241189) (lf 1116992771199860790) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965263) (lf 936856483760046088) (lf 7583965263) (lf 7583965263)) (lf 8121147507) (lf 92369916264488))) (node (node (node (lf 1122313) (lf 1080980471888609364) (lf 1122313) (lf 1122313)) (node (lf 16443220117) (lf 105012755988492) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956382669815962) (lf 8560226092389193351210) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8657969249)) (node (node (lf 1220755) (lf 9298086840443081441308) (lf 1220755) (lf 1220755)) (node (lf 68723570860061) (lf 1098983323579875366) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 1044950575425060946) (lf 7047258149) (lf 7047258149)) (lf 3162439)) (node (node (lf 270363) (lf 8855392010868080934952) (lf 270363) (lf 270363)) (node (lf 1035941177349128326) (lf 1004423677142073424) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040911055) (lf 3391869)) (node (node (lf 57728185999369) (lf 1116998268757803072) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953392339) (lf 990899679557025804) (lf 120410953392339) (lf 120410953392339)) (lf 13872528070710259417144) (lf 981891932828155950))) (node (node (node (lf 11476787339) (lf 1117024662070427760) (lf 11476787339) (lf 11476787339)) (node (lf 7010591510958326464662) (lf 122604942622732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 13154222128) (lf 8389369941) (lf 8389369941)) (lf 3211529)) (node (node (lf 12282159251) (lf 7084333443002902364200) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472861) (lf 107764958773298) (lf 139101174472861) (lf 139101174472861)) (lf 16040911047) (lf 3342675)) (node (node (lf 4362346525) (lf 7822257252446690033710) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 5460866824533992112136) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 140753663541456) (lf 878304192388087836)) (node (node (lf 11745452171) (lf 9150666030031676768320) (lf 11745452171) (lf 11745452171)) (node (lf 1531274456545771540) (lf 828753594659684388) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 16980599019) (lf 1080971125167358006)))) (node (node (node (node (lf 1597587) (lf 963877535526600768) (lf 1597587) (lf 1597587)) (node (lf 1071961176664260774) (lf 1135026961187078234) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12617996332616565440534) (lf 108864805060644) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1153060609606779068)) (node (node (lf 14026924169) (lf 8855220867485170778140) (lf 14026924169) (lf 14026924169)) (node (lf 16711688377) (lf 14965669924) (lf 16711688377) (lf 16711688377)) (node (lf 1827023) (lf 1098986073566904376) (lf 1827023) (lf 1827023)) (lf 3227943)) (node (node (lf 14698127515) (lf 837761896110571560) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268019740704) (lf 122609506746448) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1117024664621465828) (lf 3162467)) (node (node (lf 96218610196615) (lf 864791190456238134) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300615) (lf 107761266720776) (lf 114912858300615) (lf 114912858300615)) (lf 13724936101522781798484) (lf 864783498371137576))) (node (node (node (lf 1105927) (lf 136352529055816) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 891817738707189768) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357895706) (lf 8560118003799113007142) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023647)) (node (node (lf 14161207443) (lf 7896071240443822080028) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 860285396503117862) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 990900782826750022) (lf 1990887) (lf 1990887)) (lf 3506491)) (node (node (lf 85837127663781805736280076) (lf 92365419773992) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026937276495052932) (lf 1004423676470984774) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13429788193594314408036) (lf 3309941)) (node (node (lf 31338833174537) (lf 7822284280641524072506) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510223433) (lf 107761267212296) (lf 6510223433) (lf 6510223433)) (lf 16712130803) (lf 1116985077504344104))) (node (node (node (lf 9740205152082650513412) (lf 117660831187030) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134152768077972) (lf 860280996711710732) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725987057755) (lf 936849882931986480) (lf 68725987057755) (lf 68725987057755)) (lf 17249050865)) (node (node (lf 14295474325) (lf 9150539909450900865052) (lf 14295474325) (lf 14295474325)) (node (lf 12953559227) (lf 1004411579963850794) (lf 12953559227) (lf 12953559227)) (node (lf 16443580645) (lf 1098999268511744092) (lf 16443580645) (lf 16443580645)) (lf 3490121)) (node (node (lf 188431) (lf 8855401018067335692328) (lf 188431) (lf 188431)) (node (lf 44535120453641) (lf 1044950575089516626) (lf 44535120453641) (lf 44535120453641)) (lf 1974385) (lf 3359103)) (node (node (lf 128104447402121) (lf 8855365002464456196160) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605092909203) (lf 846758097833033748) (lf 133605092909203) (lf 133605092909203)) (lf 16712114409) (lf 1116999921649516590))) (node (node (node (lf 13624500363) (lf 6715371533333206204444) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 860280997248581652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766869) (lf 990902974870536240) (lf 139103053766869) (lf 139103053766869)) (lf 3293461)) (node (node (lf 14429905047) (lf 783718700582027304) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 909832140035276850) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 3424599)) (node (node (lf 319523) (lf 7822284274044454305838) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 747672307484622856) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7852679219) (lf 107212853280796)) (node (node (lf 8633913991695749628042) (lf 1080977167783411784) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443416787) (lf 91266713174052) (lf 16443416787) (lf 16443416787)) (lf 16846315707) (lf 878307492936286266))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963877535123947578) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12617859212) (lf 136347495694408) (lf 12617859212) (lf 12617859212)) (node (lf 16443482325) (lf 114354578391076) (lf 16443482325) (lf 16443482325)) (lf 68727732084845)) (node (node (lf 5301985295) (lf 7822176177757792567324) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023593) (lf 1004411578487455764) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510666338460) (lf 936856486578618418) (lf 121510666338460) (lf 121510666338460)) (lf 3522845)) (node (node (lf 1220745) (lf 7600878305864728363048) (lf 1220745) (lf 1220745)) (node (lf 1581247) (lf 107764488331320) (lf 1581247) (lf 1581247)) (lf 66527500509225) (lf 3440987)) (node (node (lf 1466531) (lf 95663954657326) (lf 1466531) (lf 1466531)) (node (lf 6241738765) (lf 990866690986508296) (lf 6241738765) (lf 6241738765)) (lf 16846332147) (lf 107212853477404))) (node (node (node (lf 2483101701) (lf 1116999922857476160) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446959) (lf 860264503768612872) (lf 62126769446959) (lf 62126769446959)) (node (lf 16577650887) (lf 13154222116) (lf 16577650887) (lf 16577650887)) (lf 115457138689183988937637950)) (node (node (lf 13959790728) (lf 819740900531290140) (lf 13959790728) (lf 13959790728)) (node (lf 136902151184553) (lf 122608834625572) (lf 136902151184553) (lf 136902151184553)) (node (lf 12987084341976450596896) (lf 891820490975920188) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3440943)) (node (node (lf 14698373275) (lf 7600923341861002149928) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 127556503724136) (lf 1597507) (lf 1597507)) (lf 1925227) (lf 3244397)) (node (node (lf 8486285992611741450374) (lf 1135007169977581622) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8191291231262545068174) (lf 882806691161636872) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712114405) (lf 927848736896958504))) (node (node (node (lf 13355786375) (lf 113262784675918) (lf 13355786375) (lf 13355786375)) (node (lf 12416606357) (lf 1004423672310235144) (lf 12416606357) (lf 12416606357)) (node (lf 120410684874907) (lf 8560226090190170095654) (lf 120410684874907) (lf 120410684874907)) (lf 8658067577)) (node (node (lf 1220629) (lf 954848888547246108) (lf 1220629) (lf 1220629)) (node (lf 138001260044443) (lf 122608701194278) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 990902981850005578) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 121508719730837) (lf 927833888658145320) (lf 121508719730837) (lf 121508719730837)) (node (lf 56630687899719) (lf 1004417079669555274) (lf 56630687899719) (lf 56630687899719)) (lf 7449731119) (lf 3449251)) (node (node (lf 57727649128485) (lf 1116994970223116346) (lf 57727649128485) (lf 57727649128485)) (node (lf 16107839694) (lf 666609713886167052) (lf 16107839694) (lf 16107839694)) (lf 16577781943) (lf 837765199141748782))) (node (node (node (lf 5033271307) (lf 1080983770423492698) (lf 5033271307) (lf 5033271307)) (node (lf 30239992635415) (lf 891817738975625228) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869853) (lf 103361341259824) (lf 6241869853) (lf 6241869853)) (lf 1157563659344281792)) (node (node (lf 1237015) (lf 1116978477548699676) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 1098983323848310826) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 8117504252211544850506) (lf 7047274567) (lf 7047274567)) (lf 3359055)) (node (node (lf 1826971) (lf 1116985074618466344) (lf 1826971) (lf 1826971)) (node (lf 1477237857751474184) (lf 1044957723861254236) (lf 1477237857751474184) (lf 1477237857751474184)) (lf 111225898279995991999184976) (lf 3506559)) (node (node (lf 1044936279962468488) (lf 9150539929242110165056) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206034056095482002) (lf 891820488291565588) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712016057) (lf 107214598111286)))) (node (node (node (node (lf 1138823) (lf 1116999922454822970) (lf 1138823) (lf 1138823)) (node (lf 61026184060971) (lf 981901273442500692) (lf 61026184060971) (lf 61026184060971)) (node (lf 16443416725) (lf 107764488011812) (lf 16443416725) (lf 16443416725)) (lf 114852675792889672121417788)) (node (node (lf 1695887) (lf 8855193845887406506012) (lf 1695887) (lf 1695887)) (node (lf 1515703) (lf 1004423673115541524) (lf 1515703) (lf 1515703)) (node (lf 138553297895580) (lf 891820490707484728) (lf 138553297895580) (lf 138553297895580)) (lf 3195173)) (node (node (lf 1269787) (lf 8855256902879259574312) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 122608701374524) (lf 1581121) (lf 1581121)) (lf 136905372803303) (lf 3375457)) (node (node (lf 10773348921001831055364) (lf 9298113871936450363438) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315628045) (lf 6789149491433807593480) (lf 7315628045) (lf 7315628045)) (lf 16846315731) (lf 1135014318951071772))) (node (node (node (lf 9463472261) (lf 116559171977288) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 860278797419986952) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 891803990382477350) (lf 2040023) (lf 2040023)) (lf 2105567)) (node (node (lf 5570207763) (lf 7822257242551085383708) (lf 5570207763) (lf 5570207763)) (node (lf 67624059232299) (lf 122610311200804) (lf 67624059232299) (lf 67624059232299)) (node (lf 106994141370981130044981282) (lf 1044942878306795580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244337)) (node (node (lf 33537050976269) (lf 864783493874843688) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 134153573490804) (lf 1614019) (lf 1614019)) (lf 16040943819) (lf 3441009)) (node (node (lf 26940786663461) (lf 9150539923744552026166) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 8560136001704948105224) (lf 1712209) (lf 1712209)) (lf 16443547861) (lf 963877533915988008))) (node (node (node (lf 13355901063) (lf 963886881576763476) (lf 13355901063) (lf 13355901063)) (node (lf 16443138197) (lf 1099000913752653832) (lf 16443138197) (lf 16443138197)) (node (lf 8191345281055680184474) (lf 936856486041747498) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658034801)) (node (node (lf 10182981046450943836164) (lf 7822347314543632957468) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548349) (lf 1004418176765280294) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1044949475913433168) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 990895282651873428) (lf 7896161319033439420456) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 118211393151111) (lf 111063493083210) (lf 118211393151111) (lf 118211393151111)) (lf 16175194287) (lf 3187075)) (node (node (lf 31339370061833) (lf 954868679756546112) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438002440724053245970) (lf 882806691430072332) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 66528306077753) (lf 927848737299611694))) (node (node (node (lf 10403029131) (lf 136347495694403) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407757334) (lf 1004423672578670604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389402717) (lf 115461874925616) (lf 8389402717) (lf 8389402717)) (lf 3285391)) (node (node (lf 1237127) (lf 9298275991627431346204) (lf 1237127) (lf 1237127)) (node (lf 16980123837) (lf 122608834625584) (lf 16980123837) (lf 16980123837)) (lf 16577798375) (lf 3490127)) (node (node (lf 1564815) (lf 7822239238048180518958) (lf 1564815) (lf 1564815)) (node (lf 58829979607051) (lf 1099005865245966440) (lf 58829979607051) (lf 58829979607051)) (lf 141303419314385) (lf 878297595318222876)) (node (node (lf 10994736874783047434250) (lf 1080969471202164800) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135158293) (lf 1044942875622440980) (lf 64327135158293) (lf 64327135158293)) (lf 8389615675) (lf 981891933365026870)))) (node (node (node (node (lf 1204363) (lf 107215269199936) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 9150666041026793046100) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9003002017000365523092) (lf 101162317971492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153060609606975708)) (node (node (lf 13892968591) (lf 7084333436405832597532) (lf 13892968591) (lf 13892968591)) (node (lf 16711622839) (lf 122606686879780) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 990899682509815864) (lf 778319) (lf 778319)) (lf 3326245)) (node (node (lf 10537361555) (lf 837761894499958824) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241712) (lf 111063829307466) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 132506789388457) (lf 3490145)) (node (node (lf 88859811120685952419553314) (lf 837769592691966006) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100948774286038799349235726) (lf 882798994580127752) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68727597867093) (lf 878301994170105896))) (node (node (node (lf 13221601413) (lf 10939531336) (lf 13221601413) (lf 13221601413)) (node (lf 11289920815357025861650) (lf 860285394489851912) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 882806693174902822) (lf 51133398278219) (lf 51133398278219)) (lf 2056415)) (node (node (lf 12013707411) (lf 864776895194464284) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 134153237332004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 909835989533933638) (lf 1876163) (lf 1876163)) (lf 3424567)) (node (node (lf 85835946946058649289785356) (lf 927833887450136616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125358554259650) (lf 1004417079401119814) (lf 125358554259650) (lf 125358554259650)) (lf 15772246187) (lf 3539313)) (node (node (lf 31339370061863) (lf 1135007169977778230) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412361) (lf 945863683014803464) (lf 53331750412361) (lf 53331750412361)) (lf 8121147479) (lf 107213658783784))) (node (node (node (lf 1188972292462395396) (lf 1117009268907638868) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 103366442500244) (lf 122604942032908) (lf 103366442500244) (lf 103366442500244)) (node (lf 1810525) (lf 1044928579286925354) (lf 1810525) (lf 1810525)) (lf 8657969217)) (node (node (lf 14295408787) (lf 8043735265026314502172) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311901) (lf 1099000915765919782) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 1098993770953605202) (lf 7852630117) (lf 7852630117)) (lf 3375433)) (node (node (lf 270359) (lf 9150539916047970631720) (lf 270359) (lf 270359)) (node (lf 1035945575395639430) (lf 1044949475577888848) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911023) (lf 3416479)) (node (node (lf 89464347826477860678582280) (lf 1135012667535720512) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 133605361361107) (lf 1044942875085570060) (lf 133605361361107) (lf 133605361361107)) (lf 136905775554793) (lf 95668451147822))) (node (node (node (lf 13624270987) (lf 1135039060579942512) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 105013292859412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 134153572876336) (lf 6241820701) (lf 6241820701)) (lf 3293449)) (node (node (lf 14429642899) (lf 783718698971414568) (lf 14429642899) (lf 14429642899)) (node (lf 1548445) (lf 122608701292594) (lf 1548445) (lf 1548445)) (lf 16040911015) (lf 3424597)) (node (node (lf 6509830173) (lf 8855274920576303972398) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 630578717038575624) (lf 981897982089117834) (lf 981897982089117834)) (lf 140753663492304) (lf 864780749122306076)) (node (node (lf 15772016811) (lf 9298239982621621616704) (lf 15772016811) (lf 15772016811)) (node (lf 1531287651155091476) (lf 936839987327189028) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 16980599003) (lf 1116999922186387510)))) (node (node (node (node (lf 7158066364012550996100) (lf 981891934036115520) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 1117024657037197408) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 111063828348964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1139548161054572732)) (node (node (lf 14026907785) (lf 9150368772665060474908) (lf 14026907785) (lf 14026907785)) (node (lf 1515689) (lf 122607894986788) (lf 1515689) (lf 1515689)) (node (lf 12987084341976450695248) (lf 8560181064089500958776) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3424553)) (node (node (lf 12550627475) (lf 8855274917277769089064) (lf 12550627475) (lf 12550627475)) (node (lf 106115624304824) (lf 115461875818578) (lf 106115624304824) (lf 106115624304824)) (lf 1080992019110461608) (lf 3342691)) (node (node (lf 100616656707719) (lf 9298023804341949300790) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967755) (lf 891787497708060680) (lf 131405666967755) (lf 131405666967755)) (lf 16712114419) (lf 878307491728326696))) (node (node (node (lf 2617319431) (lf 138551552344136) (lf 2617319431) (lf 2617319431)) (node (lf 12550824083) (lf 1004411577682149384) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439179) (lf 828753598149492774) (lf 121510733439179) (lf 121510733439179)) (lf 1958111)) (node (node (lf 12013756563) (lf 864776896805077020) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 1004400584578973734) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 1044943978355294278) (lf 1892547) (lf 1892547)) (lf 3522875)) (node (node (lf 85837127663780156267462668) (lf 1080956277062434856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026937276495052932) (lf 1044943978019749958) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1957999) (lf 3252619)) (node (node (lf 57728185999399) (lf 864793389479493690) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965257) (lf 1098986070345678856) (lf 7583965257) (lf 7583965257)) (lf 16712130791) (lf 1116999921246863400))) (node (node (node (lf 1122439) (lf 1080981571400237142) (lf 1122439) (lf 1122439)) (node (lf 134153036513428) (lf 860285394758287372) (lf 134153036513428) (lf 134153036513428)) (node (lf 53332555816989) (lf 1044936275599491120) (lf 53332555816989) (lf 53332555816989)) (lf 17249050817)) (node (node (lf 1220741) (lf 9298113862040845713436) (lf 1220741) (lf 1220741)) (node (lf 1548475) (lf 909832139498405930) (lf 1548475) (lf 1548475)) (node (lf 15638241477) (lf 127556503044200) (lf 15638241477) (lf 15638241477)) (lf 3260747)) (node (node (lf 86441664369572614215221262) (lf 9298122875837170237480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259986953) (lf 1044957723190165586) (lf 57729259986953) (lf 57729259986953)) (lf 62129856913457) (lf 3383707)) (node (node (lf 128105521160329) (lf 9150512907644345892928) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929206034056162730178) (lf 107762072027156) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 136905641238713) (lf 1135002774548742190))) (node (node (node (lf 1155085) (lf 6862945485923151052828) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 1004403881905946644) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 1044949469739221040) (lf 121510733455517) (lf 121510733455517)) (lf 3375389)) (node (node (lf 1237141) (lf 9150368779262130241576) (lf 1237141) (lf 1237141)) (node (lf 532543) (lf 945860937054306354) (lf 532543) (lf 532543)) (lf 1908841) (lf 3473751)) (node (node (lf 352291) (lf 864786792409727022) (lf 352291) (lf 352291)) (node (lf 6241787979) (lf 74770012209160) (lf 6241787979) (lf 6241787979)) (lf 7986896947) (lf 927848736091652124)) (node (node (lf 12684976269) (lf 1080980466318344264) (lf 12684976269) (lf 12684976269)) (node (lf 14295916693) (lf 101158828245028) (lf 14295916693) (lf 14295916693)) (lf 16846250203) (lf 102265520717882))))))
set_option maxRecDepth 524288 in
private def p22201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8a345c75f0d1519ce3af86728e071d7c38146f98ebe1be2373c75f0dcd1aee3af86ba8d6b1d7c35a47298e521cea360c7290d811abe39f86ae8d731d4435c46ad8ea21ab2257c74f095d19a63a786688de31d3c37846278eca189a3aec7610c4d1c7e3b386268e3b1d8c313468b8eba189a257c71d095d1a2638f84ae82bf1a2c0af46738d12057a003c673000d19c633880068cd319a400342bb86020aea159c30105650ade18082b685730c0415c441b892a106a20fc495083d107624a841c884312542104397892e0e5a1cdc49707350f4619683d089471244251449f8922127a250c491094136a60bc8da8867b0cbc19e4d6b860e35aa6bac1831ae90cfe197833e9afb06146be4d6d861235b26a3c4fd1a8d34a632c8d289a8b0ccc6a24d498b263522699c3331a65064626c81909b67011c68b4d3d866634f2683c30d1a0d36ae01b8cf899fb137c67e4cf1890233c2359c0390d650876186821c875b12741d6444d8932113219cc32f06710cde197833686fb0ccc1be437786660dda1bac33306e90e9e24e83a6874b12741d243ab893a0eaa13bc30b04ed09ee185827a84fb0c2c13e43df866a0f7a0d4c183035106960c181a48357060c0d543e7866a0f9a1f0c33507c1068e0c181a286af0cc41ab442b893610aa13ac30b04e909e618582788487061c12141fd830a07f21aac33106a90d46198835086a70cc41a9437986660de21bdc33306f50f9619a83e486430c1c190445589321152228c49908a1113e24c844e88a71264229435986620d626bdc2971b5535ce19a8d728997132c6bd4d0f8616343a67fc03719fd105601c84149b63029402481a6843f068c0d484f7043d1a7e3a3869e8e031c6438046b78e8e1ada6d7c54f0ae10b260f982c886b3014427e83588123024c048801e9b5b12fc00a81a69b570c2c2e080f104f136a624886590945369e1688da29b4b17dc240861a87c70cd41f14da388da36026d0c30d011a341a6cfc3ef19a533561f78cd49b3b049404481728df7194424a843b07961c0c382875f0eae1c3c37d84a302ae107a09dc65108da36340bb871b02761a1e36986869b0305e46c0443b822a17c41e5843a9b3730845ed83ed1845129e24884a6867b00cc19e4d99893610ca6cbc4f30a4136562a585490999364e18580f104e936460bb846d0922194425185d11b1f1c4c3a2c7470e893636248817708da128a6c5c08502a5362631586330c2d0f8e2c983e29b0f35fc3c54d858cba18621f1c0c307c5360e23b846911cd36062488659094634bc18d4d7f904e0b444074d7d866614dc2664d7b897e00540d442cb86120b2a6bcc16102191a8e36286a29aef05b40864d75808a06a26b9c49909360f7a6b8c4fb09ee190a11ac181046935be19a80b907c535b62fc82ca9ad7197c1904d69866a0f8a391c7230cef1c3433b4d6781e209ea6b2c33109e20d526b1c18309e606926b0c30705de0c82166c3090599357e18485f90599155e04280a284430c34110431f860e0c7a2a9c5570aa613325eacbd517b20e145e84d5d870e336a693c0af005a0fbc68587178bb6033233ec70d0cf91a0632c82d102ea0454180870f0e221c5c3af87570e321aec34086cf1a4e04ec675822f018e09fc12d4cef89fa33ba6adc65f0c39356604680a29aaf0bd46aac65f0645354e32683189aa317cc32d86429a9f0cc424e849b06b1353603581ee8d631d3c3584d4b9a96136c26c8ce29a97309c26b8c289a93030c1f3426d860609b2694c2ff1a51351e1388cee9a8b01cc1bb46a58ebe1a926a1c491094a04e46a0c7110beb1d5c34045f38bea17cc2664d3f811a02920d3c183034d34f6039837899df060c6774d3799a234dc6614d3b8a660de41ba80190bf61332192c307064934e6089843c9a6f0e245e94d358a8608942b543a9893a025c1d44d3380e60dea698c49102f234a42528d2f8d9e34b638c87169a570c0c1408d2982f20c72693c5f1022a0ada692c3090c021524321418f89aa063a691c18d00b6348634786758ea219d268fc54f0ae93476020805c9a3717e43214d19839a063268bc4b709620d5268ac60907e21672689c3e9019906460bd802b032134460bd81908e4f1cfc393460b8c161672687c5c901fa09e219dc01b00160cea686c3ef015e033a685c4db032119ee06785db8d261ca433d45d78bae176c3214d098a9a15d2683c54f044134162ec85e30c8515de1998d048ae715cc31685769a0b14dc03e83788b0f13342ad85870c8502ce05a80b302e50ea62ac83a89a070c3410f4621893a15641d6461f8c3e18a43104d0181e20a3c08646d5893a0ea2335c66b0da91b9639986e4882b0cbc20a46a18e9e1a82390c38518e11bce07981728cdf19bc379434b89ce0d2a336c66d0e411ace197840d06711a6e34d87510d651056270841499ff0cbc26f833a882b105419e421b861a086a67ec40d19f70cbc19e46998e9e1a6267cc32f067533de07b80fb003d33d607c80f5003d33ce07780ed003d0c8e183832299e317dc08e845099df01440d4431b85fe0c6a676c62f0c5a0cc419983ac978b0ccc1978ca9071232c25bcc183002a12fc0d5418d82f606324fdc3bf07820ed44fd4b77809201340b9433f806e0cfa5bacb7716ea008c0138bc496eb2ddc5bc802b16e92dde0128029005a2dda675c1790631) (ReplayFast.packedGroup 6 0x2bfa528c4051559289e184830d03fa29c45338a2714aa29441af804106f2063c1ca868d0cd60d2a52ec68d1cd129065448b3315be29045548afd065205fc0328041015a2b247344a5194e229445338a5f14d6289c52a8a5d06520604056804100d6063c564c6710d292b1631c816507f610142284abd86160c3455dc4fd00a206aa53cc02d1cfd29661f48cfa945f2b1451786b314f128be74a83e914b22b541f78ac5159a3a4c346866b1a622b4c74084b5067238940068a2f159235a254ac43f1a65296674a83e9157a2a540168e9b15a22b14270833d15761a5433e80c9026236ac52c4e9b9d022af454a802d1d261a5433e80c9025616ac74a83e9091d3a6602383569d032b147408e949d2f138419b4e95957a2a5401687171d272a540168d11099e2b147398abb945e2a5455d8e689d231c5c6884e8d89c23a322ccc6930e521662747c16b02193a36208833e957b02bc0568acd1d122af2698c3e91a622b12745c02d01993a26184830b1d0f030c2c982429d0b137c7394cfd807233f2741c3c501493a061f483369cff03342ed818e959310642118ac906be139c020834c9cfb138419e4e7b805a39e606685db031939de270840b067939d639486929ce700cc67c4abb838a2aea738c4df067939be185830d1cdb01140d14767878a1d9a735c3010bde1a2a1eec4bd06aa0f7210ec185030608721eec3dd08550aee40188450be2045415d4e0d8cca0a922c8c5911c19183e2f7860e9cd300b40c44e6789c236aa732c5b70ba1383e0438e0e9cc718ac31d85709a4f192c6934e618112022c00f4e5f8232045c72ec06100be007a2e3c5c704f9339e22d836b0766339a178c2f10645319e2dd80eb04dd0a9e1538e52983711cc09e4bb198362ec40e28c669cb70a6c7234e598d2e1a22313c7310c4d395e0e48c0a9cab0a74729c66306492ea65d48e53182a071462f4e5383a607345ff4ba997322ea40e38b809ca30bac7054e4f817a007a726ccf5003e08ec13c4e4b847e0b2a724c1770226117c6ddcdbb0945391e175831e9c8b14044b24e4381fa10aa720c5b70ba538fe5ea8751198d02f606080bd02e5238e237847108b6238a71ec3ad078d3556237847108d2237a177c2ef1aa9385608d82e1029536f62ac8097075509b6075826c9abf0ba470a452582f236f2291c52309621492070c11b1abd035e06b80e1003d38c62ac8e309c7717b43074e3988de11ec4734e3781ea09d271ac6ed0e29349e2518d270c1934ae3258d2a9c670cd4199844e9c63025c1104e2f8236053a136c5bb04d937ee6fd86ea9c5b04840b94e2b82c6114a714c19b043a086c31d816904f5350e04b8d429c4f058c0524e2580660ce2711c08901453886382871086370c6c70fc13d1c3b1a143674e1b8cba347a069c0d30295357e0f98d5e9c3307ac700c1111c01385e08b8119003d380616a8e008dd31c143744e158236357a709c62b0c661872708c36b1c1f151c1cc4e0d8b1a190a705c665064508562a382149c1319b434742cd82360b32703c11105a204f2702c6d906c9380e239864b09490b360f98dd90c6a0b32700c5ef057137fe0bc8659094d1bce24d86f29bfb1b6c38a40d981b2034c00f4dfb8dfa10826fcc037067137de0888df5827a17d438884a09be7018c6f08df182d204326f7c5f106d610f26f6c087073537ae3018454854b0a941924de98106020400f43d588aa114c1ea848e9bcf0d0c6f2c5bb1bc703ac2104de180c602826efc0f104f1377604580a49bb702346ecc1f31a05375e6da85689b9714ec324847b022617b41b5860f1b9610f26eac1fd0409155e04685569ba701140d34d2b9a5612926e8c4f3034d373e08e84529b9b13f41ab4dcb8dba1d6a6cecd9d0ad13726093860308a5371e0bb84a49b8305d46e04dc59b7a370e3678d2d094d370632b831a9b7f02346814dbd8cb20c6a6ddcd41027935360468d4c9b7334bc2524db789ba14826dac6d10e6d36766ae84a69acf0d0c1b24d5d9a5a1cd26a9c08d03e635362a78d029a8715646814d3b8a8e085a69cc07f040934c626f83369a57183c693c73b0e2107060e08c0a9a2b1b3c6968da88d471a8c3444d0b8d161c3a675c0c70219057e0af871e8ecf15341d547338bda1cca35fc6bf0e351d9630684d70c1d1a0622f8680843f060c10f46fb8b6e1bea3b1c30b1acd1d860bb8d428ebf135c68a475785fe34c2164c30905911d5624c8d9c8877124c21d4751871235723a7c2ff1aa51d1e0bd8d268e7f14b46a64733892634e21a5c32906951c660168d0a831f05ec0c7470d8cb234aa385c3331a7508ce0c08232831305ec0c4431d85fe0c7210ac305042907b60bf81ec83e305fc0f841ef82fe07ba1b8c32b06e1129624884a4869b0ca41a6426f860609ba0cbc17d032d06660be8198842f0c1410b426b860609aa134c30304d10ad618082b484330c1410c418b82f6062a11bc181046d1b4e17f8cea86330bfc18c431785fe0c5a1e7c32d079d0f4e19683d2887b124c21e4399892e0e62368c6d30da11afe36986be8d571b4c355415f8e32057a342c7190d091bbe38c86ee8dbb1c6438546c58e321b72003c6c5000d1a5e36286968ce31c3433847318e661cc2376c7330dd91b6e39986da8def1d1c37b46fd8e8e1bf236cc7470db11cee3ab87548e0b1d5c38246e38eae)) (q (ReplayFast.packedGroup 6 0x126c24e869894cf12642424a5f8932127403e853706f9296e30a8488949b1814245400b893212142438b6d0c6e18bc594800b169a0e2453981491d1a1862005c499093a0ddc1ba800b096633ea525c7450ba91a7624d84990d3908560438214946728942524a2f893212741ba83770966002c67c8b28944b35742b5498f86a60d444bac009096233e205cc0b907cd1b0624d84990d8116262c48d7292df052c24346c181720f8234ec3351a911a6e534835914b51a66023835285530aa4192467b80a23732305cd8f0ba517961718d6c8b07197468d4581852a09ea26fc1d309bd15fe2c08585056d12ae33d8190887f17dc22643df8a6e0dea1a5c20504120b7c0fe431b85ca082217ec5e50c850b6608181728563121408e848e846f047422a4231839a0d2a0c7c1cd031d06662e68432832f182c097873d0cfa34320c4c2710351057e2d58618825b172472140cf89563442034c19904561abc34e400380060fa4550871700422bd45318a8100d2099458280cf02be00b438b812d15e9057e26d8236819f2a0401680cf14663442067cb0d15ea2a04056802d07d21a5433e80cf02662c8c203825e80d3008453380ad005a08cc5978069161a062405683e90d1a1a54358867d046a033c2c28133163e10045914069805a02b4010823102bd000e5508717004201a457a8a63150207fc01680ad15b2000c0cb8a4b02bd08ce26d857d031a08d4358868c832f299c010415f82be1a340c684ab095208d434d819682bf1a643588a5e80072a840af8a630e2e2bd40108265160a08cc001823784a62cba001c02103fe2b640be83ef07e22c7c591871916562bac346852b035e1a8434c873f03de2c5c0018a95087e066426183df09d6108c58942338042298c118c1ff1499057e53182370e2e2bd40108a630466099458281ff15b202b4167817d06120c34183897512fa094c1188b2f05ee0be438c8b2b1132263c34681750c121ac40af423783fe2b645258020846707fc56c802106160c34525896e83e305d418d41ed821609720afc235046e0994158813d1c3a1d3a096c0ad1d2101a65868a6315421c5c540802d15ea2894010825704be04b459584d91a221a3434a86930d221a3c35086b10cfa1c9c336806915b2295425984c315d616c40d785cd0bbe2c9c2748a2e80d31b040568021055a14ac034823303da065453b412d950218142d585a5165600b451284d91a221a3434986910d421ac4360872700d22b6452a852709762bac29e85610aba14745934069815a008417e82ad0a5607b40f8823705b20b6c119853d04260844034857f0b06195c096826702bd29de184830701920b5c14f891494d71b443a64a5f832e12b411a471795421c5c519c4d916551c5e5198e890042298c58f8a81005a297c38b818d14cf06bc575471787de02bc38b4a5f805a00845978249049a2c1458681b1031a1a5434886770d5e297c51c809f15d62c6c1888b2b0ac608b252fc03f00ad182e1f7857b0c1529761268202946728cc261824b14c6080c52ac309061a1d7a528c5cf0b35293656c8a4b841a2baa285c05b0e46142a517c5610a111066273850a804328bc010841906160c3427981ab007a358c0d681dd154228e40138a370311292626181fc948b0be430c4a3d831a28de34a867700ad10660108419164e13545504419804210645174a3386120c2c4d7c0b70485162e14089ae8833106455e8b13164e2a8459584e70b1628e41af81cd004e28cc0c6458b957a2c4c2738e6f03b206b45758b050ac2173c0c58e090a11106620c858a94671a3c336850b0ac22baa2c5c30906160c345978af50b16090c1268017002206ac25d8a2983fa080a20cc419164d1d7e03881fc88330c2c186841915421d7c5978a39165639bc02281ad15d606ac2b084b1097612f40c586910d1e1c9c33685090b9a28a41f4840f150200b40194a29965616c43028a290a7a14ac56c4a2986120c340fe82f900e208223afcabd06160c3427284e70356011451e4419883207345504419957a2c4c550835f004e1062335c53700fa07f226fc5610a150d2e013818e804328bc55e8021099e137c270830d061612c40d281ad0356011418484b3001e07f425a8011048628a401e8009067219ac1a58b41080a2b1459d837b070a2cca335cab116de0fec2068b5d0e8e2a421a5c309061a07f41a58a9915ce2b942068405004e28cc53e8ae1031e39d43af434b89ce0ca40bf834b156e2acc519840d0a5612bc53b8a3714a10d2e0bf835f09ce0ca4013834b16062dcc1fd852b16c206342c28e58869705fc27383291466063c346866b095e0d2c296852b072a0de45a74a378e721d7a519c57d0af60fec57f4a29949a292c51e8a49145628cc51b852b0652139c0bd857d144f12bc346818a869b003467d4021945e0cdc0108cf8806702b473f402187d22af4184830b061a0024005800d004200e40198037034606ac0d684bb097a13942798243144e0d3459f8a85154a2be426a80ad031a1a5433e80cf0262101459d434d869a2a445148a77148313541af84198082348a1a6c3090616090c1f4834d145628dc05681890d2a19f40678131080a29121a6c3090616090c18681fd158a0dec520838700ce29441a6835f080a2d921a6c17b00820ca4184830b048629743358669069a02bc056841907ce) (q (ReplayFast.packedGroup 6 0x29cc55c423386be076626a818f839a347433a868f1a31033606683e9018e29cc082c10516d60fbc5ad410587e20fb45b140cd87d2126c24c8071869a0f82019c14b0c321222018c0310936127454b4031819a041455980330e7a00c45188027039a135427f8a2f14a601c41f78e78819b00c4518802709aa3464019873d020a2acc0188a31004e13fc34a867d03b210340668a528303009c26a84df0e4a1a5c0c7410580661cf40188a31039a135402e84ff0466051c52981810d360cb4518802702f618bc24d8499093a103c0848a93064a07a44948951128a253c0c68255079a1a3408284af0622149c1b6837d15e108ce063823307d229cc0ec4233806228c40e6807114f100ce24d8499066a3524254823300660fa41f08d7314fa0762019c031146207340138032846713fc1ff8a5283b3126c24e8abc8303126c24e818106b22c5427f81470d36294c1f486c10e7a127424d818106b2105455983eb167a2a4458a418189fe294c1f48a2f09fe051c34d8ac707d2138419f4071815e02b4038873d0b2612a2082c49b093a1392064c5db1d1500c65348aa714d200c458881050962032434d802f19f22c52018ca69006213fc1298a511629032608284bd09fe13540a38071005a04bc6888695017319f406440718936126405480af07ce1cf2018c105097e2acc0388a69006101c624d84990af615f439e8d49095100c6553817b1596011455984d3020a130425f84bd0976017427f81d90302051c52984ad0d3600c405c837d0e7a2cd419684af0a5a2b74038801f016e16242544181954e2acc26980c7005a042c54985cf0396063412e86930d3a1ca40c0873c83b3134c34681d9005a06340e5810b1525076639c84d3020a12c427f8a5300622c540858a930b9e29642cd4105886e2a9c08284a903b22a4c0e584d502f61a7439e832d086e017427f823315ba2c54195869b15522cd42968a51156615ec513432b886e2c5408284a903b22a4c0e584d50d3a1cf427f802b031a1a4c3948a5114222acc1f485cf082508ce27f8233020e294a119c43714be2cd458a810509521a7439e81d9152610dc27f823314a215ec559423383961354016818d0d1a05ec34e873d065a0174294418187de166a082c4371596011402e863f02e205b431e8181045e041413c81a9035606b45538d0309aa297c59a832b04662acc201802d031a1a34533873d0b0a14a22c4c1810b11100e55384d5035a060402e84ff14a6100c39e85850b13297c59a832b03161a34294c4af0a522d0a119c4ff0b2a097412c80c7028e07fc34d4105886e2b2c5478aa7020a02b41318acb09aa00b457781c7031a08cc346869515661ac433e8a7b0b0a1cf4689858889d325941db8948895b071c577410589fe041452941d9886e0762254c49b093a12b202ec4e709d213fc02e810b146228fc27384e90bc22acc56484a9093612640128a8d1a321a5433e80cd15021cf2066c0af07de03322f0cac900ba102c2f04a7b84c609c457d80ad046928fe0848a5283b32b2c0ec8045031113965888359158512b657d8359157d017625684e500b91cf624d849d159e0d6459c405d8e7a017427f824f14a51cf627f873d14a6038c517473d895a13960638d76895b017434e84e714d22ce40838a7b09ca28fc05784e9152613fc066867d0e7a12b45598ac914a3102c50844ad895212b45284a118c5e18f473e8a1089cb139c27483e907de2b2473e8ab280bb017453d84e5147f00b454644e580ba29ec0b6863d04f2139c27484e50c5e13fc6bb8a6915962bec6ba81ad151a00cc1f48d990bd239f4564405d82da18f413c84e909ce2a4c25484e509fe2a340e581071462009c0c686950cee28fc565805d06c22a2202ec05d007a07a40d44a3f893612741a84a318936127451f835914612a265448b369527126c24e8b0b06b22b0234dc49b093a1a6a547c1d91ae92a3624d849d1559100e20186c095171054529ca93028e294c24c849d15160e045448a8c86fb126424e807306f92a2e6a28a8a950f10242434a6787fa1622200c4010b1101a61068068882715ec2cd4147828e297c69c4147950e2a3c2048413028e18dc3178a670c322a6459641478932051a209c4090712104c5174a5b878e2c720a3c147090d104e52d841315322c6252dc1470932104c52d4aad89d2139c54bca9706b22a9a54ac1790cb2345418e44118932104454a8a98951f2a2c1c48a92950f2ab45474a7b8936127427484e714f60d64543498f893612744c74a8187f62a02556cab1155a10345174ac98936127427484e7157b2b1c1ac8b14956f071c5764ab38936127456b8359168902e624d8499017128be317863d145d2ac65478415155b2c941c38b1894e739f45394a8f951e0e1c5454aa9893212746a24aa58ba21c763a2871c95333a340b38499082a25ba54ac61509092a462028148951318fc317849d0ae20f1a542c375096639ca526cd8f0ba916762ce812b1499002e0058b2887ff0ffc3604437808e353a005ca89001610da0a4c6370c5e1264242848702921862517c109142317a46cc443795122a145af8a7716e22db45178b4d0c6e18bc24c8b670c2e0fac21b860914212a265178b4d16da10141c28b66950b0fec24c849b15030f846b98a7d896a0d3253bc4e108160cf420a8a739aee17862f08d9894d3) (ReplayFast.packedGroup 6 0x145c0c180a502c605a402580f708652d9e42383b110712d165b380a502d20a7c5a24b758b7229aa5b6c6410c7e18ec029842b066a393a39ecde101162db439e8b0316dd2c4e25f8b1296df190431a863f0c5a2dba5afc6410c6a18fc3168b5e96e714bc1bc4b71811e0f1a5b7c1e903ca0a545af4b6d814e2d9e2b68aee81ef18ec07b4b6580de01b40b94a9782160c92025c04b06a910862db8343152e10825b1c50712612d8604783a301492d7e6b881aa96bb11b43ab4b3f99e62cfc00f4b4f811a28ba585c16104f127364e689db0762274207bc42b066a03da567c9cd104103de2a686410c7e18ec6ca8cf701ee2c2a3aac4910eaa0f82563c473158e19b2526c4710ec11bbe56785b714991b3e37786ce96870edc1a18b43094d2d36276851e968b038c0864b439c6a37b25a0c01306a92b0604383b715812cfe06a810c9677060c0f04b3989fe2ada11ec28f047929ae0ba82d70e9e29ac57e4705892e166c2f88704966f0ecc2ed4b3582d20292599c16901452ca60d581e0964706ac0f34b1f81e610ca589c4c50ab52c4608d82e104720b2a3aec183030e09da3a9ce6b0bde0b543a9860c8e0b1c143ae4b0b9cc205ca581c4ed0a390df62aa837c95ff09041654afd8c8e165c2e943938ac20e4a3bbc0eb0eed2bee08d85e487af0f5c22642998532358257cc28f1bbd08f611e8dde95e306140c1821a895b12b40e78ba895cf192c5734aef853e07a2574c2d30bde165c3064ae788de127a374c59b0dd2176a572c45502c210aa570c087158303ac56049cd87660ef44e6443b876610ea15ac5ef05692b7e1d983bd126d2b061a185bb15812b761fc845495af071c0d78b9295a72b4c61581af188d2b566e98db08d5b1ab43474ad3838e06ec5fb4ad183a606e40e28bfa890312046e74acf8ca2129a566c46f0bde349a07ec0fd04f92b2e22a83f9091d2b261768e0a883f03ac20f4ac79a82128a561c64b08d6128a560cdfb07352afe230836b198d2af623982d70ead2ae608585e88d6b0ee432785010ace1ad46b34ab785061ce20f1c19b051a078a559cc25156307145dd4aad8cb236e42844aab868616dc2104a9f8caa129a54cc655093d19f6327867c952f05741cd4a93878e103a548c35f18392a3e07d81aa88330edc391405b8082016c20c4a8d8772276a33ac2c502e516be32a8675094d138e2d784e2951702fc0b94a8989c2158c624820d18ad2a0625c84b7046929f6093811f07c929060138a408d8b03f413d46b58d8a1cd2137c6b504dd05560ba82d70e9d050605e83e4827f04fc0aa814082bf18d4316815e94f711cc2c28d41028129e652880510ab210524d6ca1713ca0a0c4d64a7392620a0c4874a6783a206dc5fd4a5b809a06a252cc1cf036e2df2529c725184d294602881a6949f2df40dd8b88949727741db89ee89d313a449f4a43809e10a41ab4a318ac23342517c3c70149289e70286ea9423108437c86d6929337f425348298e821d3435a86d104de055c18c48118632292c36547fb82f21cfa3c6c1770e7d1dde1a184208e4705e4391473d8e7a1dce0b480a08ecf0d7c66047579b5234bc28447238cb2370c284405b8e46016a3aac5f11a151cfe52684a68b03066c2c0473d896612c4320839f01420f9c046855a8e7316e42ea472598460e1460f4719848e052a369c0471ac91b062ac83c68d37363c253467d8ace17543a2872e8437023410d46758e2a1cc42b344d7983e0e245e4439f82c60282138c39f1a79062625a84b104e206240088242895f0b3c2574403804e100a255c02b095508ce22c8232832f135c0cb466d82ee306a1f0c17707c11786016818c8b070c242c145db810e3842166c2e50599166e08a8dee8823199419240f981f210422c4ce8d15211606078858081c30b9c070458582ee380a294c17f0e7d14360bd87188a13196436944ef811e1d9a272c49919e112be7058085095d138662a820d188d137e0b180a2895f12bc26f881105a21e3226fc2d305ae1dca257c7fb10520b543bb44ad9752070c0e88b88895313b427786428877129471a839a886f12fc25b851c87bb013c1a940f7802203dc1ee441589ea0d52209c04b02e510460cf827a83ab073c0ea8e56881f1044209835f081d104e2088bb506b62eea208cbb3081e0d8465c440f999e0d841ae8cbe880706cc51e43ff804206cc0d78a3487cf1274047817287c3117c25143cd995a0e14654437d8aa213321b6c6590ead0d662a0839a869b01ec221837a867f1d5472e832b893238b211accf3021908ce21d8e21094106660ba8e06831f194472041818afa08d20a4c6f1079d01760a4805d165903360578e7a80bb052401880cd1546135402e8071005a299c59080af1cf1017602e84ff14a6041c51d835f03022bb20a4c40b0292031c539414989fe2a2a082c94512a60eec4aa40cd820a03340638149156e2a8a066c4ff14a604240664149881629ca082c1cb03aa2a8c73b8a2c819b2ba40e38a9e80e3033401684d500e200c40828a3b06be063a082c3e9019a00b426a80710062126c0858b09039606340cc868f0cda135402e849d0a1a14241ad855d14b503365518071806201c41f484b51ae6138408281491c4a08ca038c3e9067a0fa4018849b0932033419f8071046708cc52183ef0822293a119c0c716ea0fa41198aab07de)))) (q (q (ReplayFast.packedGroup 6 0x24123ffc7ff125d15a648188f1044e243a18ec5690639205640a893083932e5460b81c917152e565d581c903622e525d5cbab036630fa0e4c1c9037a2ff25cec9f1050a26725c6c92f121a0a0c4b34b3582f205dc4404a178a0e141450b4ad79a5a2a622b4cdb50ad1222e22c888a95a306141014a4f95a22b5c5274b0b91f224a41138954959b07245c64059804e01646908d108aa72bc42a9479f8f7e1e5c141879e9397135426c8cde91db13dc0d343ef993a0fbc64a45a196f62efc1f78bb6838307045d185a116fd070647681c117e523b60e681b318691b065d181cb16fd185e63b83ef18dd16860e681b51719057e6108bdb07de30a20a0c1e50282057c276863505f231246c285878b4a14822adcc6d173a0d74634415f828213b40f28c490a3d05060a085490ae609c404d86350c5a0be40428d850c3a057c2d685a5161505060a0855b03ca0bbc3608c490ef60f1c2aa85868283156c6a7809b0c2e0bbc31a862d05f2312404286190b4216b42d28141078d156e7138d49010202145b9855b15e22b322adc9cb1a92156c589808118920be459a8e270c8218d431f862d0b0e23b46b88a7b1bd135262ac8555162635224e5c33109ea357420a80131892272c2c34d5d89ea0cc42ac8d499892161a30bcd490c6a18b46a786171a81353e1d183c69a93352431a862d0c2f399c6fc84050c2d27be238891f82ee37d241bc0f1021920be4f7822512fd205648f82d1111d1ffe4b2822711f91dee3bd87ff104a08943e547ff8452088c3ed477b8f761e4c113879e8283190431d8433163e1bcc19a8141024e0df43ff882f106e20546d3877a96172c2c2434d4998da31cc1b08b9c880700fc2014d41973a31cc1af8c68997f23dc4928227127d2c7e21980f30855057e2a68331082a004c31a862d0c32057c2d08d9496172c7c2194a7394e625aa3d4c7a90f6a1e743b48da70f3127f62a88d33168927e61d989fc8e7b1ed41e187b88b27061c65f42a584921862061c59301850796152854f0a9218b431a82f9183602041018619030a07f439e8b0b16f2018c040854f03c20794124856d1c4e27e2522c80f10161f8c141836c854b18d43168a4500c60a942ac8b4e854b018c1524d3185a2202a635c38118d534be6368d1518e529162d28a449a4705dc6fb4d1d82ea315258fc6410de62b962208ae4953f2c7c0864a8d99260d6e1ad8c8e944b2a7c2808a2493f727ec50241418c8218fc0a04a4b94960f0c5464d1b8686316a18ec657063934662dc826a8ad3195c2b44d1586b631a2689cdc31a51343632a8d9c9a1705e467dc6591b8933e6316863b139316942f4441b8b6e106a458c9c905a60b5c45849c993920b444744cf783e60b9c1014b939726090a65cc24304bd2f560f982df04052dbe1e38556959b0be431a862d0c3218744e585ad066a32e250cc6e30e21272e17c85538c6a18b430c8c490b42154a35fc5850d7e3802477ce391b06286245ac12115991a6e34d82d305ae22d234dc8ef05a2272a298c6510d36063a03ac6410c7e14c40fe8b6f00ea05ca235c59708d6349a3a8cbd51c7e1d441c78cc896170a345854cf18d763862674c53b0c1d338e3af82029793194c5e4470588c21c12660c179094d32fe5c9801e99731154243473d8c6a1cf46248d948ddf194437740c381860f92656c0db0219315e17b80db04c1181e34586070ba12db60cc8e1d16d92c2e31a863b05be08e458582ca98ab16e4141881098930be40af47fb8ca61fea3c6c651076e1e322c3c6410c6a18fc316863b05f2080c30c81850b420df4298858698570d3c02940d385ee034a5b3cb6707660ef44164ae58c6a18ec5724219810e086260dc2f904112f2632389f2976b030c096471982361c641654b938c8218fc05d8a8a96fb0bdc1044b6f80f223aa4a4c94906c903de03180f68ab71304263855a96db194c18c4b1386622c4a5b0c8bf137e0b544f948ab85a622aa5afc53b19d12b36566845496270ccc5898b45811e0e9a581c6510ca627ba408c65310212b3622983d9091d29ee045805293f318d40ff82cb11d526ce0268b5e91db18d41018e4b11d503e607c8e4c91d714c40fe48e5968a22fa152c6350c5a0be4152820302be18640c28b030b422dbc00a837c91b7021405048b389ea0d42152c2f9054a14c4101473d85f216846c245af830a0812152c55b172613dc0f240f796fa03dc39e80810106021403f862d054a190431a863f0a7e18ec19c8aef09fe2c0c21b8b93096612d425c84dd19e6023c1f38b61086602945b6810f08560ebc0ed80bd021a37a41f280c7033e049c22081fd0c2e080c16785af13f223ac0ba81370bea1c444598227153e264a459ca1f14f6288a2d7cbb51166089c46d889b114205e429d85ae91b7194c0ba81370d0617d43a28711156e2a7c4b848b39366239447688db116605e42cb8acc9367194c0ba81370d0617d43a28711156e129c4d94bb5976a193c5e48a4d117623142348bfb8b2e33725e4c9f313c62eee2cb853b19c52ed646089ef13ee2ece0bb8a7a91d7227c11388ea968b2d144724b938c8218d431f862d09522c0c259855a96fb03dc39e808101060a7c5be8aee9713043c3b04b7d9606038c54049f993ea27e44f888c30caa11bc3b04b45844e226a07bc73d168a0a7c040854d0a96020c0f481e10ada) (q (ReplayFast.packedGroup 6 0x14045b144e781e2296a07ec5c901f9008e01184e6948f12f425a851c828b110c0a284869483066c1104a398bba185a515c5c1197d25ce1e088b091e311ec376867f19e2080a39fc2d11b811bb608882d502790a76331829c872711a425187130e221b64371839306cd1af60e68a408cdb12f425a852085e70bcc705443d9c02044435f86bd075e1a14051807f0cd90f662c8824287330dac2f881150b3610f438481590dda0e62090c12107b2113a366c2bf0485189632786cb0d9a1d1439886250ba91c5e11485be8d63008451581b915351a8622d836b087b1294710843c8d2b17f457f467785e635aa324c64919d119c60d881b317310fbe5668c2c855b0fbc5f040c3818604b2137ccdf071a333a132c63b11da09ea12ac4c1097214720f7c4bb0966147207ac30b01ea2a2c0efc5c104f1060670b814a80af36542b8400595d600840ef8181147206e433b80570006080c128800483bf19dc38b8af515d6015c1378ad91656008418486410c620c2c1868b270ae215844bb8973055a09945868b0504a2000a0c0c671000a077c34a400596562a8426c8057040619dc001871715ea2b642958aeb04de0084582826503161a3412a86a10d622cbc0f7800503011a5602b82030cee000c38b8af515d609bc010830b061a23c41328251160919de02b8d388ce32bac01081af1541015e02b8a63061a0c243358b1707122caa02bcb2b061a0c243358b1715d6008455081af09b2062c34a867707022c6c04f8a39007e009c02b432982de028c03f8107000509be010820d15b106362ee8db68267151c57041318ca2141c14281950e721cfc3a0815704dd01c60988bc702662f2a015caaf00e200ac5548b49093a2da41c083c716a901c66d28b2519fe00ae5928b5b148e00ac7428af280572d6c5238499093a2c940158a85169100ae5ad8a47164a00ac26d8e7716d500ae537806716b6291c5928a69167a0ca4015817b031a1a546dc8b010ce2010c6da83e900e239c40054db99d0a051a6dacb011cf536c62ee8b1e96b701540b880a0960302bc0568b0095e7002c0e38af296032c0434e8b5a9b4b18fc31785708a530f042944d9d8cca15c26c7ca51012e13f20a8c08502a1360e0bb8dba9ae713c41a84125824a35ca039c02f00e501de03b83789aef0bdc0a7475985061d643a28afc94d70a0c5354603824e180c1654d738242007a6b6c3a5074e18ec6b0c169085535760b184549a9f17dc22a4d49874a0e9c31a8e2a9a77049c6f54aad811e1b522fdc5fb0bfe13321d5c08f0755178603d837a80e701cc00f41cb83961782294c655094905fe0bf852887bf05e4556407d80fa0f7a683c0f3067e0292629c3c5011a341c27ec05109f9313628a850f09992dde5bb81aa972f3134629835f172d2a465c28a91184913f627e83548b8712ec25985208b1f170c321858f085530861f58c209a6f13cc0d44d1f8cc2347a690c0871a75344e0308083132116fe32b81790786344a2dec5bf0b7a133267cc2cf04c1335632d85a51b493326151829f0a4532fe14b8762853b0a741904ca58a3607a2312c6250ad5269617a8e0a83e3088c16b81f0836b06d44d281cb037e2fca61ec9551271305e27c864297bb0d4402948b38cf608842ac88b2843b35043d04091843a007c048804504412d866708cd517dd2d060d781c31879054e06d8152962713045a041b598be06d45ff446388c62fea4aac9570a02255201cc039067128ce31a86290ae1289632783c3144927de2d282f90c3d254632985f382f2344a285c6350c5215d2068c5150a1e17ca02ec05d0015032e32b8dd7062d000606880010195139e020856109a2074c273835f0a1522c632a8177146521ee43d888f044e220243fc2d310fd04d6158814b091d04c6098813517b9222e48b888305a224923ffc881126a0b5448a452d8a5a256422e89508b5722c45b045538caa192c4fb452d88da222a276c52d0ffd05060a08c1a83cb33cc19f41418282027c04081e505f213b461f8099182e018402f81070aa62c4c2c982568aa7305c0f282f909da18b431a86190b5a33e431d85ab0aa5326e06d8e5f029531265468c98986b06dc0e88c46979323fc1138932832f00a40cb46fb88b21bea581c651179129e63278b028533197c14c45c58a8e37b211ec5c5047912062fb84808d8b17243624a5189fa2942138c52f04e116ae19a858786622c7a276c6350c5a13b430c85ab0b0d269661a81b11815243e4878999934a0a14143899889ef13dc53c49a5934a0a044ea41b5836a30b21c1cd3707060e341c08bd09877328461c81b518212f3e64d8c93071a2f3a609cc3b194a06d46094c3f813e15ca60bc10b02812ff604f820897b3217c43383cb10a90e0e5ec838319912e7649f83c112792b4e5698b9c97bf02fc0944989808e10524bcccbf12f2262411189d292f30894114897897b70efc4b24a0b877e0ef41d88a0a91db01144764a0f88ce11c45074bab80f6111c09446178c2e2f7a4c6c223045226325cecc0718fe06d461841418282306a5cac2f91b0924261418908863b05d418e491b8226044448d4a4f973a26d614082871369265e0bb88c293230234050455385f2154a417c4f703491a8e45382d1132d14b6417822304522642294c52d0d4614a20e0ca4f03812e2e48082d110f9243e49289410506) (ReplayFast.packedGroup 6 0x11f422a881b06ce20941e3836300fe0e0a1b3c11d0ef211c40bb8cf70ffa135c40c83b309421c3c381859b103e10fc23e881b05f205042fb8499061a19746d78d850c8613fc2ca85d70b66364441343638aba19541e38e2718da01541c9411d9cb6023416687fd06660474240881f09ae2064042837b08ae166c38386d9132201542ab83af102e0f1c32e8daf09fe0d9a08ece5b1056396c04682cd0ffa02144c880550aae0ebc26b8819061a208440b846f15ce1c4c38786d90e06166c40f8499023a05cc1b1834301e6207236ac2ed05360c7a310c491092e211a307c333066a200469d88348ad31fcc096885c8acb194424f454d8a9a21c432a88748a9b193c328886c85eb0bd46b5445f90da117c433452d8ee204b43c1443f86660cd421f44f981ca105a270c2d50c1d135e2ac83310666025c1d6446b82a6135c270846301b605440b184e908d51386270842f029d13a619883330a9a0eb20a7c4c9096e16c41988335025a007406d814f023632e2270c65d0c3a18d430f8e130ae20cc419a8db0874b15341d244d782a61e1c197833106660cd4277877f08d232f4663834306d61e0c3c2842f089a12263198b1e88d70cbc19a846b0912211442184610796334a244c32f06660d0c55f885a88d70cbc1988335197a32ec1f68be688c70474719441588ea1184435415382a61e021cec24304b1054e042815286f70cbc199875086cb025c31043598472077a1aac7eb025a213a183c4b1097a143c02b42fd8e1e1aec15a429389ae309a139cd8f1a0501ce33282930649011e169846a802f005c023833104e638c404b8d43030619ec677807305f909ce00b804709fa023413942fd861a0184379810b00f227946ef42739c621054110415984a60822098c17304e60b1c17e81de823308143358750820b2af444140d9878a15ca039c4f90b923a6200bc01714622a82036c5b90261005e0828017073a027c1d7808f13122b64518856900aa0d040398e5b12f224c44b58a6309da29e406c836500da2cd436d88fb02321c54379849f16960e1c53840d98caa14044a440739cb6005c04f83af13122b642b4804700aa0d04198897912d610ec53184ed14f225241b28b350db6397c06c814d0e2a115c24f406d8b6e298c4a4836502ae284200bc105011e262456c8061146215a40238331014601cc1ab84bb098213d403686d5002e03b40ac8979060e0cfc6994159898212ec04780a306f60794183802114aa23d44b58a63041a2b8a039c0f3020a023c051898915b228c42b48a5114d2011c198835502b212cc25c8359060e2d9419f8a970c5a01ca1acc0a312f223d44b58de914c613845ab875f023e1bca1aac35512f20efc4984355973a023c18386f3021e03cc0518b6500fe018439e833f1c2e007c08f810b085a2a5c18f86450c5a197c16786d50cd61224231835906a9122644789651c92258a231c3c3151223f20acce5b02b10d664aa8501111e25942368d8286ab259c4b6889102ee2b1a0acc98915b228c42b4897912d6298c7398cce820b262456c8a310ad2294402a8341020a02740ac8e5b144d056672d846312f2141c3c88c47036e042c650410593122b642b48055068204141aa8e5b12f21e442318a7915e6141c0ac83650dae1b9c1ac89810b8a27721acc22506b225ea231c9f5044a260a1aace5b09d904160238355097a12c434c80f31626262456c8061146215a402a83410662289c18386f3067e385c083810b084610b419e8a970c8a197c2d88489020a13a44b3896112d2118c4a944e98a5a292a082c4e9020a15945b04a4b893e1c3c3738af5055a2d8466e85cf11fe17144a54a2792f224c447a896b124e298c1dc8a270b8926260238aeb078a0d5425d869901e62c4c6d98e73013e02744c4806114620cc42b886310cba292c3794aeb946215ca56ccad914622bac4c4857095eb25142e288f895d70c3c02a834109da0c3c4bc83bd02f21964575496b979225aa579c50712912b6602a83410c8a2b6418784ed12f20ef40bc8aea91af116c238846911ad2bae25387130db20d8a56cca31187e2b645898ae1811e0f140514ad9946230fc32e863100c2011c1988573013a0f1434c83551b6639cc07986f30976292e19f8e1706ea122c3a841e580c20792518c5690662148c27886d30b86262474c8521011e2a141e284b90aea18c44c58d071a65262e04780a28ad3292c2b446ff88e605dc69545699542262c51883af14a201541a08a2b1caa15a44bc842f11f616ec6f186ff0db60d8a161c535058607f2550ca511537042c533ca9b14ce2a824c5ca31078a262a525c4f1085e3a62518c98b011e011c198842f02020d5c05184b10976130427a80171b5637a436a837b000a0caa4c5c42f0d3126262a689888f2313b44bc83b714960f0c4c5822309d110ee3dc8791044e1e7200cc0870a8e10ea00bc02f002e006403647b18f4a339c3d849e5817e007a33ac22711fd09ce139867493970e0460f407386f61b52036c0470662007c039806c89a3272c61384d1184925764ae856514612576667856319bd23ee4ae88fb044e24aa367c6cf02a909be1378bd6931b26344be822513c92b3645a848a955f0bb418f4077811e01da036c06d0da92a8654d8bf50376305254dc1c716812a2e0468220950b023c2a683c50da929be32e8dae94c7))) (q (ReplayFast.packedGroup 6 0x1e2c296842d0f06192c071850707a2099c190872f0e8a39942ea8595050a1dc4145825a87a3141c0bc82870e2e1bbc3c483af076e0e243bf43218ed60474133876f05361254208878885bb0f4416e429d907a0a7443a850509290b760738473085a0b7441e88610f7e0c8442584d70fba0dbc1118d80864311cc325817709461c3c37387130db20edc1a185c50fba047455e8d8103a2073c2b342dd885a039c07182dd08e6192c0bb84a30e221cec38786e70e261bf436c83210f5e1e8c1b7830f157a36043cf827f01e2043402a85690f4e0edc21085670c46173c30645698662135c277877a8acf0edc6b34321865e038c19a8417056e122c0718335066634ec12dc4c9003a04741338dad05360bac190825b0c561d8c1214495878634d216ec4730c9605dc25187130e8a0ccc19a8595080e349c2f585ef0bda1134307885b10d21ecc2838e64856f0a1c55e40e785ba1e1c216885d10e6038c15b80e707a30b5c1b742b79072125443882e10c8e0f4425b84bf0f6e148428382b710da0f3c2b380550ad2211c1dc8d670d6a1b5c36d87490c0d15a619784d70fb208946394567879e141c170832f0662103c1d78d010fe60a1429d867c856f20e41978331056e103c1d78333150a340442387f3099604cc6d087d8856f20e43db850706620ccc0858a85108e0d0c64f82870822099a073c83905ba1e1c43880e301ce159c70682b704cd159e43882dd1072039c14f878701c6005425f8437056e0474031883716450ade0ba8c55056d039e216885d01c6140443683bf108e0d0c07384e9865e0cc416f8ca681cf21cc323878710160b541df8621108e0a7c08885ef065e0cc41a180e70b9e323a1dfc33109dd0b7643988710c8e038c197833508fe219424985ed077e105c16e842d0b2a202c42e8839022a159c43685690a0e1edc706826705a6039c42384e902c635da073c56710da3834133829f10160b8407385d305060ade3f980631a01039e17083d10e961d0438086bb0d162aac3bb82b70a8e039c3f9822f0fb2066c13a456990e6191c43284930bda159c43682dd10160b842e887430e761d2c36e887310ca17b43e5859b0c1a211c16784e902c605422b3c2e107a20f3c2808aa4877f21cc23f88650bda124c170864707a215a443683cf0a761a2c41c872b0a020efc2b345698e7a0b844398647066610b4203885d107215a43f287b70a0e17543a5874d0e021b443a7815715562a1442347e5853e315a3a7c12b0e9e0dc6169808506e115a613f8c5688ff11fc23142e186620cd42db85b90ad10b761708e2e85170b74145823904b51cce19883350fd204b442146f58b720e4a378c331066a1f1409687d28a5b0cc419a85b70b7214b2166c2cd101d1b8642d812d0fdd1b7e6ab82668d2f0cc419983af07762d1441646898fb2089c436466f9a621e1a286c33106660f1c1e9c08f07590f4617f8305023a1f621e7c5410a86211c26b87d886e31e1c18dc31b10150dbe72d8266853b0474133829d0fb90d261b58732868b059c32142778b8209da0bdc2810f89033e1678778800f05ec1a483450686001c33486f50d1a033a1a4c17b06e20dbc37086df06921a5c33780cf819e0f4a1b7c0070dc20dc21a3c57b09b605ec016850d015e1a3434b86f1079e0f441a383490d120dbc33447cb90e6119443247919caa099a3bcc311063e099a39ecac904cd1c1e198833309ae13bc04787cd10760eb411282270f46099c15380f68dff192c5634663859e0c44133866306411bae3d783430f4d18462a185411096135c3ee45d78a761f0a2abc4ff0ae110f614a819b03c10e4e3fc812d10c506d653381b486c70c0c18287c484cf20841c9877902ee099c1d78363105604743e58331066611c4250870f0dce155c40f85db087a20622abc3631056047400d84c506660cd469d84e183fa0be4101439386620e4c40c833306c620ac21ec08f02820eb21c9c33306c620ac240881f04ce0ebc08e87cb072a13843fe85f905d2046c21e83c70906176c0428d8510361bac37b839289c304743e5833306c620ac240881f04ce0ebc41084a588b61ba221ec2e902360542133c81710420d8c415832f06620ccc5a28819076e099c3bc8481103e0e6e1b58cc284cf208440b833106662d1440c83b7023a1f2c043854709220d8c41583050992007400a832f097e0cd40bb847109421c3c373839b0bb60d0c40f881d1a760e940968243021e06ac3f286731886099c64343b59ac20eb21d2c333066a353a1c9c3e908ae0ccc19a85950c2218541fb8455018e25ba1c4c33106660e921b1c3630ef22df41b180850ef10d8e198838906c613bc4124389904205dc325847b023a1f2c199833510322b3c252870f0e221b9c2fa873b0bb6383c40f8d3b0ffa1bb41c484e086c720840bb864b08f604ac302832f06660cd429d85290e221cec27087fd1a76122c66d411d89ae04741b18e5b10321de44158393104a10f42ab87fd0bde14ec1da86ff1041155e21e8363023a396c4158393104a135c40c877906660cd469d8dcb103d10f608e83631cb620ac3bc82d517aa1ff21c9c11d06c6396c3bc88211a9a07ac41583930d7e354c3fe43939cb6135c567436785aa10f21b1ce5b19ee1ff408e8779104205dc26b8819065e0ccc19a84710766205c250870f0e06166c40f843f0bee) (q (ReplayFast.packedGroup 6 0xccc19a84550562113214cc2ff060a04743ee41498b662c7a073c8750002215c197887908ea14ec66d40cf8002215c036c32f06662afa000c001031e052425b806d097e21c441e80e70cb2330438986fd02f210b4430832f06620a643df8063019e35043ee851d053a13bc425429980da00044388659107a039c66084b7097e1c5439881ad05da148443a815d8cba055e0a08570829312dc03684bf000221c441e80e70cb2330438a87310e261bf40bc842d10c205243df852105da088c43a8a6f0fb9052603180cf0fba03dc14e82bb1095033e26b843d1096379c3fb406d80da055c0ae842d0002033c14a806301c620da067c833096e12fc3d78521031e052414389510e2e088c42f8a6f0fa501b60ab815d085a20cc0a487ed0b72033c03187af0a0e01b414287d30ff60472067c00102ae057421687ed1066033c0a4c333076e0f0c4218a8510bd033e1978331019e103c1ad84d70fa601b43d781490532099a0a4c4d70fa601b43d7828312a203dc15d40cf89fe033c133828302910d6e2168157108600040ae8651078e078c42d845b093e1c3c37387030bb6166c3e98d53100d0c7e1988333066a18cc31a83b482bb055c216885c82af0cc4199815d075e055a175c3b7078621220aec15d1072057400081e310ca0cbc198833302820aec423834306d632da0c7c2ef04cd0576000865103c60cbc19a85ad031e0bbc071814104ce105c0bc8cc108ae1c4c38786fd0dce0aec18f82eb0efe1df41b58aab068605741cb431f857619442db8835108a0a741a187770faa1fbc0468d011482015457987b285d7044c3288cc10e1e1c0c37387130dfa05e40a082eb0d42166c2ed862308421f346ed880085d7050415d882d02820aec3288cc105f21a0440185f91bb62e543e78849044e14042a188b085770cc419983d2856b19441f04221823a1dba0f1c47d087d063e241832f066a16b427c417f86620cd42db86f482b711fc1e1887682af2d145b340e786620ccc1d783b7168a212a067c4b7097e1484706851c8003039c0ab800105d614940bc864b053e10b4071832f031e05fc0ad82cf04c2101c23781e3019e31c20f1c32f192d05fe26b886110960edc25387130e1e1b6437e86bb1bce078c3fb415b82f20a7c197833102b60a0c62a835b0e45056e325829f08de128c38787130d76056c3f68437033638a415a880682b71bf436c84d70416192c19384a30e1e1c4435d86e70e76078c3f483b706862aac210841b09d205740ad86230a8a1f8c1cb8765057215fc0bf41e389ae0a7c1998335086e16040cd81e3087a38a4319863b1b26088427f805503d608bc0b1856708aa0aea0c7c1790c960a7c41e8833063e128c389870f0e8a1aec24a818f0eae0a0c3f38437033638a440082b59b2607ac11782b4831f0b3c06782610b2a063a292c29f01c6117224ac31f152a360414182d30fce10dc400445d802a12fc0318837165110de16f823904ad0d8e0318aee863f115c22e8473106a118c3be42eb82ae0a7c16ec267063e0bac133428b80c63502000c157053e039c000817902ee099c557878e8003055c14f828b0f1e0004557826680030a2c0ab883f10f20a7c07380e307d20d8c43b84370a020b74000436390f210b443185b701ce055c41f80e306c611fc16e87fa88ff0ebc1db838910990d8e0ab883f085a218c43c829f01ce0cbc198847f0b2a0d8c54683af0a6111fe145878f0fca055a145c157107e10b44318879053e039c071832f06620d8c1458501151a21dc1d78e0d0a62099c2ca8cf90e450d8e0ab80e305bb21e414f8015097e018c68087f90506047413381ab1c1a10dc0f342cd81e2096e031810c82af055c41f815710f210b443180e70ca21f0c071850704b61e3c0bb828b04fe0a1c142811d0ff21f84078883704ca213414ec54716850a2e0bb85b706620ccc3c686ef109a0ebc5a2425b81c610b443185b70f86141c17b8d8b010a101c70a83bd04b60a1c3fd415781ce10b407184b7097e192c145847f053a1efc3d985ed08ba14843d187af0b6e0cc419982dd02ae1c3c24f83af076e2d143d341578f461ebc2db84910df20b343cb80f1051e09943d383b71556055c0ad86a084cb0cc419984d7150a2d14132850c859b1be4198833306060b3216ec491065e0cc4199840f1a020ebc3cb849f06061c4c38786fd059b1a2c3bb853f07a61e9a14ec47f085a038c16e886110d2117441e864b053a099c6d487130e1e1c5438d86d90dce1cc436882ed10ea0b343ab8a9505a6088c190c80f1aa61f72166c33104fe0a043fb883700aa13bc42583b70686159c2e281d10fba149404682d305990bb628283c3045218442b5429d861e0bc41768665053a21d439a83c315ad0b7623f864b092210b425b84bf05ba141c290832104fe0a1c142811d04ce36b4178862b0cca1d8c1b187f50f8a1fb43f784950a8616dc2f68626864304ac21680e307d20cbc19886d504ce0004147814902160ebc207414982f21fec37785b90fd900060bc832f06620cd46248ca317c60ebc05780010ff61bbc33c85b502910b7619082dd02f20f4636a8266864309fc1438285023a099c6d682f10c561d8c3f342dd885a20cc23f864b01c616dc41a845d09461c4c38d87450da21754281883b05ee382c133831905a6021470a88008517039c16e877d0ed6) (ReplayFast.packedGroup 6 0x40238805022621642fc8335066634ec32e811505ce361430e8595090e115c03686530002011c40285f905322c4442987eb1b520a0c305411d828215d208ac00102260bcc42c41138002011c402806d0c8e18140898335066634ec42884650bda124c14c8853090a045415a870f0e221c0c39d83491c76210416782d709ae099c3e883050d16150c7058854822b000402381151009044e19a83331a7621442328605065e14ec42a8853090a1d4408981158f020b940a9411380fe044c6c182cf05ae382c13340478292000418c80470f020cc419a82f702a60d6c2424047822a132425b8001029216c4036832f0b2e11d466e806d022a11d40ad804704ce00040a48485091e04741764047808e0b84323804715d21d643f9415b86620cd409680010865047631482f0808f17bc0bc8046822b05241988335022a04b4431806d0002216408e886b0df621ca0a7c45708c6105208ac14910e60454167814906321e3c036800110b2047443586fb10c612140a7411d82920c643c7800106620ccc19a8489046d04560a487f906321e3c1aa806d02fe0c0408a846310e6115c248865102b621341d9849f0e1e1c6c34586d10a8e04743f0415b82920c643c78333066a08dc000831f086504560a48873029221ac08a84930ff20c643c7835500da05fc00088590602194422c815b0e1e1c6c35d868b0572084c368811d823a0a0c2844213802a12fc3f081ab0426121417b8c4082b7194424f815b107d0d5619983350bd617c411b886a86330dec0a4812b00020d54246836d099212dc2d8806d079a0dec16a806d0c8e0444000885302ee2b1c03f8318879b0cbc5fd437b829200041aa836d060201b40bf886b10e6194415a87550e1e14fc381859b057621321b6c47b08ee21621aac14900020cc419a835a864b0cbc1998321879a32c218cc001029204ac110c48f06f505260368149066a10fc22b822106320c940d683a502c6000425b84bf0662028c1908b1e864b01fc177826702ea0b441438b6c863308840a4843f08ae0e9408782ab00da006c262835500fe0bbc133865302ea0b440cc8d830bea1edc36483250632027c14187f3087a13821aac149074a058c00084b7097e0cc419a80a301422c7c03183218c5618ec29085710a1908860a4843f08ae0e940b1833509ca01b43c386510642127c11087130e8a0d5432e806d0f0e19440008331066a0bbc1338b1f086618ec096857116721dc21aac76b064a039c1e3432580c6389a190c33106660ebc1d983a70efd0886328852d093e1c4c38a87450e6208843c4865d0efa141c2ea827f050e0c9413342218a5a140c2ea8d35050e088214cc06d00020cc419a82988293052419088650002214432e82ef04ce11a46d487130e8a01b4432865100020cc419a8b1f086618ec096857116721fba190c3210292063c22d83331b521c3c381859b150a17c4249865d060201b400088410df61ccc2dc8354864305240008015065e12fc198833510a611840c78321075e13bc423836b0b361ba438487d9000a10cc372808d1b4204b41c886f3035201fc031839e864301b43298389108e0c842a38e1b0fb10bce179826686ab19446d487130e1e1d143458ab70a7e155a14cc5b70b720d5210ac5410a861ccc26b86f08293153400080e7029208541b6811d011a0a64190885110ca219c3c28469076605e408882d11b4e37d4114807f1bc21eca1b6c54d00020db42a0832110a221943ea878505de099c1138da686db21b443387db055f0ecc252421581ce05241b682150a82151c3ed4215892e1534180806d00020c84428886510ce1f5423483b315321c3c69686a507321c7c6ab8267044e36041578214876b089c1418d2887330cc419a85b70b721b821b6c0e716dd0c86190845b07660e62190c30100da0004170870510a50a66311854110da219c0bc83b3022a1a820a4c54d060201b40008841108e212442284910df60f0422c85f10e66127c2dc87131a5a1c7c3a285430f9e04741418ab70abe0db2073c00106620cd4067c2bb0c762c7a036c00106620ccc19a885710e2124414c846900da033c43a854d0c220f0454c870f0e221cec073880f064219240a440e7819e000419983351a760ed424280e6876b0cd41998d3b10d221c406788750782000442b846915321c3c373806d1abe0e5c42585db03e61f721cbc14105750c8643880cf10ea0f04000885708d22a6438786110a9a01b414c849106620ccc19a8321029321e424088690be20524345432180da0b4c1e840cf866201b419a80cf10d20ccc11b863300022c7a067c871066213bc42583b300da000442b8469086a033c24289a504ce36a438786e70e06176c2cd8320819f0cc427780cf109501b6000885706620f4c2438869072e13bc036884a872f1e2c1e9886902260ed41cb887102ee000442b846910ea15341e085291b061c3c373814105de0aec6c3884b0bb6376c3ee43d3876a0e5c3c588710002215c2348333066a34ec1d2810f07a615346c182ef1afd0f4e40783b510e21e2c0bb800110ae11a419884ef10960ecc6fb82cf1c1635fa1dac39700020ccc19a82ef076a121c69d8d8705f22f121dac8710002215c234807f065e0ccc71f439790e21e2c0bb800110ae11a4198833510f2123c56180e70e1e13bc381884b069221a41adc48905db))))) (q (q (q (ReplayFast.packedGroup 6 0x18c13f80010036131409d845d03c203fc5bc81df06b2092c514413b800209fc26b808d014a32941e3404782760004153826704fe018c09e8047194a20ea023c001107205e42188831085e1a5c67d814910660cd41e58047106a369c169877d09ca20fa09ec707000204ec03182a704ce04f441d8227169e1f3209ec27f000204ec0318ca4827704f413f80010f461f9c140813a827b04f400085c106620cd4096827f096e12fc41987a3107235ec5158179045e36b426b8431047220b44188801029e20ec28f82290776039c67d82d3107d053e4008179000235340f5814f107e386c2d28b950bee0ebc1198834829f05e456182d305f904f613f82dc8277394c133412b8cc2146c2f4411586620ccc1d783b907862d1442340e78cb62722070c67107dd033e35c868e817318d430d406d8c96128a023c8330796183a000c00101c20ebc1c48b668003033c000811501ce033c023806d0002132425b832f06660cd405c85b10256121469d88130b2e332a05cc0e101720be40008331066a12246c2412b865e0ccc66340b981ce0cbc1998cc70b2a181407380cf008e01b41978333066a18546628ca902562f4409d85650e261bdc1fb80af025e00a416d80b90d8504ee023800106660cd44058d3b0636121a095c0e7008e01b40008333066a01fc1c886e50e2a15944058d3b010a121a073c0cf0002039c08ac45702fe10fc08a40e7808e0ccc19a80e71a76202c0958335066634ec27283a50bee126407080cf008e1dd417c8d850b2a059432e806d0036131410181fd0a9e36bc32184ff0b663642095c33501ce0004198835a81cf03841df80e6823717e41738d8481cf0384023806d0002039c328849f0e261d1408d88030256121c24286df0bf204ec2ca8b110fd216e414185d2827717e41748d84825701b40678001099212dc197812b0b622fec426412b808e200c070865d0bf20b8c30e411b80da194424f87130e8a1adc070804706d60e64404815b0fde04ac08d8785027617e432e82e30c3616542e982ef0506099a09dc06d0732194424f87130e8a0384067886b14d62bf4133827f0821046e023811b101104ae3f78047101201b41cc8651019e00041978335090e121457d86df045e2adc141826b01b62a542e981bb0b2a1ecc14f82ac8237046c172815081cf21941b5884681c3033c023806d00020cc4199833501c2203469d8867092611842a6886d02762f6409687f5060616e409e83af093e1c3c07384390d1614fc28640e780da033c070854d10da0cd41998047101a34ec000813b17b2219c09e83af08c2127c38886e3066204b43fa80e7065e331c1c8848500fe17e4174812b04ce0a0c38c8c90827b0cbc1988333066a35b442483b3073504ee0708335019e0ccc023880d1a76219c2308001065e334c662848506d60e5c42440e781c221b407083350666011c4068d3b10ce1e24067846100da19446c6870f0dce1c0c09d87db166e039c424413b866a0ccc69d886709ae21241a48cf710ed04ae57d85f90cbe0a9417a411586da11d40a7878e81c3033c02380e10256045409d843f101211840a9411582560384067804700da000426484b70b620454409413b88ae04ac07080cf065e0cd409d8617031e036c09e418f818e01b43278047066a13941d2880b0eea043c0b183c10ec201fc08380a08277115c023800106620cd4309861510160f041918267148a04b4219412b81c201b4000832f06660cd469d812b0276063c10a84871aae2bec1338249042508560c7813b066a0ccc69d80cf00da00041978617090e355c57d8267048e084e1418c58831f04ec19a83331a760004242413b819e054c19a83331a7605fa095c0e10256063c19a83331a76033c0368001022a04ec0a483eb0796054c43587ef090e17e4588418f866a0ccc69d80cf0002132425b85b10bf205241e587ef16221e14243847702a50526197833518dd04ae19a83331a7603840678001066204ac2fc8149025a2c4442d8461090e054e197833302a50526095821501c2033c19783330fde11840a4815399061c8463e414981c201b409e8d5704ce1fcc0bc8a250fcd04f6000848682770cbc63b412b81c2033c0368001099212dc19883350b620e4c08ac5970a763212070c0e1066a16cc000858681c301b432780cf008e0ccc19a80e102a60f0408a8469093e10d469d84e5074a1c4c3888775021e1d142fa8177029209fc0958677027a04ec133807f018e08a46f9879a8293011c036864f0baa1404307412b84fe0c4433b8266822b033c0bf8149019e05fc000812b0229054e4058153031d05fe234846110c905262b1856101c201b43278047000205242ca85d10e960be4696849f101617e40a982671aae121c6ad415399ee1a220a4c0e100020be430f812b890e044e0428b7c81c301b432780cf0002132425b8333066a16c40708d3b082a121408988730782127c3898745022a15842ea827f05be1de41924115865e336a089c59716bd038626484b7000216c403680cf008e0cbc5dd8812819f00044298001008e20140898859022a2154036864f01c21e0419a83331a76214419882b507821c3c373812b0fa2176c0678840825700040238805022633dc42c40e1825603843e8412b85d204ac0a9885308ae0f0424f870f0dce0cd41998d3b10a2176c1cb8840822b) (ReplayFast.packedGroup 6 0x36e0468395002a15740238001096e0cbc25f8331078e029403182a30a3e31243d14071802a011c2df86970291006e00d80150d2e20e200dc115002b04ac00082a1002a018c0f44015800204ac1508047065e146c2ee883b193a005400d8be1065e00041508047066a32541998c910662323c1938347181d006e000812b0a36005442a886d0542011c197840901ca325c3c4845f08e6078c43b4015865e000409582a1008e0cd464a8331191e177464e8b0700e2146c3fa83031076005400d84c5097e0ccc1f482ad07d610bc08380db10be2f644368ba70f1203ac1a18d3b06ba05dc424880d0942135c088870f0fb606ac0fe8673186e084462541319bb2058c164412b80e2054c0958131002a12fc0d484b70a3e2a6c0388153025604c400a84bf035212dc28f81c0826300043308015097e06a419884ef1b4204c413382230f9a1f143e787d902f219641db84a70e261bf42178de70fa504c61548000825705440a9812b002a01c425f81a90262055c00a84bf03520cc42778da102b61fcc0bd87e882b705fc0ca815a82ff1f643e7817b876e05220adc17b02b61f620bdc047065e0cc40a48d290d961a7c68a81d682b7011c00088471a421a9c35b8c67085e21720abc3310fce13bc6d0882d0f9a021c2a38195042e1a94363870d107104c6133813100010546000883b0f2221b4198833302a205220a9c01500e212fc0d487bb0f2e36843c987a3066213bc3d38547000210bc3d78ac10f6d04ae00a8071097e06a40008331085e04ac3dd87a30f2e1ebc3db84ef1b421e9c3c9814f8a8e2b020a4c047023504ae038812b05460002095c015097e06a4023832f025606e462c41318cc20aa2095c047065e30da08dc6590be5033e32c829c80e30dbc08d8001086201c441c88310256000414b80f106de0d6465688010efa0b44067412b800210c4038883110720cc419a812d106628ac0958dad0a9e170414b8d7b01e20dbc0c9822f0616011c1978107055a353404685dd00ba04c40a74071800228ac0958dad09ae10c414b8d7b01e2064c1988335025a0c2c023832f00e202340a482ad0bba017412685a502e60ac4235836d192d0526023832f06622104427813d8686323a038c001145604ac6d684d708620a5c6bd80f106de0cc419a812d008e0cbc083814906b2092c1278c9d00e2214c4208781100a0b4420c407180e2011c19783eb027a322454a866e8293000414b810701e232b209ec047065e0cc46478ba7181e0714375412b800235ec14b85c10256093c00082970599046e41d8001052e0cc419a812d0236011c000832f066a10c45ec8c948237000419983351a762034436811b059e0b4c168887719aa1e2208dc04706620ccc3918757075e0bac22b8d48819f011c5ae4071808e0cbc19a8c94808f046c000807110da0f3c1b786570862214c217885d019e011c08a81490ad6054c43283cb0279054e39b86d10e5a1cec038886d06de033c19983351a76202c39f878708c6120422b887305a619220a4c071023621b40678047065e0cc427f85051a82018c3db411b80e200042188335085e0dbc0678047065e0cc41998659023605246a0813d0ab613fc1d78cc10e2a1cc415d808f11b614fc2b5885517b21e2469d8da71019052603884b7097e0524031851e8293040408d836f0cb205e400080cf008e09fc19783311a5e0ebc66087150e62018c04e82bb04ca33b431d853f0bd20524686856b0a0a16942eb414980e20dbc3dd82810fe9046e1b7865900e2000421780cf008e0cbc19882eb19821c54398811b10be210c2a0856b09fe14146a080630f5d046e0008431019e011c1978331066a046c42081490ab634bc0838a38829301c41e3411b819e011c03882eb06620d0c1e38c7880e300042188335085e033c023832f066201c41c4855b1a5e041c2ee861710a621044278343076e31e2038c001085e033c023832f066213bc038885d108e0d0c634407182920ebc000843106de033c023827f065e0cc40bc8cfb059e01c4042809f1a82177408d87ab0f020a0416887eb100a03c41ac411b800210c408d848f090e17dc5ca411b800210c4067804708d611b40a94071875e0dbc0bc80cf19f60b3c0008431008e09fc00d84c5065e0cc40388d410ee626442ee820703fa32b408d822080e30dbc32c8cc10e261b640bc80cf19f60b3c19884ef000210c419a842f008e0cbc02a810700e213fc2ee86171082359c427407180021984218807102ae04d2038c0010862033c023832f18e201c42354151875e2d1417541498002146c0678047065e0cc4145413d819e052209dc06309ae2d3a067c27f05ba0c54189830f008e000409d8569019e10bc09e87af0f4e1edc14e8792827b04ec0678dad000228ac111817a819f0c3c09d856916ce09fc09d80cf000204f46df821b0c7618b426585e914ba35ea09ec27f061e04ec0678569000210bc218808d061a0c541898663008e07ac0f9813d0f5e1e9c3db87ab0f36129c11987130e1e1ecc37e86bb0932379c3cb8d7b01e208bc0b9810f056504f60e181d1065e3092067c001027612dc25f851f1a3e00042ee813b096e12fc28f8da10996098c6a6842f061e04ec2b4827f0002198c02385cd065e0ccc6a580cf027a073c149809f03fe2e0a09ec32f06621bac60e40cf8386062c06782888277)) (q (ReplayFast.packedGroup 6 0xac2c48a3b032e033401f802b0b12002c01881970212009455181cd146e08c2066c03f0056162455185e7021200fc015858909362a0c2198aed07d2101c1fc81c51a960334590419782da33ac53f819719fa2c220cbc03f0056051c5308589161100ce01f802b006610141fc8197166100ce01f802b0c6e18bc0b384990065065e5878a8314ca2cb40cb8b2083f72e5424541e5807e00ac202849b0bce10ca012ca83004a28ea0edcb1914be2b6a0a9c153119905e6143858a80af17746cc403f807e126424e817906e900fe01f849d078e079201fc63f0c5e015c2b84031807e010401840578432127424c805706ea076c67f81fb16a1086624e849900ae0dd41c28da503b633fc596420f8af615f4590869d15ed015e317817903b6015c59681fb870a2c620f2c1e507160e145a341e596a20dfc5ac40578966131c2618cff00ad076e0ed8a75070e2d420edc38f070a29b20bcc4b3093212746a2837706762cb41c78a6482af0a3c13d400986720cdc0048d1682a722ac45b41438b76107a09fc2d30ead04ee0858c58826f11bc1ef40e98b4e167c10840b5830e060c14a8d928163061c0c1813a809f013c20940878caa371a037ca51075213f2023c4c109e613c4029801e806b145402382970251001e00380631c4e15b42b780710a22145c0ed8035028602d4037816302c209445688203003e014c1a88087084e075a043c297058e04a2003c03500de02d40318e2719fe15b42b780710a36144428b84ff08222cec00f81e1032613f40cf819d000d01ae2fb8618800f0ebc0a180b500de059c0b28161021e031c03f80e30866163c10881e5000e124432c81791bfe1c4c38787110e8a1a9437385f50e7601ac16781ff05f20b7c6858137091e04a414b81d70a7216cc1b4808708d2314405888a1112a055c44f40b18dce383c10788d51cd622b2043c8991c1e233a035c3af028602d40b38165021e031c03f820300d607ac29a85950b62075c30e85b308ae17443b0889f0432234a003c527075e050c05a816702ca043c063807f000e080c03581eb0a6a07ec2ca85b10c3a115c04386a301622344473889b02a60864355874c816305d41688139138e1a0c3a28152810f0acc15a813f0d061bdc1fb4007859e0be416f82b3056a11dc24782b5056604fc00386851412281c4e0875b02ad01ae101825903f60f62003c2ff056605d409f82a70d0619fc24b86f70d4a1b9c15a80b10542264c4378e0f010e08642e285db00d619cc1fa8bb9184603a400340b18dce1a9424b89710fe2383c04382190b8a176c035867307ea2ee461180b1000f009c00342b593560a8450942b391ce0a8445341e5875e050c05a806f021e01fc15982cf03fe0be416f8129052e075c29c85b306d207944f188bf13b627c44bf89f3137e11dc24b85470b2e2c0c3a941e593de22ec46184690ca20792159c433075e050c05a806f02ce0594063820303d615dc29a81fb03ae0f6409485b3084a0964226859508ae0ad415c82b304310ae64ef89d9117236444ed42b592fe225c4be8d91130508662a3821885671a9c35486f71a5a0acc1fb89e2856715944cb84a0855b225c45188b9026622f2154c9a318aa281a153c9a918aa2832152ca1b18aa26c2150c65302a60a0c2dc8828853b13d460b41e58722286424f40018002079214cc001060d0a5e00085fa80af000402b4125800204920c0c00103010246000809081a300040684293800216f2145c001193508d60008234851300042c940f9800203e213bc001167d09ae000837c84cf000419f42658002397212dc0011cbd09360008e60848f000472640d78002035a11bc0011bd108860008d94842f00046a84215800233d2109c00119e5007e000801e8423000426641e3830e060c148827683bf0a3c6c941d782ca0d120e8c4b9098214820e7c1770dfd04f609e843a839706bc33841bb85220d620d5c3ff0d61066e05f86cc833313540e5418f88163a5a0bfc6590aa505ee50589fa82b727f41d541578c9a2ba208bc477141d034e08b80d282a7194c55b415181c22fcc5ff81bd16fd05260c181b50216070209ec06d04460894411406d95e201b209dcd930f2904ae25c81830982147c2f381e080db2b443eb806d05f21f7a036c13b02561db472d87c905be1f1c2d7807f03321a1c036413b82561db423887d682570bdc568411585f22b42088c0e304b901b60bb84730e3601b2075c00101d6017c72e8de91c4503ae00080a7014a022c6f440e58002096c07680ef1bd237ca06dc00100c608d2065c4f303ba35d2038c08f1d0501a602084eb037201a2023c0010bfa1804626401d88aa113c2fb848e8037254c4438929157a256200acbad06be32ba000c01d06de005400082290aba1a2409d87b68003007441c801b003a211c0238001066210bc1518d1b10b9006e1b7801d002a011c15d801b079e0504439853b063a032c1b88786803b005400e836f045201c200ec0010f22006c02380710e46036c07284d7003a018c3d340e5859e0054113833106661f3c5a282bb011e05043f08bfd05ae236c3b740db81b601c200ec04700361c8c16780150aba12dc19784bf0662007428f8a930f45007600084c9003a0a840f481e117aa17740cd839c81b70054113830f01b600542ae804700020cbc198877b0f9a0a84217813d0fa5) (q (ReplayFast.packedGroup 6 0x12d45198e63001a0e7c09a8b1f0aee0f541f2405d99ba367c0c8401986ea02146aa82e50ae6040c180810f013602041d78e630212042c151827f003233bc02e8b1f1c16080c1e4806506da08dc6a98daf007a3a1c322825f0b2a123c24f87130dee0e441f9801a872313440e1838f984601645e181c717410db60d284bb097a29f40fe405d99de021403f8573075e0b94519810b04fe0b3c0ff87231a9a0694417805d1b3a19141b681c51b050db644081c3116d006626882e50ae6040c1ba8301021e0214247809b075e398c15184330212042c038827f0aba07041b6838f08460e44705820300362cd42bb8d9b0642062c3568018872301fc13f82cf0e46247c14d8880871f29ec58f8065046d00661a08c71045a08ac32c8019110a0b5c4a6413585ee04d21bac10b014204240388205007615dc12680d3091e1d42145c2f705150a363918375039e0a321c5cacb09150716237838b08e222840e28892871711bc23888c4826b04d46c5438988de11a44f4437788ae0f5c47143559aca1b4c6ee42e3813a00c2139c65d05c617e46c2861d049216b42f28127090d069e273804d03aa069a0dcc0e117fe2e040dc8bf48397064c0108e2706a90716111811a83872a446a081c71561038607081cb038a070c5c7423194f6035a0d7cc0f035e30da03dc07b06ed06c6139823103610c7e18f8b91035e2e1a18bc653062d0e1e03283e4870b077403d826482470c240914381832606941a8c02100b90b261ee8a510b8e0d42017c02f0592007a1bfc943127a11cc441412382460ad21b4c46f06d10df66458ba5181a1af4646437b824a17821bac9d713c2267c4f6814f130904fe48c8953125204fc4ac437386da0daa1b8c90d11fa256c4a383b102650dbe23b888c86db11c4234888686d72584233888c805700ac5d4436988f622320d8cc07186206c462e4361804e28f21afc33106ba073c5c6435d912221f4141888086b7324c5d3836119310d6603c82b486ab075456a434981c608d21a3c9251a1624f20f1c29103c603a21a2c925023624f2074c6610532398c2b885e90a9203a219fc9691a1624d215cc00b057200c219dc0f106161724096816700660304199423d861608f407184330b921b1401984fd06650cd60d2897503450cce0b0842d085611241f24331922624d4141896c80b72ffc6308b9918b6317c5d484d900b50cbe4878925128604dc49e4327980231945cd81cd064d0cb606f810c864f30046328b9b18c6135402dc02700b50c9650389a31a3a232208ec65d02390c566bc883706290c8e18a81e0863f07140dc8bf8863b365c2e3431b8116022406f43198ca2191c510431589e60332189c0631bc202240458b3b1be6037e06f827685f7091412880c480870c24019804305f50b2610982c8829b04240a6416f82de0282188c8e3113611ec4ca430f809a068a183c301028e04a2181c5b914d50c0604d803085ff002c1a942fd891e122c1fc8d3a820b24944a1810512790a4e49287231279082e2a7820b00da0c34330829300650bee2fe821085eb01946b442f397de2dec1af8be685e314cc01942ed8c9e194450242eb80ca105a174c30d04260752173c16f01490b9631886410ae10b8666f876717790b7607f8030802b005465342cd8aee0e0a073c2cd0c66039a16dc48b091e0a5c56e42d983260084018821501990b362d2865b0c310b2608f80308583137412f405b86be016a15dc1c7038a2eba15cc42906a50ad60808030855f02dc00f42ad861208fc0a3801e854b0a944f542a7854e276a064c0c91cd1015e0a0805685430a5c226429d8c5618ec2ba428d855a22da13dc20505820822139cc1118ba06bc61c4231836e070c5fb40358022004c007850f0069086616381fc817b14842e180bd061207f210bc2df1ba9048e091811f003d083e2b98cff1d0a029a0fdcc6d18d631d20f2c3c51a11077618580f10061076e66c8e2517850756046803083330dcc2ff8d5d0759013602680490061065e27b827314a106465f68beb07d62fc207cc28d01f105f61bc83770a661142027c4d90315002e005804e82e7002c14e4171801634120b6c00b05b103d600580f482cf002c2c7414780162d92066c00b16ed02f600584a88167002c2c1406780161642032c00b017901760058d7080af002c10b40438016349201fc00b016500ce00586428063002c0b9402b84fe075425686c0804b24dc47b893d122e0abc49d4023808a07746e8400b804a002c011803f005618bc24d863d080a10cc7388ab8804b002c01f802b0c6e126424e8031004a010c1e3803305ee07ea021c107004500c658e803116320e045964031955205c40514029897a12d428f400b94ee002c5328aa916322cb401283811639009604f8022801700fc015840714ee009402b81470052002a012c06700ca076a005c03f0056100453b8b21015e008c5348b1500ae0174021810b1612002c0be832d0cd21a340cc8aa28047008c13f803f005605b4012840902190096011827f007e00ac0b68499195a121a011c031032e2a8c0f2800b131e2a9c0128a57145a2ad40118a9c8063065c0188a3f03ca04245414031804a00fc015849900620fa4203840507f229945968b311a962c840c8820f015e1a4c25587290b3900c6063803f0056059c24c8485090e0bec0a54025807e) (ReplayFast.packedGroup 6 0x1c8c0e2806882df0b845488b97009e1a44357822b02ab083461b414f987e01ea0a1c08903f901ee00485af00f600b63b9802c80f715cc2d782e501b2002404e828b02020ad4133848b00f61d447398e251cee082425a819b022100b6050831b0219002e016800a81a324544808283124102ae00486610ae236bc41780ab187e021403f86611cc617a42b983af01d216a425780d1036a35543cc8d230ed102ae2d780e881531e843ca87a5029e1eb2004c29f0011019619289d0801300240a185e70212040c17c811d0152050c2f380090b860be4085810901420e7c0328991040e0224055414382ba002209fc17518aa20442db890a805b1ffc16b82d11245002e449887f11010026728829f005a042c0a1810900122b440818cff0bce020c040807f0406000c2e180a90a16389c05281d5011607f415682ca801300b408585e700e213fc0a18085001209fc16781ff05be353400589f112fe27cc4ce89db137e2c0c39c83050a8e17bc2dc84970e39002e27f8d6302aa002c0ba842d054e0a946b9813505520d0c09f822312e231544c9413f973e30bc0d98c048017123c0aa8121001604fc486896916ea259a0aac8a7111a226c0ca82b2805b0a7c016412188ee11ec50a402d821200b40a18c3f01b200240908e671b56055412f8d5303123682090c02d1c1600240a1808501b230fc2b9809b05ca05b408783af00fe09fc0908d5318a6052a090c2030aee05bc0bb814b03860bf4090402d828615cc04d83af187e0b9406c80850012157416781ff1a9a04240b681551ca2043c03f827f02de05dc01641559bf20cd421681c1026900b6087807f09a20b845488d41172e0bcc295802d1a221a44393853d0266070c4974133826605540ba847b1c3d05de1a08abb038225a44a388fd111a24bc36785c4829716ac00a89d1119205d40a5416f9412261c49e89d11192193423d81f0829728244e088f11191050e104829f0216029c1d780a101120e7c0b7899115c20424004830f054601942d782df0696081425d84b30b8614d429b82db0382114c4a388fd123a25841b586e8826b0dc449e41339136088c446412192d2223449782d70641034e01a830081a3060c0e087b480130a7c00440c9888a122a05ec2d113850096092801f09160baa004c0090cba02f4042808101060094568815d019209cc0688da105d2365c69b84dd002201ac09440d18192170c1398ce281932b4406885df1b0902f60128208815709cc0fe402585f20022006c2f90b4a05740688d8480130a8c00481d1004a02ac04080830426003408480a98ade33fc040807f0406000c18080bd1aa636846cb84dd015102f62e1875f058e0b1416080bc815b294c02c8bb8801b002415181d10156042c03885c31a7a33fc04280251c1613fc13f80a51c4e0b9c075808d061e003422b88e302423552006c00d085a123c0058adf199900360568b35001a04143ab83bd01a61bbc47f89110266252a056cd3d0016142c1c540ab84120096004810b00e202ac03f808519fe07fc6a68d63004a0ebc04d80ac815f123c245842d024a35cc53d40ad859e09fc7288251000605b4391810f051a10b42478d55001601a648f8880804b002405581ff1a9a358c15181d1021601c42e18d3d19fe021407583550a162b3445a88e30016157416f8c71004a0ef46278bc1188a01a467240ab8216002415185c3014226440448216807701e40fe401988a6238c3d8800b863e2e8461981b31811002613f810b0012060c56881c1059e15cc3e083af026e39443ce40098212042c004803b0102020c109842d00e209fc064800b1aa6368400c8e671b5602a60c4825e8033002c6a9803b1a9a153c2b886450216023405283af0102020c1098009010a09fc1518071085a0324705830d0aee28cc057849f0e261adc174810f1b42064c45983e90152041400c801505e602b405587ff04d22e2a057c45711c60ddc226832b04860ff412f40a9838628cc705808500fe127c38987110d6e17d4054815302ee02bc11b803d0722101c12f822f026a26ec37689d6826b1a6c15b8d19134d02be5668391197a01045dc40a98e46360c45b400b84fe042c038803b0102020c1098009085a0324005820f1cce36ac04d82e50406097c259816d058a07f2005c27f021601c401d80810106084c004842d0192382c042807f07d2000c0058135021e389c1d7828d0152068c0d2803d0296003408280191bfe034c17980af01561c4c37e8143083a0d0c483414b89760de410184d1038607f409382fd11c60e3a054c08514f6070411b80a9003104d6180830f081e0704082400b868213f41a9800b0382389c00683af1bfe1c8c38980d30dfa379409a40c9810a01fc16781ff0ae6353417283af0602043c728828c8077042c004807104fe029c0b780a1073e26441d7808901160c3c06b842d00ca00ec202818f07f607040be844f11c603247058b35001a097c2508723045e1c4c35b80d304da04d648982d710f9034e44482d712bd0326085816f13220e7c18781c100e2029c1d7827f059e1c8c728800c80cb0bdc0a5403b8216028404580710012022406b842d06a605bc4c8839f061e0fa401d81c1049a02a40698e51003309fc0828a9101920bca006c1051256249c481814f11e900260858071054604242198019066e0ce46fc8009040a)))) (q (q (ReplayFast.packedGroup 6 0x19840c382990ada14540198067042214d4102406b80320004078830b00ee061c035800101e20c2c00c8301017e08dc01e8081010a04a404f807f00e2398c039800702ba0a3c680815700561acc071824b00a2002c2688b1f0562052c00a84471aaa02b2035c0711cc6006400080f1000e0c2c102806d00d612ec1cf81a702ad01c600c83c5000e00042b6856f0b8603c4185807100ef003418082bf058a080a038c0f1061601b404f8301017e0a3c11e8d0080db081403580a11322050a035c187013a0b8c133807904b62f7a02dc3ed19ad00660c380eb04760002008cbcd18da0e3463a400d840a0af4104400984ce0292003c06300e2000414a80b5000e002428d80e88013020414a806301e2043405a8009033e08dc06b8433016e343a004c29500c603c408680b503ce1b140164007800202d403180a101120a54078814e80030004004800d0a220044040808300c62cec072800705d2006404d82d903c100b62198d7304610066008808301020024000806316760034072800705d20b9c191401180020024189400d800200240f4806300030024000800d05f2057456880191b420044065802c80330004004800d02ba04742e182f915a205046b180190102020c04f8213046a0cb40718a7b0866109c0598ce2809f255c4848928801b000408a800d00010046042865d061a353470d8d531b4207fc69b84f314b6365c00884dd00d60c1a00ccc1b000301dc0008da1009e34dc00884f31a9a07fc6a98019001219b4290824309ba0962000c01900ee020c040804f001200042a5856d03a219b40c6821301d6004406a832d04c2097404c82df172500060278d63003201dc0418081010a01fc004841100da01ec1988b8d06ba0da459a8001075e027c2c281d1046a016c3888213018e0c242fa8301021e04e2000c07b0012104403b808500320d74041808100fe013c2ba863103a2084c0758011065a026400081231236002c1af407b8012006403b808301020214027807b078a33fc04f809b03a2170c07081af046a084c69e82dd015e294a03dc0090822006403b80830102013c2ba863119fe07442e18999042603ac008832d013200046998a8501560652036c01900ee02140278009082201b403d80a9078a33fc2e18d3d1912002c17e8176815301ec0368ad1009e01dc0418081010a0024208850b0aea18c467f8c890016084c075811f059600c405b80991be101b60278d63003201dc0418081010a002403683c519fe027c04d81d10b8634f41098235000a0c0401f80af008e294c29084cf174e100c61b406d80ee01ec0ff82cf009e358c00c80850012104428585750c6233fc054806d01d6170c69e8155116a05f2036c4c700da34f40aa40a9803201dc040804f011e2a140e885c31a660004052407b809e358c00481b91d0a01ea021c0bf0061006603b8085009e1984287851500320c342a78da101b215d469b8a5b01a6082a00cc04f0bb205bc03b80190ada05d433081e519fe14542878009085e001409a8043015201b2021c0330136020c0408085008505be03b8019009e15b40ba816f0cc207946b18cff0a2a143c0428009035e06cc0b8404380860a5c1098235007e0c1a0d9c70b01c20724218848f0e4906be01081bd036e28d200cc1751c4e01dc040866103ca15d45b9850b010a0024027838b035e358c052842f1be2022c09a801901bd06be03b80810cc207942ba8b7302ea013c6b18cff001203840d889cb039106560fd81b7188505be0ba8661009e358c03b8cff0a2a143c0428009082206e40b78ad1040606542b685d90086002c64441958cc22b4404085751c4e088434a88ea82df05d433081e5009e358c2878077010602040048411059e06541d7809b035e05bc3da41af885e084c5ee827683370dfc49e83df1249065603b81ff059e05d433081e5009e358c67f8081010a0024208850b0aea389c5b9838b08a605540bec31111fa1d5c47a4175809e177403b80810cc2027c2ba80990106002402f8107051209720aacc4b02aa07ea03bc00900ee16bc01640d983ee353203bc077041102ae4e683bd136901de0278e850196368405582f715c2170c03b809d040a0d2c2bb835900f21d4431c838a80ef01dc1c140ab8cc207940278e85019636841028577070615b404e85d9000a00cc1ac82c280ef01dc051407b835e3162027c0ab0ae6026c1d780d902ea01ec568804f187e020c040808500fe0c240048411005606541988b8d06ba08d41b4817c832b080c2bb8ad1046a0bf435981779b9205dc64b417d8c96031c5c482dc82ef238c1b5417580f62b4400480e882df1c8c3ce40ab809e002405582df04022b440fc87730142053e045832c8267220c4a182d7124902ae027800905be2b4410081f904ca08fc06a825680f70b7c027c14f00f6020c040808500fe02ac00484110ae60ebc027802b00b501a646182851145016e005833106ba2e341b48bb31a46031c3cc8234809f01ec2b9809b075e0b9406c814f010a01fc00484110056002c02781ff06fa314c034404f80121044055807b010a053c015857300160ebc197809b05ca0364041808100fe15746a6816f19de0cd4187805b09a20b845488b97021e013c29586910d5e1c9c116853d0e4604ca0b7c02b075e0cbc03f806900b605bc3598a811b5501a615c8177021e) (q (ReplayFast.packedGroup 6 0xc2c1f382e3001a01a2008c0751c8e00dc03180ed020201ac02f81a3000210c42918075001a058404e808f002205dc5e7826f19a230d42b08a7282c300dc076800d000a0ad20a6c93d0396281a076c39f02c205940b1800d0b5e099c60d8205091601f43a84075821600de00081c7014d003601b8085001900de076800d013e0264000805f006e102c202842d081a39cc25884b91d32053411b815b02ee09740de804305f206245a9400d81da00dc2058e730966038c12e807501460224046800c80eb03b4102809d1ce612e4258806100be000421681010246053474c83c700fa05fc03a41438016050a0a6c101158a099a0a1c001027e0344198804f06ce066a077c30b03ba010c0a140ed834a00dc0a680ef01da08dc25c8daa834b00dc3b9814d881a043201bc10b006e021401b8405073e05320cac723015500de084803682f702a423884ec828701e40a1412182422e7208dc1ad032a046c09c40c592ce24bc4b283170a02189201bc3fb0216040c0bd80a7014a34fc71380371b5612cc25c824d05f6031411f8ce282f70004664828f053e042c081840b03a207346d5809b078e12c425981ab0382012401881a51a66049c6a181ff02f507461d7828f05360a7c0858103086210b4202827f081600040e68dab013612cc0e8813f827e0a4a0e8c2cf04be080c30f8a5500162f5408a41cd8002071e5b880a0827f04fc59a8723125624cc05586ee827f04fc49e4139815604e20cac1cb038e06520e5c5070a0628120e4c10b014104fe4b3888d125e2594280813e8257046c09541af835e32d208ac031008603a205dc3e7011e02ec08a83ac805f02640a3802e838f141450340c987020324187418183022aca0e2cc0309aa31ca036c38900d9070e31d8d028313062447188e908ca23820dec107021609820d7cbe518321d1c6594023804606ba0bbca0b02ed0626238818881d301e40744035852200d20dcc187055d06de00087b8805f0c2401741b38c660cca0d7ce8f0629069e0c182d8827704ec6a0419b949e2e320cccb6102be07342d04195943e046c4fa4191914a237414188ba82bb05745dc418988f60622024ccef06ca012203ac075075905d60ba8c2909a630920c6c9ff0a0628020c5c5990315025e1f382fe812722cc049809706a506262338a1c830b026c71e418183a6071c5c2417f9a8601f41b2417b831205ea0bec47708d223220bdc0e304bd059e0c98021097a2a3c0b34179830a09ac4d9824100e905de0bd83c113f1055e27680a902fe293208bc8d702ae045a013cc011736009c6008c651736076463140fd81520b4407e8815044625da07ec22901f9054e65e86bd177102f66048c81039a2e8205ac153017a02d415582d502a5012652881a3105e01241d6407380e6192c32a8a22817318b405c4115869a04520bac4db09aa33820b7c16f184505ce23b8475112505be6108c28817b02f44eb415d976e0fac5df411791ae045a0abc46108ee2382060c0c11755055649e891712861afc4414069859a0812027c06906b9006600c804e82a304cc0cd406980d20a1c14088a8829f278c4d582831425052e4928941120a250c4418303127104561d0803081f70454699409581f6025461540e184b226bc130404d82a206e40708a58806700cc0b985ca801f003c094804c82870b14094413d809a374209cc9d50a06274a095ce4512cd02be09580af13d20b544de4135939e280c16b88c6825702bc16b82d11389045e08b88d882430ef45ed40bb874e0eac2a8834c815b2e741a2405d861638dc021c0bb0085016e02e819107e2016a055c0ad01550476022821a812302445f741158a5e0bc2088c6991d32155455640fd922a089c47940ad8a0e02b44fa40ab815a24c2054c0ab015208a443d40e9858a292412140e7888e105a072c2f901cd00d62e0803481b312ec259851e81a7263458540cb878e0eb405fc07d0c0619aa055c0ab118102de494895905ae221a05ac2d7137502ce578813c815f22bc46f82d3117502b62828501126502ae43d8223113902a643d8225112d024667083f119b1011673780451cda023410f407b95a2060203bc471024101ce327831880e315440cc406b861a0752033c19306a1014e0958254807711c44b940358eba091a016cd550242236200cc17913360a144f3400792a625640e788868003000400c8d7b000d009619382bb1706074c60c4007800e01ac0004007804a000400c800701e200ec26e828f04b1009617c80010032019c0008007003201c4078803b09ba074401a8cff03fe35341858301013e026c1e280810106021403980fd005a0b242198053004901ce038856f0ada00d4000830b01e20c041e28019000e13f419d8433051e03c401d84dd022101c600080f10032001c2b9829d1bbe09f4279810b039501b64f9847513c500d6000803500d70064033ce6315f100d600c800700020c2c01a839f0ee600ec25881a703bd00ee18e8520806b001c0008035013a170c0ee8067040a09ec01d4067800e00d4000809d061601842b680191a9a36840fa80911b2e00fc26e81ec806b001c0008b3300320a7413e830b09e6137c0d3401980020c2c0c3806b0b82006403380850106020404d8215006202fc11b81e30cc215b401a803280cf006403580010b820c2c03381e2801b081400681fc80cf) (ReplayFast.packedGroup 6 0x1114243401b80f2075c29a82188007042c00680010036063c14d8003014a389c047803115a2080c00e80ea8007003c00d802d010600040c7803104062b44081810900fe000c18083af0a46042c13f800d08660f1c14782490066009c020804904e201f405f8131088e110c58f8e13008a054405a8024808b00540c0800a808300041e38ad1013602047188095019608dc08f88ea804f2b44087808300fe00042918cef069e07047188237024a0dcc4bc8027023e121c07e80ab19b100ce0068433001e006c0c780010a46042c13f80331a82010408d80ac806733bc1a781c1024a0dcc2438c708063094c00d402d82b2006a010c0ab023604aa00dc00d00ea37e4041807f0206006c0008109000600c41f3830100422b44101824d003b15dc2198177003a121c08b8ccc803b0f6c00e402180ea042403f800d1bf2000c03a801b02060c041f3800d1bf201ac000800f0a4605dc66782cf04fe003c006800105360084276819512f1009e022852318ca008609d811b068a032405585bf0189006e0b181650036010c0c38001001e148c084810b001a009c4c88df9046e00f4147829b048a2f5474382430042163409d81af015e05045458d47163d009e0b181650036010c147824501d2080a00dc00f0212042c006805700c6009c14d801b1a8607fc12f401b9c4e0ebc000852304fe097c16782f9056200cc048802d0036034c05e403388660004291813b0066016c4bc817b0846054c548406382c6042c0068df9014100ce08d8033067e031409b80aa80af058c0858001145d009e0b181c8804305d40cc80e702bd003e007808b011205a4031829f16760cb2007c063001a000405080a50102020c6fc836300a60a7c06d80270b9a10bc72a85dd0bb2178c289851903c2035413b80f9032619ec01e819d0042069c02b82b1001e049c0328d6f018215e403181ad001a00040368d5500d201dc47240699a9631dc034818b14a501b66a58a5306c22ee2007c193004200041e3800f01f60b7c0c2820302f20962032c2a1052e09c40b8402780c60a7c000800d0142020c052836300a6020406d81e104ee06740cf8193004213cc06680d5003e07bc1098433078e009c543814515ca02ea013c3630002018c14f800d0142020c0528df900a6020406d81e109e6147426e84cf04ee06740cf819300420334087803d01aa007c7238a4709fe0ebc03f81ad00da01cc53e80c101c2061416782f901ee01940138d55123d01ce58f80dd1b1204d4071406d86c60004031829f001a028404180a51bf2014c04080db03c213cc28e84dd04ee06740cf81930042033406a801f1c8e291c0398a7d018203840c282f901ee31c462c88ef1aaa01b414180d680e70d8c0008063053e003405080831bf2014c04080db03c213cc28e84dd099e09dc0ce819f03260084066810f007a035400f8e47018e01fc0d68b1f01ba36240168c97029e01cc082413b827e30f2037c06300c2060c037808d049a363c7368bb501d901be0318e6f0306017c133806f035233bc25e84fb027610aa037c0631cde060c0068d0f0186010c1c2806e82870a0c2df413f942e063209dc00d04ce0e1a08ac11b18bd030e0618d0e80b311a41b74041838a2e8c63d8c0b0276010402c4105829e06444d683c30ec1039e1b085a081bb03740ae40e3939e26844638d1d140103761b0816e80a324f44a181cf1105007e0c18051003d035e4db89ab08f2229a064c9651262368c447408594a220bc1c08167036501ee3628a2b0865009e4648d0b116d0036006802700be0374030808505ee01ea02ec09302fd009e0068085006d0036000802700c610c4291800c802309e40e180ec801b0044013809f0132018c030805f001a03c418581470216041c02e8183003e010c13c80ed0c76340c04bc1ff04ad0176031826300ba06d4058826480cf13b452680a8804f038c013404589da02a40bd891e806702b40a6811b0272360423888cb07822322013cd01001b0044019809900be0114568807f001a009c040823701ae000c0218256804f042c019402583822ec46778027004a0aec2b08c18806700440418081008a2b441a48431001a0004033829f0a4600cc05282e71a7e389c047830f02ee025c2bb8ad3127e25740fd4097808a080a033c431085a0044040804515a2020c109800d00020a7c291803305ce025a019c01100020f1c04d8431053e148c0068109085a02040228ad10106084c03f8203000600c406482491cb6138c2d185ad04d6199c019804900fa112c0338d7c806707ac00083c7075e148c71881c1019600cc0a140c9806203240248e31022a097a064c07d0886039a019c2c70065025e7138097081d01a663a8c710c1231da022c0e30192391c064801100fe0034040808300060414031801103fe011404f809900be020c06482cf00fe0034000842d08620ad4291810f036a0be4088835f00d1044674c8111097613041bd4105801a0004086823509822cec02980b30292290c10e40c98212042c006801100fe000c13f82cf000210b4151829f0536032469f80a51c4e0c3c047852302ee070409f40c985f20b7c129829b053e0a8c006801100fe000c0ff82cf0002026c1d7842d04fe05b43338523078e04fc6a181c101920124060841681db09d413c84fb15a901a66248104802300dc07680110202))) (q (ReplayFast.packedGroup 5 0x99c02e4015800e04040068e25013a027c030805f0b5e048c1338487013e0462003c01f1caa10bc1d78003001e003400083c7006e023c04080831bf2009407f8013000a001c01f82dd1af628ac0dd803502520f8c125867b034201c451440138982060c0098af100a602cc1ab81b51a82009a003c001003e0f1c047800f00060ebc72a80370102020c0068df9004a0b742178007002a024c2ac805d06ca112c0b8802a802b001c0078003002a358c0264015800e002e001802a800f000400f83c7011e003c00183af1caa00dc0408083001a37e401282dd01fe10bc0038d430126156402e836503d607fc0fb81f30176112c4fb8171001600540aa4007803e00dc00083c7011e003c00183af1caa0204041800d1bf2009401f8237007a0b7408780ff018e01fc2178033005203642ee85d90bc6358c02382f5042229ec26783a302e2006c00e820301ba27dc1678006806700cc072848e804f25e40134033875e0394019817302ae31c2019c0b7000d0096000810d046a13040c18ad100a602cc52181b5059e35041a3401f803e027401280f10616000c007800d086601ec687818304ce030c0778196803f000c01288370d6603c41858001001e148c00683c7086600dc03d808f07ce343c03f8081010600fc08782390496093c7238307003e00ac09684470882061405c800b002a0142012c025001a00ec04e810100c2017c000800f075e000c1e380450062391c01940319282220c49f89390f42241449e88f702fa0bb404381230b7212442a18030804b000c723800f0076017c080809d00020f1c02281a3001a389404f8055000601042d78025000a099a012c523090e045c609802503b501161868af11a8638c4133807d00910106006803b1c4a027404f8003001e000400c85af000a00b6080806100be0154000800f0a46000c006812304ce121c08b80410336013c53980d1005a076a020c117090e325a01dc001001e148c001802b075e000c007800d0002391c01d890f02960a4c05681411116376c4bc403b801a000c54f8001078e00dc72386b3086603cc007852300760c340358d431c6215640ff81f703e633bc02480bb002a03040058e13163d00ee0068003153e1acc000800f000a00ec56880b305be1ea201dc037010201fc0068003153e1acc063843301e600041e3808f001e148c1d78301007e043c196834f012a3504042864500cd00ce291890f12f20452018c70f0e36245c3688e6b076a250c17789248033148c09d801901a6317a016c0ab0a0219d46d34027927a220c47b893f068e150c01d813309fe0392012c90f0272141c28282811371000e1518002803b) (q (ReplayFast.packedGroup 4 0x4c010813d0361004e0bb801500b231b45f48bd3199a02a4247812f05f232aa008c007085e0014001800f001a000405380a51caa02046fc808b011e37c40bb801301bd001e0028003001e001c0468af11ab202940758101020e010c04b808d014a004408e400b83fe007465540078002003c0028003002e001c00581010132007c07681870031007e2918e6d0369002e0038001001e148c0054019808603aa003c00f000204840018e47000200340078003000e0404002843300de01ec02f8017010602640188df9003200b43de80b1036e1ed405981430f39001e00680171bf2020c0408001001e00140018433153e03cc052808b011e06e40bb80ed1c8e00042918007121e0cb4589840e800f148c003835b12f1005e00b8027020200040078523000a000c006843300de262c0bb801e802f000400780050006003421980f3004a009c03784df014601ec1f38177002e00a4723848f02ee00640b98ccc80530bbc0008523179e243c539895d1a5d009e00280a6804b003401c8e250219008600f80351cd9007e61d8c3518fe06fc6184017802e012c258833d18d900761678256803724ac48a8233125900564a98945125223e44a78939166a033a003c523068a00846504005801a001c71280050002007c1e38007013a0404217801515e2) (ReplayFast.packedGroup 3 0x898003000a00040b5802506520b9a000c0050006003c0068001000e10bc004808d1a262bc46ac8093067202940758dbd020e03d4021817700160472004c007085e0014001800f0002004402f80610202004c04c82b502220054090817702b60eac00488ed09722d340da40158022004c040810700c2017c00380050006003c00a8021004606c200ac0110026026415a810f000e39540068e25020210bc002800f18da026403f805f001a0004059817b01a602a4276802f04ce247c59a80fd0035004e0038e55001a004471281070202018402f842f000a000c007800109be028c1f3808902ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22201 : (runProg 6 (evenMask 217) (s22201,get4 s22201 0) p22201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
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
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h72 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22201 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4476 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5772 u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2168,(R (R Z7204 u82 82) u88 88),Z2168,Z2168⟩,(R u127 Z3165 127)⟩,⟨⟨(R u86 (R u72 Z276 72) 86),Z5062,(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1399,(R Z6130 u34 34),Z1399,Z1399⟩,⟨Z2384,(R Z7561 u88 88),Z2384,Z2384⟩,Z3452⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5235,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6436,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2664,Z3722⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5461,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1927 38),(R Z6752 u82 82),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u49 Z2929 49),Z4164⟩⟩,⟨⟨⟨Z35,(R Z4540 u112 112),Z35,Z35⟩,⟨(R Z1180 u88 88),(R Z5870 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2214 u44 44),(R (R Z7251 u34 34) u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3229 u118 118)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5101,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u90 Z1435 90),(R (R Z6194 u34 34) u82 82),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2476 u44 44),Z7670,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3517⟩,⟨⟨(R u79 Z657 79),Z5256,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1655 u80 80),(R Z6548 u34 34),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2697 u100 100),Z3794⟩,⟨⟨Z960,(R Z5610 u100 100),Z960,Z960⟩,⟨Z2007,(R Z6802 u88 88),Z2007,Z2007⟩,(R u90 Z2998 90),(R Z4214 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4624,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1268 90),Z5998,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2328,Z7349,Z2328,Z2328⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z450 65),Z5145,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1481,Z6248,Z1481,Z1481⟩,⟨(R u113 Z2533 113),(R (R Z7739 u34 34) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3602⟩,⟨⟨Z697,(R Z5275 u100 100),Z697,Z697⟩,⟨Z1765,(R Z6594 u118 118),Z1765,Z1765⟩,(R u63 Z2814 63),Z3858⟩,⟨⟨Z980,(R (R Z5668 u100 100) u112 112),Z980,Z980⟩,⟨(R u38 Z2044 38),Z6865,(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u127 Z3051 127),Z4250⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4688,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z6056,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u38 Z2353 38),(R (R Z7510 u88 88) u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u76 Z500 76),(R Z5183 u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u90 Z1532 90),Z6334,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2575 113),(R Z7767 u34 34),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3670⟩,⟨⟨(R u79 Z747 79),(R Z5303 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1837,Z6670,Z1837,Z1837⟩,Z2872,Z3882⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z5731,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2131,(R Z7108 u34 34),Z2131,Z2131⟩,(R u108 Z3113 108),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R Z5785 u100 100) u112 112),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u108 Z2175 108),(R (R Z7211 u82 82) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3194⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z5067,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R (R Z1418 u12 12) u26 26),Z6138,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R Z2397 u112 112),(R Z7633 u34 34),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3460⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5240,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6456 u34 34),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2669,Z3738⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5470 u100 100),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u38 Z1934 38),(R Z6761 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u113 Z2946 113),Z4180⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4550,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,Z5958,Z1200,Z1200⟩,⟨(R u108 Z2224 108),(R (R Z7256 u34 34) u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3248 127)⟩,⟨⟨Z406,Z5125,Z406,Z406⟩,⟨(R u76 Z1439 76),(R Z6202 u82 82),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2509 49),(R Z7689 u34 34),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3542⟩,⟨⟨Z669,Z5261,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6560 u34 34),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2706 49),Z3823⟩,⟨⟨Z967,(R Z5628 u112 112),Z967,Z967⟩,⟨Z2027,Z6826,Z2027,Z2027⟩,(R u90 Z3007 90),Z4226⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4640,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1318 90),Z6018,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2340,(R Z7395 u118 118),Z2340,Z2340⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z5153 u100 100) u112 112),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1494,Z6258,Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R (R Z7746 u34 34) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3615⟩,⟨⟨Z717,Z5289,Z717,Z717⟩,⟨Z1774,Z6616,Z1774,Z1774⟩,(R u127 Z2834 127),Z3862⟩,⟨⟨Z984,(R Z5704 u112 112),Z984,Z984⟩,⟨Z2083,(R (R Z6907 u34 34) u82 82),Z2083,Z2083⟩,(R u127 Z3063 127),Z4326⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4704,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1362,Z6068,Z1362,Z1362⟩,⟨(R u38 Z2359 38),(R (R Z7522 u34 34) u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3317⟩,⟨⟨(R u15 Z524 15),(R Z5189 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1536,(R Z6356 u88 88),Z1536,Z1536⟩,⟨(R u49 Z2598 49),(R Z7851 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3682⟩,⟨⟨(R u79 Z751 79),(R Z5309 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z6696 u118 118),Z1871,Z1871⟩,Z2883,Z4122⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z5737,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2136,(R Z7130 u34 34),Z2136,Z2136⟩,Z3119,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,Z5846,Z1141,Z1141⟩,⟨Z2179,(R Z7231 u82 82),Z2179,Z2179⟩,Z3209⟩,⟨⟨(R u79 Z340 79),Z5071,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1424 90),Z6158,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7644 u34 34),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3491⟩,⟨⟨(R u15 Z621 15),Z5245,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1617,Z6500,Z1617,Z1617⟩,Z2680,Z3759⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5503 u112 112),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 (R Z1946 u34 34) 38),Z6775,(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,(R u113 Z2956 113),Z4194⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4564 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1248,Z5968,Z1248,Z1248⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7313 u88 88),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z421 1),(R Z5134 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1464,(R Z6222 u82 82),Z1464,Z1464⟩,⟨(R u113 Z2525 113),(R (R Z7695 u34 34) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3553⟩,⟨⟨Z689,Z5265,Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6568 u34 34),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2739 113),Z3829⟩,⟨⟨Z972,(R Z5639 u112 112),Z972,Z972⟩,⟨(R u38 Z2031 38),(R Z6837 u118 118),(R u38 Z2031 38),(R u38 Z2031 38)⟩,Z3012,Z4234⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1326 90),Z6030,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2344,(R Z7449 u34 34),Z2344,Z2344⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z5168 u112 112),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1503,Z6278,Z1503,Z1503⟩,⟨(R u49 Z2542 49),(R (R Z7752 u34 34) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3619⟩,⟨⟨(R Z721 u80 80),Z5293,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1812 u100 100),(R Z6624 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u127 Z2846 127),Z3868⟩,⟨⟨Z988,(R (R Z5713 u100 100) u112 112),Z988,Z988⟩,⟨Z2108,(R Z6993 u34 34),Z2108,Z2108⟩,(R Z3092 u44 44),Z4344⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4716 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,Z6090,Z1369,Z1369⟩,⟨(R u38 Z2363 38),(R (R Z7527 u34 34) u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3325⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5209,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u86 Z1540 86),(R Z6372 u88 88),(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u113 Z2623 113),Z3697⟩,⟨⟨(R u79 Z755 79),(R Z5439 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,Z6708,Z1897,Z1897⟩,(R (R Z2907 u88 88) u118 118),Z4140⟩,⟨⟨(R Z1048 u22 22),(R Z5748 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2155,(R Z7136 u34 34),Z2155,Z2155⟩,(R u63 Z3140 63),(R Z4455 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4524,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1155,Z5852,Z1155,Z1155⟩,⟨Z2189,(R Z7245 u82 82),Z2189,Z2189⟩,(R Z3225 u118 118)⟩,⟨⟨(R u72 Z380 72),Z5095,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u90 Z1431 90),(R Z6174 u82 82),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7649 u34 34),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3498⟩,⟨⟨(R u79 Z646 79),Z5251,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,(R Z6540 u34 34),Z1629,Z1629⟩,Z2688,Z3763⟩,⟨⟨Z940,(R Z5598 u100 100),Z940,Z940⟩,⟨Z2001,(R Z6794 u88 88),Z2001,Z2001⟩,(R Z2987 u26 26),Z4206⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4576 u100 100) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1262 90),(R Z5990 u34 34),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2312,Z7336,Z2312,Z2312⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z441 65),Z5140,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,(R Z6232 u82 82),Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R Z7734 u34 34),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3582⟩,⟨⟨Z693,(R Z5270 u100 100),Z693,Z693⟩,⟨(R (R Z1760 u100 100) u102 102),Z6580,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R Z2750 u118 118),Z3842⟩,⟨⟨Z976,Z5650,Z976,Z976⟩,⟨Z2036,(R Z6844 u34 34),Z2036,Z2036⟩,(R u63 Z3025 63),Z4242⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4672,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z6038,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2349,(R (R Z7502 u34 34) u88 88),Z2349,Z2349⟩,(R u63 Z3274 63)⟩,⟨⟨(R u76 Z496 76),(R Z5174 u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6310 u34 34),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2548 49),(R Z7763 u34 34),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3654⟩,⟨⟨(R u15 Z728 15),Z5297,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R Z6648 u118 118),Z1817,Z1817⟩,(R u127 Z2852 127),Z3876⟩,⟨⟨Z1004,Z5725,Z1004,Z1004⟩,⟨Z2116,(R (R Z6999 u34 34) u118 118),Z2116,Z2116⟩,(R u108 Z3105 108),(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4732,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1390,Z6106,Z1390,Z1390⟩,⟨Z2367,(R Z7532 u88 88),Z2367,Z2367⟩,Z3412⟩,⟨⟨(R u79 Z555 79),Z5215,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6414,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,(R u113 Z2634 113),Z3716⟩,⟨⟨(R u15 Z768 15),(R Z5454 u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1920 u102 102),(R Z6731 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2912,Z4148⟩,⟨⟨(R u86 Z1057 86),Z5752,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2163 108),(R Z7184 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u127 Z3154 127),Z4468⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4484,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5773 u100 100),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2172,(R (R (R Z7205 u34 34) u82 82) u88 88),Z2172,Z2172⟩,(R u127 Z3166 127)⟩,⟨⟨(R u86 (R u72 Z285 72) 86),(R Z5063 u100 100),(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1401,(R Z6132 u34 34),Z1401,Z1401⟩,⟨Z2393,(R (R Z7562 u88 88) u118 118),Z2393,Z2393⟩,Z3454⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5236,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6446,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2665,Z3733⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5462,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1928 38),(R Z6753 u82 82),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u49 Z2930 49),Z4168⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4542,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1187,Z5872,Z1187,Z1187⟩,⟨(R u108 Z2217 108),(R (R Z7253 u34 34) u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5116,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z6196 u34 34) u82 82),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2477 u44 44),Z7675,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3525⟩,⟨⟨(R u79 Z658 79),Z5257,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6554 u34 34),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R Z2698 u100 100),Z3799⟩,⟨⟨Z964,(R (R Z5613 u100 100) u112 112),Z964,Z964⟩,⟨Z2009,(R Z6803 u88 88),Z2009,Z2009⟩,(R u90 Z3001 90),(R Z4216 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4628,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1287,Z6008,Z1287,Z1287⟩,⟨Z2330,(R Z7355 u34 34),Z2330,Z2330⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z452 65),Z5146,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,Z6252,Z1482,Z1482⟩,⟨(R u113 Z2534 113),(R Z7741 u34 34),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3603⟩,⟨⟨Z702,(R Z5276 u100 100),Z702,Z702⟩,⟨Z1770,(R Z6596 u118 118),Z1770,Z1770⟩,(R u63 Z2815 63),Z3859⟩,⟨⟨Z981,(R Z5671 u100 100),Z981,Z981⟩,⟨Z2047,Z6878,Z2047,Z2047⟩,(R u127 Z3056 127),Z4252⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z4692,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1341,(R Z6062 u34 34),Z1341,Z1341⟩,⟨Z2354,(R Z7513 u88 88),Z2354,Z2354⟩,(R u127 Z3297 127)⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z5186,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u90 Z1533 90),Z6338,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7768 u34 34) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3672⟩,⟨⟨(R u79 Z748 79),Z5304,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1840 u34 34) u44 44),Z6672,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,Z2875,Z3883⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z5734 u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2133,Z7115,Z2133,Z2133⟩,(R u108 Z3114 108),Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4500 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z5832 u112 112),Z1129,Z1129⟩,⟨(R u108 Z2176 108),(R (R Z7212 u82 82) u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3195⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z5068,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u90 Z1421 90),Z6140,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2398 u102 102) u112 112),Z7634,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3465⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5241,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6460,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2670,Z3739⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5485,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 Z1938 38),(R (R Z6762 u82 82) u118 118),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u113 Z2947 113),Z4184⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4552,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1205 u8 8) u22 22),(R Z5962 u82 82),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨Z2241,(R Z7275 u82 82),Z2241,Z2241⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z408 1),(R Z5128 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,(R Z6212 u82 82),Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z7690 u34 34),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3543⟩,⟨⟨Z671,Z5262,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6562 u34 34) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2707 49),Z3826⟩,⟨⟨Z969,(R Z5634 u112 112),Z969,Z969⟩,⟨Z2028,(R Z6827 u118 118),Z2028,Z2028⟩,(R u90 Z3009 90),Z4228⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4644,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1320 90),(R Z6022 u118 118),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2341,(R Z7424 u34 34),Z2341,Z2341⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z5154 u100 100),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1496,Z6260,Z1496,Z1496⟩,⟨(R u113 Z2539 113),(R Z7747 u34 34),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3616⟩,⟨⟨(R Z718 u80 80),Z5290,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1788,Z6618,Z1788,Z1788⟩,(R u127 Z2837 127),Z3863⟩,⟨⟨Z985,Z5707,Z985,Z985⟩,⟨Z2084,(R Z6948 u88 88),Z2084,Z2084⟩,Z3068,Z4328⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4708,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1363,Z6070,Z1363,Z1363⟩,⟨Z2360,(R (R Z7523 u34 34) u88 88),Z2360,Z2360⟩,Z3318⟩,⟨⟨(R u15 Z531 15),Z5190,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z6362 u34 34) u88 88),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,(R u49 Z2610 49),Z3683⟩,⟨⟨(R u79 Z752 79),Z5310,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1873 38),Z6700,(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z2884,Z4124⟩,⟨⟨Z1023,(R Z5739 u112 112),Z1023,Z1023⟩,⟨Z2142,(R Z7131 u34 34),Z2142,Z2142⟩,Z3124,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,(R Z5848 u112 112),Z1142,Z1142⟩,⟨Z2181,(R Z7234 u82 82),Z2181,Z2181⟩,Z3215⟩,⟨⟨(R u79 Z343 79),Z5072,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1426 76),(R Z6164 u118 118),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7645 u34 34),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3493⟩,⟨⟨(R u15 Z622 15),Z5246,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1623,(R Z6534 u34 34),Z1623,Z1623⟩,Z2682,Z3760⟩,⟨⟨Z917,(R Z5504 u112 112),Z917,Z917⟩,⟨(R u38 (R Z1950 u34 34) 38),Z6776,(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,(R u113 Z2958 113),Z4196⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4568 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1256 u26 26),Z5970,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z7316 u88 88),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z434 65),Z5135,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1468,(R (R Z6226 u82 82) u118 118),Z1468,Z1468⟩,⟨(R u113 Z2526 113),Z7720,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3555⟩,⟨⟨Z690,Z5266,Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6570,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2743 113),Z3830⟩,⟨⟨Z973,(R Z5647 u112 112),Z973,Z973⟩,⟨(R u38 Z2032 38),(R Z6839 u34 34),(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z3018,Z4236⟩⟩,⟨⟨⟨Z139,(R Z4660 u112 112),Z139,Z139⟩,⟨(R u90 Z1327 90),Z6032,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2345,(R Z7450 u34 34),Z2345,Z2345⟩,(R u63 Z3271 63)⟩,⟨⟨(R u76 Z486 76),Z5170,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1504,Z6282,Z1504,Z1504⟩,⟨(R u49 Z2543 49),(R Z7755 u34 34),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3620⟩,⟨⟨(R Z723 u80 80),(R Z5294 u112 112),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1813 u100 100),Z6638,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z2847 127),Z3873⟩,⟨⟨Z989,(R Z5714 u100 100),Z989,Z989⟩,⟨Z2109,(R Z6994 u34 34),Z2109,Z2109⟩,(R Z3094 u44 44),Z4348⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4720 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1381,Z6092,Z1381,Z1381⟩,⟨Z2364,(R (R Z7528 u34 34) u88 88),Z2364,Z2364⟩,Z3327⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5210,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u86 Z1541 86),(R Z6388 u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u113 Z2624 113),Z3703⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z5440,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨Z1911,(R Z6710 u118 118),Z1911,Z1911⟩,(R (R Z2908 u88 88) u118 118),Z4142⟩,⟨⟨(R u86 Z1051 86),(R Z5749 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z7174 u82 82) u88 88),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,(R u127 Z3151 127),(R Z4456 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4528,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1176 u88 88),(R Z5858 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2210 u44 44),(R (R Z7246 u82 82) u118 118),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3226⟩,⟨⟨(R u72 Z383 72),(R Z5098 u112 112),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z6178 u82 82) u88 88),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7650 u34 34) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3500⟩,⟨⟨(R u79 Z647 79),Z5253,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1630,(R Z6542 u34 34),Z1630,Z1630⟩,Z2691,Z3764⟩,⟨⟨Z948,Z5601,Z948,Z948⟩,⟨Z2002,(R Z6795 u88 88),Z2002,Z2002⟩,(R Z2989 u26 26),Z4208⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4580 u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u90 Z1264 90),(R Z5992 u34 34),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2318,Z7339,Z2318,Z2318⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z446 65),Z5141,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1473,(R Z6238 u88 88),Z1473,Z1473⟩,⟨(R u113 Z2530 113),(R Z7735 u34 34),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3589⟩,⟨⟨Z694,(R Z5272 u100 100),Z694,Z694⟩,⟨(R (R Z1761 u100 100) u102 102),Z6586,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u38 Z2767 38),Z3847⟩,⟨⟨Z977,(R Z5653 u100 100),Z977,Z977⟩,⟨Z2038,(R Z6845 u34 34),Z2038,Z2038⟩,(R u63 Z3037 63),Z4244⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4676,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u90 Z1337 90),Z6040,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u38 Z2350 38),(R Z7503 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z5175,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6312 u34 34),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2550 49),(R (R Z7764 u34 34) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3656⟩,⟨⟨(R u15 Z731 15),(R Z5299 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1824,Z6660,Z1824,Z1824⟩,Z2855,Z3878⟩,⟨⟨Z1005,(R Z5728 u112 112),Z1005,Z1005⟩,⟨Z2122,(R (R Z7043 u34 34) u82 82),Z2122,Z2122⟩,Z3108,Z4360⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5058,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1392,Z6108,Z1392,Z1392⟩,⟨(R u38 Z2368 38),(R Z7536 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3417⟩,⟨⟨(R u79 Z556 79),Z5216,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1545 90),Z6416,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u113 Z2635 113),Z3718⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5456,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1922 u102 102),(R Z6738 u34 34),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u49 Z2920 49),(R Z4150 u100 100)⟩,⟨⟨(R u86 Z1058 86),(R (R Z5764 u100 100) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2164 108),(R Z7185 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u127 Z3162 127),Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4488,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z5783 u100 100) u112 112),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u108 Z2173 108),(R (R Z7206 u82 82) u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3177⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z5065,(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1403,Z6134,Z1403,Z1403⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z7566 u88 88) u118 118),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3456⟩,⟨⟨(R u76 Z605 76),(R Z5237 u100 100),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6454 u34 34),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2666,Z3735⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5463,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1932 38),(R (R Z6754 u34 34) u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u49 Z2932 49),Z4172⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4544,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1189,(R Z5915 u34 34),Z1189,Z1189⟩,⟨(R u108 Z2218 108),(R (R Z7254 u34 34) u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5120,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u76 Z1437 76),(R Z6198 u82 82),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2478,Z7682,Z2478,Z2478⟩,Z3536⟩,⟨⟨(R u79 Z659 79),(R Z5258 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6556 u34 34),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R Z2699 u100 100),Z3800⟩,⟨⟨Z965,(R Z5615 u100 100),Z965,Z965⟩,⟨Z2024,Z6818,Z2024,Z2024⟩,(R u90 Z3004 90),Z4222⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1315 90),Z6014,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2331,Z7379,Z2331,Z2331⟩,Z3264⟩,⟨⟨Z455,Z5147,Z455,Z455⟩,⟨Z1490,(R Z6254 u34 34),Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R Z7742 u34 34),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3613⟩,⟨⟨Z704,Z5285,Z704,Z704⟩,⟨Z1772,Z6600,Z1772,Z1772⟩,(R u63 Z2823 63),Z3860⟩,⟨⟨Z982,Z5692,Z982,Z982⟩,⟨(R u72 Z2066 72),(R Z6884 u82 82),(R u72 Z2066 72),(R u72 Z2066 72)⟩,(R u127 Z3057 127),Z4320⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4696 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1343,(R Z6064 u34 34),Z1343,Z1343⟩,⟨(R u38 Z2356 38),(R Z7519 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u90 Z504 90),(R Z5187 u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u86 Z1534 86),(R Z6342 u118 118),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2594,Z7778,Z2594,Z2594⟩,Z3675⟩,⟨⟨(R u79 Z749 79),(R Z5307 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1843 u44 44),Z6690,(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2878,Z3884⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5735,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2134,Z7125,Z2134,Z2134⟩,(R u108 Z3116 108),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4504,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1130,(R Z5833 u112 112),Z1130,Z1130⟩,⟨(R u108 Z2177 108),(R Z7227 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3200⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z5069 u112 112),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u90 Z1422 90),Z6144,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2399 u102 102),Z7640,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3488⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5243 u112 112),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6494 u34 34),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2671,Z3756⟩,⟨⟨(R Z887 u22 22),Z5491,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1940 38),(R Z6765 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u113 Z2953 113),Z4186⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4560 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1208 u8 8) u22 22),(R Z5964 u82 82),(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z7308 u88 88),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z414 1),Z5130,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R Z6218 u82 82),Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R Z7693 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3546⟩,⟨⟨Z683,Z5263,Z683,Z683⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6564 u34 34) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2719 49),Z3827⟩,⟨⟨Z970,Z5635,Z970,Z970⟩,⟨Z2029,(R Z6829 u34 34),Z2029,Z2029⟩,(R u90 Z3010 90),Z4230⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4648,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1321 90),Z6026,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2342,(R Z7444 u34 34),Z2342,Z2342⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5156 u100 100),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1497,Z6270,Z1497,Z1497⟩,⟨(R u113 Z2540 113),(R Z7750 u34 34),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3617⟩,⟨⟨(R Z719 u80 80),Z5291,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1789,Z6620,Z1789,Z1789⟩,(R u127 Z2840 127),Z3864⟩,⟨⟨Z986,(R Z5709 u100 100),Z986,Z986⟩,⟨Z2095,(R (R Z6949 u34 34) u88 88),Z2095,Z2095⟩,Z3071,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4712 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1364,Z6072,Z1364,Z1364⟩,⟨Z2361,(R (R Z7524 u34 34) u88 88),Z2361,Z2361⟩,Z3320⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5191,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 Z1538 90),(R (R Z6364 u34 34) u88 88),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u113 Z2621 113),Z3684⟩,⟨⟨(R u79 Z753 79),Z5312,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,(R Z6704 u118 118),Z1885,Z1885⟩,Z2891,Z4130⟩,⟨⟨(R Z1045 u22 22),Z5742,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2143,(R Z7133 u34 34),Z2143,Z2143⟩,(R u63 Z3127 63),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4514 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1153,(R Z5849 u112 112),Z1153,Z1153⟩,⟨Z2182,(R Z7235 u82 82),Z2182,Z2182⟩,Z3222⟩,⟨⟨(R u79 Z344 79),Z5090,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u76 Z1428 76),(R Z6170 u82 82),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7646 u34 34),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3495⟩,⟨⟨(R u15 Z634 15),Z5247,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1624,(R Z6536 u34 34),Z1624,Z1624⟩,Z2684,Z3761⟩,⟨⟨Z922,(R Z5505 u112 112),Z922,Z922⟩,⟨Z1977,(R Z6777 u118 118),Z1977,Z1977⟩,Z2965,Z4202⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4572 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1259 u26 26),(R Z5974 u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,(R Z7317 u88 88),Z2295,Z2295⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z437 65),Z5136,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1469,(R (R Z6228 u82 82) u118 118),Z1469,Z1469⟩,⟨(R u113 Z2527 113),Z7731,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3572⟩,⟨⟨Z691,Z5267,Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6572,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2744 113),Z3831⟩,⟨⟨Z974,(R Z5648 u112 112),Z974,Z974⟩,⟨(R u38 Z2033 38),(R Z6841 u34 34),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u63 Z3019 63),(R Z4238 u112 112)⟩⟩,⟨⟨⟨Z141,Z4664,Z141,Z141⟩,⟨(R u90 Z1333 90),(R Z6034 u82 82),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2347,Z7471,Z2347,Z2347⟩,(R u63 Z3272 63)⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z5171,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1510,Z6290,Z1510,Z1510⟩,⟨(R u49 Z2545 49),(R Z7756 u34 34),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3642⟩,⟨⟨(R u15 Z726 15),Z5295,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1814 u100 100),Z6640,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z2849 127),Z3874⟩,⟨⟨Z990,(R Z5715 u100 100),Z990,Z990⟩,⟨Z2110,(R Z6997 u34 34),Z2110,Z2110⟩,(R Z3096 u44 44),Z4352⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4724,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,(R Z6096 u118 118),Z1388,Z1388⟩,⟨(R u38 Z2365 38),(R (R (R Z7529 u34 34) u88 88) u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3352⟩,⟨⟨(R u79 Z550 79),Z5211,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1542,(R Z6410 u34 34),Z1542,Z1542⟩,(R u113 Z2632 113),Z3706⟩,⟨⟨(R u15 Z761 15),Z5447,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),Z6713,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R (R Z2909 u88 88) u118 118),Z4144⟩,⟨⟨(R u86 Z1052 86),Z5750,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z7176 u82 82),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,(R u127 Z3152 127),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4532,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1177 u88 88),(R Z5865 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2211 u44 44),(R (R Z7248 u34 34) u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u72 Z386 72),Z5099,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u90 Z1433 90),(R (R Z6180 u82 82) u88 88),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7651 u34 34),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3501⟩,⟨⟨(R u79 Z648 79),(R Z5254 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1631,(R Z6544 u34 34),Z1631,Z1631⟩,(R Z2694 u100 100),Z3765⟩,⟨⟨Z949,(R Z5604 u112 112),Z949,Z949⟩,⟨Z2004,(R (R Z6796 u34 34) u88 88),Z2004,Z2004⟩,(R Z2990 u26 26),Z4210⟩⟩,⟨⟨⟨Z88,(R Z4584 u100 100),Z88,Z88⟩,⟨(R u90 Z1265 90),Z5994,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2319,Z7340,Z2319,Z2319⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z447 65),Z5142,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,Z6242,Z1478,Z1478⟩,⟨(R u113 Z2531 113),(R Z7737 u34 34),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3595⟩,⟨⟨Z695,(R (R Z5273 u100 100) u112 112),Z695,Z695⟩,⟨(R Z1762 u100 100),Z6588,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2775 u22 22),Z3848⟩,⟨⟨Z978,Z5656,Z978,Z978⟩,⟨(R u38 Z2041 38),(R (R Z6846 u34 34) u118 118),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u127 Z3045 127),Z4246⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4680 u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6042,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2351,(R Z7505 u88 88),Z2351,Z2351⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z498 76),Z5176,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u90 Z1527 90),Z6316,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2569 113),(R Z7765 u34 34),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3658⟩,⟨⟨(R u15 Z735 15),Z5300,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1825,Z6662,Z1825,Z1825⟩,Z2859,Z3880⟩,⟨⟨Z1006,Z5729,Z1006,Z1006⟩,⟨Z2125,(R Z7084 u88 88),Z2125,Z2125⟩,(R u108 Z3111 108),Z4364⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5060,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1393,Z6110,Z1393,Z1393⟩,⟨Z2380,(R Z7542 u88 88),Z2380,Z2380⟩,Z3418⟩,⟨⟨(R u79 Z557 79),(R Z5218 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,Z6418,Z1553,Z1553⟩,(R u113 Z2636 113),Z3719⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5457,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R Z6748 u82 82),Z1923,Z1923⟩,(R u49 Z2921 49),(R Z4152 u100 100)⟩,⟨⟨Z1075,(R Z5765 u100 100),Z1075,Z1075⟩,⟨(R u108 Z2165 108),(R (R Z7186 u82 82) u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3163 127),Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4492,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5784 u100 100) u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u108 Z2174 108),(R (R Z7208 u82 82) u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3182⟩,⟨⟨(R u15 Z320 15),Z5066,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1412,Z6136,Z1412,Z1412⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7590 u34 34),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3458⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5239,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6455 u34 34),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2667,Z3737⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5469 u100 100) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1933 38),(R Z6760 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u113 Z2943 113),(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1191,Z5954,Z1191,Z1191⟩,⟨(R u108 Z2223 108),(R (R (R Z7255 u34 34) u82 82) u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z5123 u112 112),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1438,(R Z6200 u82 82),Z1438,Z1438⟩,⟨(R Z2479 u44 44),(R Z7688 u34 34),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3539⟩,⟨⟨(R u79 Z660 79),Z5260,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,(R Z6558 u34 34),Z1659,Z1659⟩,Z2700,Z3813⟩,⟨⟨Z966,(R Z5616 u100 100),Z966,Z966⟩,⟨Z2025,(R Z6819 u34 34),Z2025,Z2025⟩,(R u90 Z3006 90),Z4224⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4636 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1317 90),Z6016,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2339,Z7380,Z2339,Z2339⟩,(R u63 Z3265 63)⟩,⟨⟨Z459,(R Z5150 u100 100),Z459,Z459⟩,⟨Z1493,(R Z6256 u34 34),Z1493,Z1493⟩,⟨(R u113 Z2536 113),(R Z7744 u34 34),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3614⟩,⟨⟨Z716,(R Z5288 u112 112),Z716,Z716⟩,⟨Z1773,Z6604,Z1773,Z1773⟩,(R u63 Z2826 63),Z3861⟩,⟨⟨Z983,(R Z5703 u112 112),Z983,Z983⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6887 u88 88),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,(R u127 Z3062 127),Z4322⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4700,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1355,Z6066,Z1355,Z1355⟩,⟨(R u38 Z2357 38),(R (R Z7520 u88 88) u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R Z3316 u112 112)⟩,⟨⟨Z512,(R Z5188 u112 112),Z512,Z512⟩,⟨(R u86 Z1535 86),Z6346,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2597 49),Z7799,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3680⟩,⟨⟨(R u79 Z750 79),(R Z5308 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1844 u34 34) u44 44),Z6692,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,Z2880,Z3885⟩,⟨⟨(R Z1021 u88 88),Z5736,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2135,(R Z7128 u34 34),Z2135,Z2135⟩,(R u108 Z3117 108),(R Z4432 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4508,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1133,(R Z5843 u112 112),Z1133,Z1133⟩,⟨(R u108 Z2178 108),(R (R Z7228 u34 34) u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3201⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z5070,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z6156,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7643 u34 34),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3489⟩,⟨⟨Z618,Z5244,Z618,Z618⟩,⟨Z1606,(R Z6496 u34 34),Z1606,Z1606⟩,Z2678,Z3758⟩,⟨⟨(R Z888 u26 26),Z5493,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1944 38),Z6767,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u113 Z2955 113),Z4188⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4562 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1235,Z5966,Z1235,Z1235⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7311 u88 88),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z415 1),Z5131,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1456,(R Z6220 u82 82),Z1456,Z1456⟩,⟨(R u49 Z2524 49),(R Z7694 u34 34),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3547⟩,⟨⟨Z688,(R Z5264 u112 112),Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6566 u34 34),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2738 113),Z3828⟩,⟨⟨Z971,Z5636,Z971,Z971⟩,⟨Z2030,Z6836,Z2030,Z2030⟩,(R u90 Z3011 90),Z4232⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4652,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1324 90),Z6028,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2343,(R Z7446 u34 34),Z2343,Z2343⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z484 u26 26),Z5165,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1500,Z6272,Z1500,Z1500⟩,⟨Z2541,(R Z7751 u34 34),Z2541,Z2541⟩,Z3618⟩,⟨⟨(R Z720 u80 80),Z5292,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1809,(R Z6622 u118 118),Z1809,Z1809⟩,(R u127 Z2841 127),Z3866⟩,⟨⟨Z987,(R Z5710 u100 100),Z987,Z987⟩,⟨Z2107,(R Z6972 u34 34),Z2107,Z2107⟩,Z3086,Z4340⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4715 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1366,Z6088,Z1366,Z1366⟩,⟨(R u38 Z2362 38),(R (R Z7525 u34 34) u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3324⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5192,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 Z1539 90),(R Z6368 u88 88),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u113 Z2622 113),Z3686⟩,⟨⟨(R u79 Z754 79),Z5436,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1891,Z6706,Z1891,Z1891⟩,Z2902,Z4132⟩,⟨⟨(R Z1046 u22 22),(R Z5747 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2146,(R Z7134 u34 34),Z2146,Z2146⟩,(R u63 Z3128 63),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4516 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1154,Z5850,Z1154,Z1154⟩,⟨Z2187,(R (R Z7236 u82 82) u118 118),Z2187,Z2187⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 Z346 79),Z5091,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1430 76),(R Z6172 u82 82),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7648 u34 34),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3496⟩,⟨⟨(R u79 Z645 79),(R Z5248 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1628,(R Z6538 u34 34),Z1628,Z1628⟩,Z2686,Z3762⟩,⟨⟨Z939,(R Z5594 u112 112),Z939,Z939⟩,⟨Z1999,(R Z6783 u34 34),Z1999,Z1999⟩,Z2977,Z4204⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4574 u100 100) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1260 u26 26),Z5978,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,(R Z7333 u34 34),Z2300,Z2300⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z440 65),(R Z5138 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,(R Z6230 u82 82),Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R Z7733 u34 34),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3575⟩,⟨⟨Z692,(R Z5269 u100 100),Z692,Z692⟩,⟨(R (R Z1759 u100 100) u102 102),Z6576,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u113 Z2745 113),Z3832⟩,⟨⟨Z975,(R Z5649 u112 112),Z975,Z975⟩,⟨Z2035,(R Z6842 u34 34),Z2035,Z2035⟩,(R u63 Z3024 63),(R Z4240 u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4668,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z6036 u82 82),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2348,(R Z7486 u118 118),Z2348,Z2348⟩,(R u63 Z3273 63)⟩,⟨⟨(R u76 Z489 76),Z5173,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1516,Z6292,Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R Z7758 u34 34),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3652⟩,⟨⟨(R u15 Z727 15),Z5296,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1815 u100 100),Z6642,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z2850 127),Z3875⟩,⟨⟨Z995,(R Z5716 u100 100),Z995,Z995⟩,⟨Z2115,(R Z6998 u34 34),Z2115,Z2115⟩,Z3099,(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4728,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1389,(R Z6102 u82 82),Z1389,Z1389⟩,⟨(R u38 Z2366 38),(R (R Z7530 u34 34) u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3357⟩,⟨⟨(R u79 Z551 79),(R Z5212 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z6412 u34 34),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,(R u113 Z2633 113),Z3710⟩,⟨⟨(R u15 Z762 15),Z5451,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),(R Z6714 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z2911 u88 88) u118 118),Z4146⟩,⟨⟨(R u86 Z1053 86),Z5751,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z7181 u82 82),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,(R u127 Z3153 127),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4536,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1179 u88 88),(R Z5869 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z7249 u34 34) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u72 Z392 72),Z5100,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R Z6188 u82 82),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R Z2475 u44 44),Z7657,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3510⟩,⟨⟨(R u79 Z656 79),Z5255,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6546 u34 34),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R Z2696 u100 100),Z3774⟩,⟨⟨Z951,Z5607,Z951,Z951⟩,⟨Z2006,(R Z6797 u88 88),Z2006,Z2006⟩,(R u90 Z2995 90),Z4212⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4588 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1267 90),Z5996,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2326,(R Z7341 u118 118),Z2326,Z2326⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z449 65),(R Z5144 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1479,Z6244,Z1479,Z1479⟩,⟨(R u113 Z2532 113),(R Z7738 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3596⟩,⟨⟨Z696,(R Z5274 u100 100),Z696,Z696⟩,⟨(R Z1763 u102 102),Z6590,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2806,Z3854⟩,⟨⟨Z979,(R Z5659 u112 112),Z979,Z979⟩,⟨(R u38 Z2042 38),(R Z6847 u34 34),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u127 Z3049 127),Z4248⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4684,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6050,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2352,(R Z7509 u88 88),Z2352,Z2352⟩,(R u127 Z3294 127)⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z5177,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6318,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2570 113),(R (R Z7766 u34 34) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3666⟩,⟨⟨(R u15 Z741 15),Z5302,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1828,Z6664,Z1828,Z1828⟩,Z2866,Z3881⟩,⟨⟨Z1016,Z5730,Z1016,Z1016⟩,⟨Z2130,(R (R Z7085 u34 34) u88 88),Z2130,Z2130⟩,Z3112,Z4366⟩⟩,⟨⟨⟨Z247,Z5061,Z247,Z247⟩,⟨Z1394,Z6124,Z1394,Z1394⟩,⟨Z2381,(R Z7549 u88 88),Z2381,Z2381⟩,Z3451⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5220,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6426,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2647,Z3721⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5460 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1926 38),(R (R Z6750 u82 82) u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u49 Z2927 49),Z4160⟩,⟨⟨(R u86 Z1110 86),(R Z5771 u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2166 108),(R (R Z7203 u82 82) u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3164 127),(R Z4474 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22201 ok22201)
