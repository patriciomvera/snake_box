import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s23199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864770298930003984) (lf 57349) (lf 57349)) (node (lf 892971) (lf 81371108990996) (lf 892971) (lf 892971)) (node (lf 51132727140365) (lf 7748380189865518874644) (lf 51132727140365) (lf 51132727140365)) (lf 16980599003)) (node (node (lf 11476885643) (lf 100061329932328) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740181) (lf 1004413780866187334) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733439179) (lf 1044926380263669798) (lf 121510733439179) (lf 121510733439179)) (lf 3219847)) (node (node (lf 12282159251) (lf 9298023806540972556346) (lf 12282159251) (lf 12282159251)) (node (lf 4362575931) (lf 747672312182259720) (lf 4362575931) (lf 4362575931)) (node (lf 958565) (lf 8560235107285029503032) (lf 958565) (lf 958565)) (lf 3211591)) (node (node (lf 86441664369572614215221262) (lf 122604673400840) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565911115702338) (lf 828755793682972684) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 62129856913489) (lf 1098993765584830546) (lf 62129856913489) (lf 62129856913489)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 9664380944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 1004403883382341674) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717255) (lf 828743702544842772) (lf 131405532717255) (lf 131405532717255)) (lf 139105067245757)) (node (node (lf 11745239183) (lf 112158239719464) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 122610311200848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 93465736773674) (lf 68725718605901) (lf 68725718605901)) (lf 3293461)) (node (node (lf 1515681) (lf 8855365009061525962828) (lf 1515681) (lf 1515681)) (node (lf 8389107765) (lf 9002839845076273135624) (lf 8389107765) (lf 8389107765)) (node (lf 16577781959) (lf 990895278289190972) (lf 16577781959) (lf 16577781959)) (lf 3277139)) (node (node (lf 2214830097) (lf 74774039224328) (lf 2214830097) (lf 2214830097)) (node (lf 1035941177349128326) (lf 882806686598234124) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16443662547) (lf 837759151358033948))) (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (node (lf 63225610018867) (lf 1004406083345154104) (lf 63225610018867) (lf 63225610018867)) (node (lf 63227757764691) (lf 945837292856688660) (lf 63227757764691) (lf 63227757764691)) (lf 1007727)) (node (node (lf 5570453523) (lf 7084369478396991160372) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136309) (lf 127558314983528) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553297944732) (lf 945853783786258482) (lf 138553297944732) (lf 138553297944732)) (lf 3211559)) (node (node (lf 8043618171440365453450) (lf 113255469711438) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671898730652) (lf 74774039101448) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925227) (lf 8560235113882099269700) (lf 1925227) (lf 1925227)) (lf 3195235)) (node (node (lf 30239724216359) (lf 122608834625548) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385855918146) (lf 1098981670956531724) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 112434528969722038816768052) (lf 12483584058))) (node (node (node (lf 7305658333200028598407) (lf 981870486714220572) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538930286643) (lf 122608163848252) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158341) (lf 9002839861568947552294) (lf 64327135158341) (lf 64327135158341)) (lf 1958111)) (node (node (lf 10182981046450943836164) (lf 12080578612) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648939) (lf 6567707497755597504520) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 9002857885863061717048) (lf 1876131) (lf 1876131)) (lf 3522875)) (node (node (lf 121508719763613) (lf 16912449620) (lf 121508719763613) (lf 121508719763613)) (node (lf 11806492703664705568800) (lf 909808493555515404) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8389501005) (lf 990902975944425546) (lf 8389501005) (lf 8389501005)) (lf 3441009)) (node (node (lf 3825541129) (lf 1004393986301149204) (lf 3825541129) (lf 3825541129)) (node (lf 8634058124478159274122) (lf 115454224498700) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577781943) (lf 702640712344371216)))) (node (node (node (node (lf 90119) (lf 112159850332176) (lf 90119) (lf 90119)) (node (lf 499725) (lf 1004403883113906214) (lf 499725) (lf 499725)) (node (lf 59928551661581) (lf 765693305882492948) (lf 59928551661581) (lf 59928551661581)) (lf 16846250203)) (node (node (lf 1140957195) (lf 864793387331960872) (lf 1140957195) (lf 1140957195)) (node (lf 134702322573461) (lf 1044943972181205062) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139035) (lf 7231952432688632627242) (lf 138003542139035) (lf 138003542139035)) (lf 3178761)) (node (node (lf 1237141) (lf 112163071557696) (lf 1237141) (lf 1237141)) (node (lf 33539064504349) (lf 801715505831755784) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443547845) (lf 9003002001051137835064) (lf 16443547845) (lf 16443547845)) (lf 3342663)) (node (node (lf 1564833) (lf 1004403881100640264) (lf 1564833) (lf 1564833)) (node (lf 97926681115943859833552900) (lf 93463857414156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13577380161132323242064) (lf 3416479))) (node (node (node (lf 73733) (lf 131951059927056) (lf 73733) (lf 73733)) (node (lf 12953444497) (lf 1099000916034355242) (lf 12953444497) (lf 12953444497)) (node (lf 1071978770998050958) (lf 9002857866071852417044) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 141304224522429)) (node (node (lf 11745222791) (lf 8053751848) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 990907373118521426) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995575837) (lf 9003001993354556440618) (lf 51132995575837) (lf 51132995575837)) (lf 3473693)) (node (node (lf 3959660571) (lf 1080976068271833164) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 8560136001704948105224) (lf 106115557187741) (lf 106115557187741)) (node (lf 1908841) (lf 9002956967253887303740) (lf 1908841) (lf 1908841)) (lf 3490135)) (node (node (lf 10805813393) (lf 122605478772748) (lf 10805813393) (lf 10805813393)) (node (lf 1908935) (lf 990893079265738764) (lf 1908935) (lf 1908935)) (lf 16846315731) (lf 112161125400616))) (node (node (node (lf 4764803079) (lf 7527109337371195686940) (lf 4764803079) (lf 4764803079)) (node (lf 102816619602099) (lf 122607895183416) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438002440724053245970) (lf 1044916484659019796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 909407)) (node (node (lf 12013707411) (lf 9297996781644673400884) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 747672307484426248) (lf 35737953542185) (lf 35737953542185)) (node (lf 778327) (lf 8117513246216660074546) (lf 778327) (lf 778327)) (lf 3162419)) (node (node (lf 51131384569877) (lf 13825130574) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 945830695786921992) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 1044942872938086468) (lf 16040943819) (lf 16040943819)) (lf 3506535)) (node (node (lf 127005875364007) (lf 14965932044) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 990899676335603724) (lf 120410416455883) (lf 120410416455883)) (lf 139104664461493) (lf 13691543628))) (node (node (node (lf 1188959098322862084) (lf 119857237147676) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4094074931) (lf 909834883244310596) (lf 4094074931) (lf 4094074931)) (node (lf 51132995510293) (lf 846767996659007526) (lf 51132995510293) (lf 51132995510293)) (lf 8658067577)) (node (node (lf 10182981059645553156100) (lf 105565330604086) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001394393259) (lf 666607517010395144) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 8560172056890246201400) (lf 1990891) (lf 1990891)) (lf 3440961)) (node (node (lf 8117414157133615939732) (lf 16912449622) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953526433) (lf 1044916484389896204) (lf 12953526433) (lf 12953526433)) (node (lf 7584210991) (lf 115455969345616) (lf 7584210991) (lf 7584210991)) (lf 3539313)) (node (node (lf 1400875) (lf 1004403881905946644) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 134148203872268) (lf 59928820162635) (lf 59928820162635)) (lf 66528306077753) (lf 810727101253877776)))) (node (node (node (node (lf 1138821) (lf 927820693713305616) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 122606687223846) (lf 1433647) (lf 1433647)) (node (lf 120960038027460) (lf 801722102901522452) (lf 120960038027460) (lf 120960038027460)) (lf 2072701)) (node (node (lf 5167620109) (lf 12482723880) (lf 5167620109) (lf 5167620109)) (node (lf 134702859460757) (lf 122609103142986) (lf 134702859460757) (lf 134702859460757)) (node (lf 8191345281055680184474) (lf 7231970447087142141994) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440907)) (node (node (lf 10805747849) (lf 12885590080) (lf 10805747849) (lf 10805747849)) (node (lf 68723570860061) (lf 7231952413996934955016) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 882808886426894396) (lf 7047274535) (lf 7047274535)) (lf 3293515)) (node (node (lf 1564827) (lf 891787499385962504) (lf 1564827) (lf 1564827)) (node (lf 1026932878448541828) (lf 93465736462348) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17248952553) (lf 3539325))) (node (node (node (lf 4630618117) (lf 864776894657396764) (lf 4630618117) (lf 4630618117)) (node (lf 12886327440) (lf 1004411580500721714) (lf 12886327440) (lf 12886327440)) (node (lf 62127843434513) (lf 9002893894868871446548) (lf 62127843434513) (lf 62127843434513)) (lf 1153060609606779068)) (node (node (lf 1187857) (lf 16107044904) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 122609640243282) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839352759550854397980) (lf 828760193340211250) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3490079)) (node (node (lf 10537361547) (lf 13690912844) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 8117450172732132589576) (lf 139100906021021) (lf 139100906021021)) (node (lf 108807751488355205487820840) (lf 1098981670956924988) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3440987)) (node (node (lf 1368227) (lf 97862910623756) (lf 1368227) (lf 1368227)) (node (lf 1613961) (lf 882808885621522444) (lf 1613961) (lf 1613961)) (lf 2007157) (lf 837769597188259894))) (node (node (node (lf 10134560903) (lf 7527136358968959959068) (lf 10134560903) (lf 10134560903)) (node (lf 133603213615283) (lf 122607895412792) (lf 133603213615283) (lf 133603213615283)) (node (lf 133055538421954) (lf 765703203366191142) (lf 133055538421954) (lf 133055538421954)) (lf 2105583)) (node (node (lf 12013756563) (lf 918833285667848244) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719541) (lf 882780298318807048) (lf 106115288719541) (lf 106115288719541)) (node (lf 843877) (lf 1044932977333436466) (lf 843877) (lf 843877)) (lf 3359031)) (node (node (lf 85837127663781805736280076) (lf 131955220676686) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 9003001974662858768392) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 1044943972181082182) (lf 15772246187) (lf 15772246187)) (lf 3228009)) (node (node (lf 1035927981061849222) (lf 122610311200780) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221707) (lf 990900775847247884) (lf 120410282221707) (lf 120410282221707)) (lf 134706416615604) (lf 1335382))) (node (node (node (lf 1122439) (lf 819754091852234792) (lf 1122439) (lf 1122439)) (node (lf 4094107701) (lf 1004418178778546244) (lf 4094107701) (lf 4094107701)) (node (lf 12618104422856248672326) (lf 891803991053746214) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8658034753)) (node (node (lf 12147990677) (lf 927841584434233398) (lf 12147990677) (lf 12147990677)) (node (lf 138001260109979) (lf 666607518889443336) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315726437) (lf 891813888537444408) (lf 7315726437) (lf 7315726437)) (lf 3547567)) (node (node (lf 270363) (lf 16912449656) (lf 270363) (lf 270363)) (node (lf 581699) (lf 828753594659684364) (lf 581699) (lf 581699)) (node (lf 16175194319) (lf 1098999263142838352) (lf 16175194319) (lf 16175194319)) (lf 3252619)) (node (node (lf 129204361715851) (lf 891794096455729172) (lf 129204361715851) (lf 129204361715851)) (node (lf 42336231399437) (lf 1044956066809085964) (lf 42336231399437) (lf 42336231399437)) (lf 13872496543863466164280) (lf 9664004112)))) (node (node (node (node (lf 1204359) (lf 9664364560) (lf 1204359) (lf 1204359)) (node (lf 11745452175) (lf 105014501408806) (lf 11745452175) (lf 11745452175)) (node (lf 14765629636) (lf 7231952420594004721684) (lf 14765629636) (lf 14765629636)) (lf 114852675792889672658419772)) (node (node (lf 5301739535) (lf 12885426216) (lf 5301739535) (lf 5301739535)) (node (lf 1098981675520925844) (lf 111057922941002) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1810525) (lf 8560172049193664806954) (lf 1810525) (lf 1810525)) (lf 3490065)) (node (node (lf 1220745) (lf 131954281152576) (lf 1220745) (lf 1220745)) (node (lf 4362575901) (lf 7748461248061741924360) (lf 4362575901) (lf 4362575901)) (node (lf 16577798375) (lf 9002893916859104002108) (lf 16577798375) (lf 16577798375)) (lf 3260753)) (node (node (lf 1826967) (lf 1004418174752014344) (lf 1826967) (lf 1826967)) (node (lf 12027736546106338197510) (lf 990889780730806284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7852679219) (lf 3539327))) (node (node (node (lf 10000343173) (lf 6862999529118679597084) (lf 10000343173) (lf 10000343173)) (node (lf 131954281660560) (lf 1004423675128807474) (lf 131954281660560) (lf 131954281660560)) (node (lf 12396716465226540220432) (lf 81371108868116) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1056887)) (node (node (lf 87970662170760) (lf 98967723868206) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653868811560468630) (lf 122610311331932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 9002857882564526833714) (lf 139103053766813) (lf 139103053766813)) (lf 3260709)) (node (node (lf 14698111123) (lf 131955086458956) (lf 14698111123) (lf 14698111123)) (node (lf 139100905971869) (lf 909801898767892488) (lf 139100905971869) (lf 139100905971869)) (node (lf 13282196226605860028456) (lf 990899676335702084) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3277149)) (node (node (lf 335877) (lf 122608163454988) (lf 335877) (lf 335877)) (node (lf 1663051) (lf 945859281344233484) (lf 1663051) (lf 1663051)) (lf 66528305913909) (lf 981884785264377910))) (node (node (node (lf 13355835527) (lf 918820091528314908) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 1004413780195098684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970752647314) (lf 7231952430489609371686) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2056431)) (node (node (lf 1220629) (lf 12080283700) (lf 1220629) (lf 1220629)) (node (lf 105565532897460) (lf 945830694041518088) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892581) (lf 7748479288848530505784) (lf 1892581) (lf 1892581)) (lf 3522871)) (node (node (lf 121506572230805) (lf 14630469716) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806208975238779568160) (lf 828743699054886924) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742797) (lf 1044943972449714246) (lf 7315742797) (lf 7315742797)) (lf 3195245)) (node (node (lf 7046766631) (lf 14966161420) (lf 7046766631) (lf 7046766631)) (node (lf 8634058124478226456770) (lf 990902974870536204) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 8121147479) (lf 1335416))) (node (node (node (lf 5033271307) (lf 12080021544) (lf 5033271307) (lf 5033271307)) (node (lf 4094074901) (lf 107759388057668) (lf 4094074901) (lf 4094074901)) (node (lf 51133398278219) (lf 91266713518118) (lf 51133398278219) (lf 51133398278219)) (lf 17248952513)) (node (node (lf 5838921751) (lf 138550679928886) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 6936723444023752441864) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 1044936275599687736) (lf 7852630117) (lf 7852630117)) (lf 3260741)) (node (node (lf 778267) (lf 122608834625599) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 909818389160312844) (lf 1630403) (lf 1630403)) (node (lf 16040714415) (lf 990907373990936658) (lf 16040714415) (lf 16040714415)) (lf 3449251)) (node (node (lf 1053944578863022218) (lf 1004418175557320724) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132727140421) (lf 1099005860212703244) (lf 51132727140421) (lf 51132727140421)) (lf 8389615675) (lf 7600869285471334072336))))) (node (node (node (node (node (lf 90117) (lf 105562780467216) (lf 90117) (lf 90117)) (node (lf 4093992973) (lf 122605479493652) (lf 4093992973) (lf 4093992973)) (node (lf 59928820162573) (lf 8560036929110215540756) (lf 59928820162573) (lf 59928820162573)) (lf 16980598971)) (node (node (lf 13624369291) (lf 981884780365135912) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025331) (lf 122608834707526) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139091) (lf 9003056034351061729318) (lf 138003542139091) (lf 138003542139091)) (lf 3285391)) (node (node (lf 12282159239) (lf 12482953274) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 9002758780282980319240) (lf 35738222026781) (lf 35738222026781)) (node (lf 827461) (lf 945857084065988664) (lf 827461) (lf 827461)) (lf 3227975)) (node (node (lf 1319067) (lf 1004384089891045384) (lf 1319067) (lf 1319067)) (node (lf 11953868503918561476612) (lf 846770192460890124) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129722695761) (lf 1044956067077619804) (lf 62129722695761) (lf 62129722695761)) (lf 3219847))) (node (node (node (lf 1089541) (lf 1080943082923016208) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 1004410480452206634) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 9002839851673342902292) (lf 113813078204559) (lf 113813078204559)) (lf 139105067049149)) (node (node (lf 13892722831) (lf 1135019264605519912) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 7248535632) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398229021) (lf 945849387484594218) (lf 51133398229021) (lf 51133398229021)) (lf 3326229)) (node (node (lf 1515657) (lf 112155958083660) (lf 1515657) (lf 1515657)) (node (lf 68723570810909) (lf 846751502105542664) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 103361341423676) (lf 16577781927) (lf 16577781927)) (lf 3490133)) (node (node (lf 4362346525) (lf 122604674187272) (lf 4362346525) (lf 4362346525)) (node (lf 1630405) (lf 891813885987192844) (lf 1630405) (lf 1630405)) (lf 16443662515) (lf 864780749122306076))) (node (node (node (lf 1006706695) (lf 9297969746852769595420) (lf 1006706695) (lf 1006706695)) (node (lf 11289920815357227335731) (lf 1004410481391730744) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 63228026216531) (lf 9002956945263654748180) (lf 63228026216531) (lf 63228026216531)) (lf 1007711)) (node (node (lf 82814444134824463330082835) (lf 100067638165556) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953558569) (lf 134148204101727) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553297830044) (lf 1044932977064804402) (lf 138553297830044) (lf 138553297830044)) (lf 3309863)) (node (node (lf 1286173) (lf 981897974504915022) (lf 1286173) (lf 1286173)) (node (lf 1135011022429913244) (lf 1098953083654373384) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315742795) (lf 9002956971651933814852) (lf 7315742795) (lf 7315742795)) (lf 3260771)) (node (node (lf 10847144907794660253702) (lf 111057050353676) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99739700883462732043010058) (lf 909834881834975244) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 112434676543674628493180980) (lf 1135009371618508858))) (node (node (node (lf 1122313) (lf 10469670940) (lf 1122313) (lf 1122313)) (node (lf 3825639475) (lf 1099000917242314812) (lf 3825639475) (lf 3825639475)) (node (lf 46734814781461) (lf 846767994779959334) (lf 46734814781461) (lf 46734814781461)) (lf 1958079)) (node (node (lf 10182981059645553156114) (lf 138550545711156) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 103916399648923) (lf 6789068426640514777096) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 882806687403638840) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 121508719730837) (lf 14630469718) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559225) (lf 81369229328396) (lf 12953559225) (lf 12953559225)) (node (lf 110016824881924623630630988) (lf 1044946171472969802) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3457393)) (node (node (lf 7046897705) (lf 801722103908155412) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 120952453726220) (lf 1679437) (lf 1679437)) (lf 135805928259766) (lf 8043483056850111528976)))) (node (node (node (node (lf 155655) (lf 8855355968876922372112) (lf 155655) (lf 155655)) (node (lf 892989) (lf 1004410480183771174) (lf 892989) (lf 892989)) (node (lf 59929625468941) (lf 765693307761541140) (lf 59929625468941) (lf 59929625468941)) (lf 16846250171)) (node (node (lf 1946296333) (lf 918836583665713192) (lf 1946296333) (lf 1946296333)) (node (lf 103916265447573) (lf 108858899685446) (lf 103916265447573) (lf 103916265447573)) (node (lf 138003407855771) (lf 828755795293700138) (lf 138003407855771) (lf 138003407855771)) (lf 3211529)) (node (node (lf 12416376969) (lf 918839885153534016) (lf 12416376969) (lf 12416376969)) (node (lf 68723570860085) (lf 7748434226463977652232) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 1044936275868319800) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 1826977) (lf 1004406080123928584) (lf 1826977) (lf 1826977)) (node (lf 15369609413) (lf 945849385739436044) (lf 15369609413) (lf 15369609413)) (lf 13577380161132323209296) (lf 3441021))) (node (node (node (lf 4630585349) (lf 9664659472) (lf 4630585349) (lf 4630585349)) (node (lf 16174817455) (lf 1004403883919212594) (lf 16174817455) (lf 16174817455)) (node (lf 1071978770998018190) (lf 7748515297854340235284) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139104664395965)) (node (node (lf 13892706439) (lf 138546787287080) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 1004423677276291154) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556701) (lf 1044928579286925354) (lf 68725718556701) (lf 68725718556701)) (lf 3490077)) (node (node (lf 6107144219) (lf 112158239785036) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472891) (lf 846751503984590856) (lf 139101174472891) (lf 139101174472891)) (node (lf 66527500754985) (lf 990895279363031100) (lf 66527500754985) (lf 66527500754985)) (lf 3539287)) (node (node (lf 12953329821) (lf 105014500835340) (lf 12953329821) (lf 12953329821)) (node (lf 1630345) (lf 1044936275599491084) (lf 1630345) (lf 1630345)) (lf 16846315699) (lf 1335336))) (node (node (node (lf 4764917767) (lf 837755298235498524) (lf 4764917767) (lf 4764917767)) (node (lf 100617462112403) (lf 1004418177973239864) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020455122562727954) (lf 9003056024455457079316) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 115457138689183988937637950)) (node (node (lf 14161191059) (lf 7527136372163099492404) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 765686706262343688) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 8560235103986494619698) (lf 778319) (lf 778319)) (lf 3195187)) (node (node (lf 51131384569869) (lf 1080977167783477326) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 9002956938666584981512) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 9003056050843736145988) (lf 16040943787) (lf 16040943787)) (lf 3539303)) (node (node (lf 819750800901554310) (lf 115455096930316) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509478091) (lf 107759387836428) (lf 129206509478091) (lf 129206509478091)) (lf 138554908754148) (lf 13691805772))) (node (node (node (lf 9740061023700435124228) (lf 131951865233436) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3557187605) (lf 1004413780731969604) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045589) (lf 882796791798988838) (lf 64327672045589) (lf 64327672045589)) (lf 8658067569)) (node (node (lf 10537312403) (lf 864791192066850870) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393243) (lf 7748299118475156291592) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990819) (lf 882806689282687032) (lf 1990819) (lf 1990819)) (lf 3473729)) (node (node (lf 990895282853224602) (lf 138553095848026) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17248559289) (lf 81371108376588) (lf 17248559289) (lf 17248559289)) (node (lf 7449731119) (lf 1098993765584617552) (lf 7449731119) (lf 7449731119)) (lf 3178869)) (node (node (lf 3959808043) (lf 846758100181942292) (lf 3959808043) (lf 3959808043)) (node (lf 44535388921869) (lf 990907372917112844) (lf 44535388921869) (lf 44535388921869)) (lf 13872528070710259515496) (lf 819734300642836496)))) (node (node (node (node (lf 1204357) (lf 927820693847523344) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 1004418176765280294) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758972100) (lf 7748434233061047418900) (lf 13758972100) (lf 13758972100)) (lf 68727329366109)) (node (node (lf 81000833945388945089052676) (lf 1135009369000722472) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846777897163571348) (lf 1004418179181199434) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9224371956933029675162) (lf 846770193803214890) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326221)) (node (node (lf 12416458901) (lf 1135012667535818816) (lf 12416458901) (lf 12416458901)) (node (lf 4362575925) (lf 7305739390291907379208) (lf 4362575925) (lf 4362575925)) (node (lf 6912794663) (lf 7748515319844572790844) (lf 6912794663) (lf 6912794663)) (lf 3178833)) (node (node (lf 1826971) (lf 1004411577682149384) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 1098971775351734284) (lf 1630279) (lf 1630279)) (lf 140753663541480) (lf 3383707))) (node (node (node (lf 172037) (lf 918820090991149084) (lf 172037) (lf 172037)) (node (lf 16107700398) (lf 1004413779524010034) (lf 16107700398) (lf 16107700398)) (node (lf 62127843418129) (lf 891794097328144404) (lf 62127843418129) (lf 62127843418129)) (lf 1139548161054572732)) (node (node (lf 44531361882121) (lf 983080) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 1099000918718709842) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492372788972978204) (lf 7748461271151486107698) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3178789)) (node (node (lf 12550643867) (lf 1080976068271849548) (lf 12550643867) (lf 12550643867)) (node (lf 106115557138589) (lf 9002893888271801679880) (lf 106115557138589) (lf 106115557138589)) (node (lf 13282160193960349040680) (lf 891820483728162884) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473755)) (node (node (lf 1400995) (lf 122607492284428) (lf 1400995) (lf 1400995)) (node (lf 15637979273) (lf 891816085010481164) (lf 15637979273) (lf 15637979273)) (lf 66528306159701) (lf 864791194952532022))) (node (node (node (lf 11208302727) (lf 864776895999770652) (lf 11208302727) (lf 11208302727)) (node (lf 102816619585683) (lf 1099000916973879352) (lf 102816619585683) (lf 102816619585683)) (node (lf 119860928987282) (lf 801731998506172454) (lf 119860928987282) (lf 119860928987282)) (lf 2105567)) (node (node (lf 14161240211) (lf 112162266251316) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 891787497707765768) (lf 12416639157) (lf 12416639157)) (node (lf 876647) (lf 9003056040948131495986) (lf 876647) (lf 876647)) (lf 3424567)) (node (node (lf 85837127663780156267462668) (lf 13825409102) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 1044909887589253128) (lf 1564855) (lf 1564855)) (node (lf 1126030764498567338) (lf 108858899562566) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3309929)) (node (node (lf 8486322024707295297670) (lf 127550328922124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243915) (lf 1044943972181000204) (lf 129206375243915) (lf 129206375243915)) (lf 1135041812513980596) (lf 1597526))) (node (node (node (lf 1122437) (lf 864790088797028392) (lf 1122437) (lf 1122437)) (node (lf 3825639445) (lf 990899676537126980) (lf 3825639445) (lf 3825639445)) (node (lf 12618104422856248672278) (lf 891803992932794406) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8657969217)) (node (node (lf 12147925125) (lf 12214501430) (lf 12147925125) (lf 12147925125)) (node (lf 7010609527555859234970) (lf 9002677715489687502856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 909828285167910968) (lf 7852597349) (lf 7852597349)) (lf 3178821)) (node (node (lf 778273) (lf 122605479125012) (lf 778273) (lf 778273)) (node (lf 614467) (lf 846767993437601804) (lf 614467) (lf 614467)) (node (lf 16175194287) (lf 127550597431376) (lf 16175194287) (lf 16175194287)) (lf 3375481)) (node (node (lf 837765199679471754) (lf 1004411578487455764) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625469003) (lf 120953527566348) (lf 59929625469003) (lf 59929625469003)) (lf 13872528070710259417144) (lf 79172890591248)))) (node (node (node (node (lf 1335431) (lf 1080943082922999824) (lf 1335431) (lf 1335431)) (node (lf 16040452267) (lf 91266713640998) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 828743700665794580) (lf 1695823) (lf 1695823)) (lf 114852675792889672658288700)) (node (node (lf 5301985295) (lf 105561169854504) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 122609103372362) (lf 1499191) (lf 1499191)) (node (lf 51133398294605) (lf 882798992701292586) (lf 51133398294605) (lf 51133398294605)) (lf 3522833)) (node (node (lf 1515669) (lf 12885884992) (lf 1515669) (lf 1515669)) (node (lf 8389140541) (lf 8117396129536604045320) (lf 8389140541) (lf 8389140541)) (node (lf 15638257831) (lf 891816087560699964) (lf 15638257831) (lf 15638257831)) (lf 3293521)) (node (node (lf 1564815) (lf 990866691188293640) (lf 1564815) (lf 1564815)) (node (lf 12027736550504384708614) (lf 97863783038988) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7718199347) (lf 819744752043212816))) (node (node (node (lf 13221568645) (lf 7084360458003596869660) (lf 13221568645) (lf 13221568645)) (node (lf 16107700368) (lf 97863783407666) (lf 16107700368) (lf 16107700368)) (node (lf 1513271052884099088) (lf 1098959680724140052) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 1056879)) (node (node (lf 1204243) (lf 112161863598126) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1098999263142838335) (lf 1515577) (lf 1515577)) (node (lf 139103053652125) (lf 882803388868755506) (lf 139103053652125) (lf 139103053652125)) (lf 3309861)) (node (node (lf 12550627467) (lf 13691191372) (lf 12550627467) (lf 12550627467)) (node (lf 864795044787683484) (lf 945830694042075144) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16175145191) (lf 107759387934788) (lf 16175145191) (lf 16175145191)) (lf 3318163)) (node (node (lf 827433) (lf 107758515421196) (lf 827433) (lf 827433)) (node (lf 58829979639883) (lf 990895278289027084) (lf 58829979639883) (lf 58829979639883)) (lf 68727329169461) (lf 100066497855542))) (node (node (node (lf 11208417415) (lf 112160655638556) (lf 11208417415) (lf 11208417415)) (node (lf 8929061900174174208146) (lf 1004418178241675324) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995625029) (lf 828753596270444582) (lf 51132995625029) (lf 51132995625029)) (lf 2056415)) (node (node (lf 46732801122323) (lf 12080300084) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 990866690986311688) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 8117414170323392626744) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 121508719730843) (lf 119854821228628) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705601592) (lf 846758097832804364) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68727060930637) (lf 1098987168515063878) (lf 68727060930637) (lf 68727060930637)) (lf 3244397)) (node (node (lf 31338833174537) (lf 134148203995148) (lf 31338833174537) (lf 31338833174537)) (node (lf 8043708269824413548682) (lf 1044946171204288524) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147447) (lf 16912769148))) (node (node (node (lf 80396297311661228071944203) (lf 1135006070465789992) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7852236853) (lf 122608700719172) (lf 7852236853) (lf 7852236853)) (node (lf 67626206978123) (lf 1098969576328790054) (lf 67626206978123) (lf 67626206978123)) (lf 3162371)) (node (node (lf 1237139) (lf 7527136375461634375738) (lf 1237139) (lf 1237139)) (node (lf 9224227823600260169882) (lf 747672310303211528) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 101162318168120) (lf 7315693637) (lf 7315693637)) (lf 3293509)) (node (node (lf 188431) (lf 120959097626716) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 91264834125836) (lf 1663171) (lf 1663171)) (node (lf 8855513644349823500462) (lf 9003002015344788996178) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473785)) (node (node (lf 8633913991695749628042) (lf 990873288258060308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928820162629) (lf 134148204101644) (lf 59928820162629) (lf 59928820162629)) (lf 8255135803) (lf 810727103401459728))))) (node (node (node (node (node (lf 155653) (lf 7600977371862391160848) (lf 155653) (lf 155653)) (node (lf 7315365931) (lf 1099000914557960212) (lf 7315365931) (lf 7315365931)) (node (lf 59929625468997) (lf 9002758786880050085908) (lf 59929625468997) (lf 59929625468997)) (lf 16846315739)) (node (node (lf 13624500363) (lf 12214255656) (lf 13624500363) (lf 13624500363)) (node (lf 103915996995733) (lf 945864779774967878) (lf 103915996995733) (lf 103915996995733)) (node (lf 138003542139083) (lf 801734197529428010) (lf 138003542139083) (lf 138003542139083)) (lf 3318163)) (node (node (lf 10134659209) (lf 12483231802) (lf 10134659209) (lf 10134659209)) (node (lf 68723839311931) (lf 6789167505832317108232) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 9002956965054864048184) (lf 16443580645) (lf 16443580645)) (lf 3260743)) (node (node (lf 1319063) (lf 1004393985495842824) (lf 1319063) (lf 1319063)) (node (lf 11953940561512599404548) (lf 882798990016725004) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13577380161132323242088) (lf 1098999263142969436) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375485))) (node (node (node (lf 872488965) (lf 119856431841296) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 93465736896554) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998051014) (lf 846758099175309332) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 141304224719069)) (node (node (lf 11745222795) (lf 13825065000) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 14966161488) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 9002956957358282653738) (lf 68725718605853) (lf 68725718605853)) (lf 3391773)) (node (node (lf 828750302433935496) (lf 981896874993287244) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 8389107741) (lf 7748479262460251439112) (lf 8389107741) (lf 8389107741)) (node (lf 15503777959) (lf 8117513251714218213436) (lf 15503777959) (lf 15503777959)) (lf 3408215)) (node (node (lf 4362346513) (lf 1099000913752653832) (lf 4362346513) (lf 4362346513)) (node (lf 15637995717) (lf 909828284765110284) (lf 15637995717) (lf 15637995717)) (lf 16577880275) (lf 10940022812))) (node (node (node (lf 1543577607) (lf 100066027552796) (lf 1543577607) (lf 1543577607)) (node (lf 11289920813158069854226) (lf 1004411580903374904) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 63228026183699) (lf 990873289130475540) (lf 63228026183699) (lf 63228026183699)) (lf 974959)) (node (node (lf 10134659219) (lf 7084387492795500675124) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 134155384815724) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 97863783284786) (lf 1826911) (lf 1826911)) (lf 3359023)) (node (node (lf 33537050976269) (lf 13825114190) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898681500) (lf 8117513223126915891208) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7449960523) (lf 990899677409542212) (lf 7449960523) (lf 7449960523)) (lf 3309923)) (node (node (lf 10847144912192706764806) (lf 122609103093772) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 99740291179273090748661770) (lf 107757508788236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 112434676557187076642734132) (lf 12886237248))) (node (node (node (lf 22541129293831) (lf 1134992876326518812) (lf 22541129293831) (lf 22541129293831)) (node (lf 31339638579221) (lf 891820484734795844) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158293) (lf 8117414160427787976742) (lf 64327135158293) (lf 64327135158293)) (lf 9445859000902036996286)) (node (node (lf 10182981059645083369476) (lf 7084387493895012302902) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 138001394393267) (lf 6936642379230459625480) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 7748515317645549535288) (lf 1990887) (lf 1990887)) (lf 3375425)) (node (node (lf 846764701413228692) (lf 16107044950) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559201) (lf 945837291111350284) (lf 12953559201) (lf 12953559201)) (node (lf 1957999) (lf 990907372917112912) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 7046766601) (lf 1004400583371014164) (lf 7046766601) (lf 7046766601)) (node (lf 44535388921925) (lf 127550328799244) (lf 44535388921925) (lf 44535388921925)) (lf 66528440393833) (lf 85771570872336)))) (node (node (node (node (lf 9518817189505810874372) (lf 918813496874467344) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 892941) (lf 1004411579695415334) (lf 892941) (lf 892941)) (node (lf 121509793849541) (lf 6789203541226405904404) (lf 121509793849541) (lf 121509793849541)) (lf 16846119099)) (node (node (lf 42333143965709) (lf 102260219002920) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859493557) (lf 122608834936902) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003407790235) (lf 8560118005998136262698) (lf 138003407790235) (lf 138003407790235)) (lf 3293449)) (node (node (lf 1237129) (lf 9298077853035035983936) (lf 1237129) (lf 1237129)) (node (lf 4094124061) (lf 9002812823478508863496) (lf 4094124061) (lf 4094124061)) (node (lf 7986815079) (lf 9003056044246666379320) (lf 7986815079) (lf 7986815079)) (lf 3195211)) (node (node (lf 1269911) (lf 882780300131205128) (lf 1269911) (lf 1269911)) (node (lf 13758931077) (lf 990885382684229644) (lf 13758931077) (lf 13758931077)) (lf 13577380161132188991568) (lf 3473789))) (node (node (node (lf 1409392645) (lf 138548129792016) (lf 1409392645) (lf 1409392645)) (node (lf 16174669969) (lf 1004406082942500914) (lf 16174669969) (lf 16174669969)) (node (lf 62127843434573) (lf 8117450179329202356244) (lf 62127843434573) (lf 62127843434573)) (lf 1153060609606975708)) (node (node (lf 13892968591) (lf 704552) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 1044950569250971730) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718491165) (lf 1098971775352274986) (lf 68725718491165) (lf 68725718491165)) (lf 3522845)) (node (node (lf 6107389979) (lf 1135019264605585484) (lf 6107389979) (lf 6107389979)) (node (lf 103916399665309) (lf 882780299124572168) (lf 103916399665309) (lf 103916399665309)) (node (lf 66528037642281) (lf 9003002003250161090620) (lf 66528037642281) (lf 66528037642281)) (lf 3359067)) (node (node (lf 1319057) (lf 122606686879756) (lf 1319057) (lf 1319057)) (node (lf 15637995657) (lf 101162317971468) (lf 15637995657) (lf 15637995657)) (lf 16309182643) (lf 11678277678))) (node (node (node (lf 4765048839) (lf 102265050841116) (lf 4765048839) (lf 4765048839)) (node (lf 133602945179827) (lf 990893079467360312) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438020456222074355730) (lf 1098959680724369428) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2105595)) (node (node (lf 12013723795) (lf 105565196386356) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 828737101985054728) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827035) (lf 945853785531105330) (lf 1827035) (lf 1827035)) (lf 3277107)) (node (node (lf 85835946946058649289785356) (lf 119860592590926) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516143) (lf 8560280116893024223240) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 1098986069003436100) (lf 16846250187) (lf 16846250187)) (lf 3178857)) (node (node (lf 1035927981531652258) (lf 122609640030220) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813212455051) (lf 1098986069003108364) (lf 113813212455051) (lf 113813212455051)) (lf 1135041812513980596) (lf 13825761358))) (node (node (node (lf 1188972292462395396) (lf 10469965852) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7852171315) (lf 122608700489796) (lf 7852171315) (lf 7852171315)) (node (lf 64327135043605) (lf 7748515307749944885286) (lf 64327135043605) (lf 64327135043605)) (lf 8658067521)) (node (node (lf 12147925139) (lf 112162400469046) (lf 12147925139) (lf 12147925139)) (node (lf 102816351084699) (lf 8117233999950018412552) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 9002893914660080746552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506497)) (node (node (lf 990895282651873428) (lf 16107110512) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9445602264933595545760) (lf 1098959680723648524) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175194347) (lf 1044956066809086032) (lf 16175194347) (lf 16175194347)) (lf 3277173)) (node (node (lf 102816082649227) (lf 1004406080929234964) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458688581) (lf 1044950569250865164) (lf 51132458688581) (lf 51132458688581)) (lf 113643749955258445950943288) (lf 918813493921382416)))) (node (node (node (node (lf 1335429) (lf 8043708236831480463376) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 1004423674323501094) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14765629642) (lf 9002812830075578630164) (lf 14765629642) (lf 14765629642)) (lf 68727329235005)) (node (node (lf 1171471) (lf 918839882200645672) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319124) (lf 1004423676739420234) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029609626) (lf 8117414162626811232298) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408145)) (node (node (lf 1319061) (lf 12885606464) (lf 1319061) (lf 1319061)) (node (lf 35738221977629) (lf 7453313342881852227592) (lf 35738221977629) (lf 35738221977629)) (node (lf 108203214782563847118569510) (lf 8117450201319434911804) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3211601)) (node (node (lf 1237135) (lf 122604673957896) (lf 1237135) (lf 1237135)) (node (lf 12027736550504854511682) (lf 97861903990796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1990771) (lf 3408255))) (node (node (node (lf 4630683653) (lf 10469310492) (lf 4630683653) (lf 4630683653)) (node (lf 16107552912) (lf 122607492530226) (lf 16107552912) (lf 16107552912)) (node (lf 1513271052884099148) (lf 945837291111841812) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 1153060609204125884)) (node (node (lf 10035172900632860393480) (lf 16912449576) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925142) (lf 1044956066809110620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766861) (lf 9002839868166017318962) (lf 139103053766861) (lf 139103053766861)) (lf 3195173)) (node (node (lf 14698127515) (lf 119860458373196) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472885) (lf 891787498379329544) (lf 139101174472885) (lf 139101174472885)) (node (lf 13282196222757368004648) (lf 909834882237677636) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490139)) (node (node (lf 1466531) (lf 122607894986764) (lf 1466531) (lf 1466531)) (node (lf 1908873) (lf 909830483788398604) (lf 1908873) (lf 1908873)) (lf 68727597867093) (lf 927841589735833654))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (node (lf 6863008549520194945170) (lf 882808887433527356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 133055068520594) (lf 7748434242956652068902) (lf 133055068520594) (lf 133055068520594)) (lf 2105535)) (node (node (lf 14161436819) (lf 9298077846437966217268) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 909801896485683208) (lf 12953526455) (lf 12953526455)) (node (lf 942183) (lf 1098976173398786098) (lf 942183) (lf 942183)) (lf 3473719)) (node (node (lf 85837127663781805736230924) (lf 138552290541646) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 9003056017858387312648) (lf 1564847) (lf 1564847)) (node (lf 68727060930667) (lf 1098987168514834502) (lf 68727060930667) (lf 68727060930667)) (lf 3342697)) (node (node (lf 3825541159) (lf 127558314950668) (lf 3825541159) (lf 3825541159)) (node (lf 129207314800843) (lf 108858899480588) (lf 129207314800843) (lf 129207314800843)) (lf 138554908639412) (lf 14631067738))) (node (node (node (lf 1187977) (lf 918833285130780712) (lf 1187977) (lf 1187977)) (node (lf 7852204085) (lf 1004423676336767044) (lf 7852204085) (lf 7852204085)) (node (lf 12618104422856248573974) (lf 9002902911963730853926) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17249050865)) (node (node (lf 99516339626117) (lf 12214517814) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150620029098) (lf 6272640657369000624136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 909828287046959160) (lf 7047258181) (lf 7047258181)) (lf 3195205)) (node (node (lf 221207) (lf 122606687084582) (lf 221207) (lf 221207)) (node (lf 680003) (lf 882796790993436684) (lf 680003) (lf 680003)) (node (lf 16040943823) (lf 1099005860212703312) (lf 16040943823) (lf 16040943823)) (lf 3408249)) (node (node (lf 1053944579064422562) (lf 1004413777510744084) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458688525) (lf 1098999263142838284) (lf 51132458688525) (lf 51132458688525)) (lf 13872528070710125199416) (lf 95667175669776)))) (node (node (node (node (lf 1204363) (lf 79172890951696) (lf 1204363) (lf 1204363)) (node (lf 11745419407) (lf 122606687453222) (lf 11745419407) (lf 11745419407)) (node (lf 44535523139655) (lf 7748461254658811691028) (lf 44535523139655) (lf 44535523139655)) (lf 114852675792889672121417788)) (node (node (lf 9731956875) (lf 1135012667535654952) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 1099000918181838922) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 9002893906963499352106) (lf 68725718605909) (lf 68725718605909)) (lf 3490067)) (node (node (lf 12416458889) (lf 138551351017536) (lf 12416458889) (lf 12416458889)) (node (lf 68723839311901) (lf 8560117987306438590472) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 909830486070214716) (lf 16040911047) (lf 16040911047)) (lf 3342673)) (node (node (lf 1826959) (lf 1004423672310235144) (lf 1826959) (lf 1826959)) (node (lf 15503843527) (lf 1098976173398310924) (lf 15503843527) (lf 15503843527)) (lf 16577896691) (lf 10939924496))) (node (node (node (lf 13221666949) (lf 7527082315773431414812) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 122607492759602) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8117513229723985657876) (lf 1728595) (lf 1728595)) (lf 1056863)) (node (node (lf 3422724115) (lf 113261375242286) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 1099000919389798492) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553297944780) (lf 891810590002561074) (lf 138553297944780) (lf 138553297944780)) (lf 3326245)) (node (node (lf 14698111115) (lf 138552156323916) (lf 14698111115) (lf 14698111115)) (node (lf 1135012671898730676) (lf 990866690986868744) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16175145189) (lf 1098986069003206724) (lf 16175145189) (lf 16175145189)) (lf 3514795)) (node (node (lf 1315106070263562244) (lf 122608700391436) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 58829174300683) (lf 1044938474622779404) (lf 58829174300683) (lf 58829174300683)) (lf 112434676557187077582389332) (lf 1135007172595253302))) (node (node (node (lf 13355901063) (lf 9298077833243826683932) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273685835922) (lf 990895278490615868) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 8560118003799113007142) (lf 64327672045651) (lf 64327672045651)) (lf 2023663)) (node (node (lf 46732801187861) (lf 119858847760436) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 1044909887320064008) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 8560136028093227171896) (lf 1990885) (lf 1990885)) (lf 3440955)) (node (node (lf 103914654638229) (lf 16107044948) (lf 103914654638229) (lf 103914654638229)) (node (lf 96718788228421268288241696) (lf 882786895388639244) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8389533805) (lf 1044946171204337738) (lf 8389533805) (lf 8389533805)) (lf 3285391)) (node (node (lf 57728185999399) (lf 134155384815628) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634004080183119200394) (lf 111057922768908) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7986667575) (lf 702640709391581200))) (node (node (node (lf 11476787339) (lf 864791188308672552) (lf 11476787339) (lf 11476787339)) (node (lf 7852171285) (lf 1099000917779185732) (lf 7852171285) (lf 7852171285)) (node (lf 104575551798932480008470554) (lf 9002956955159259398182) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3187075)) (node (node (lf 1237127) (lf 864793388674187322) (lf 1237127) (lf 1237127)) (node (lf 1548349) (lf 8117315064743311228936) (lf 1548349) (lf 1548349)) (node (lf 893029) (lf 1098979471933440056) (lf 893029) (lf 893029)) (lf 3342661)) (node (node (lf 778263) (lf 12818677855) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 1044926379994693644) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 1044950569519480914) (lf 1974385) (lf 1974385)) (lf 3506553)) (node (node (lf 499755) (lf 1004423673115541524) (lf 499755) (lf 499755)) (node (lf 44535388872717) (lf 7231871355800711905300) (lf 44535388872717) (lf 44535388872717)) (lf 16980599027) (lf 98965710602256))))) (node (node (node (node (node (lf 548869) (lf 918813494458548240) (lf 548869) (lf 548869)) (node (lf 7315218445) (lf 1004400584578973734) (lf 7315218445) (lf 7315218445)) (node (lf 51132458639373) (lf 6789167512429386874900) (lf 51132458639373) (lf 51132458639373)) (lf 16846315707)) (node (node (lf 909820593553129611) (lf 100063611633704) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 134702859460787) (lf 1004418178912763974) (lf 134702859460787) (lf 134702859460787)) (node (lf 121510733373595) (lf 6936804527508742930474) (lf 121510733373595) (lf 121510733373595)) (lf 3326211)) (node (node (lf 12416376981) (lf 138550948364346) (lf 12416376981) (lf 12416376981)) (node (lf 4094124085) (lf 765686710691774472) (lf 4094124085) (lf 4094124085)) (node (lf 15638241477) (lf 8560280143281303289912) (lf 15638241477) (lf 15638241477)) (lf 3293511)) (node (node (lf 1319055) (lf 1004400582565707784) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 891806189405683724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13577312605488510992464) (lf 1099005860212736104) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3391869))) (node (node (node (lf 1409359877) (lf 8855419019271705673744) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 122606955888682) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999912930287337614) (lf 846758101054357524) (lf 999912930287337614) (lf 999912930287337614)) (lf 141304224719037)) (node (node (lf 13892706443) (lf 688168) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 134155384815696) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556749) (lf 990885383758381098) (lf 68725718556749) (lf 68725718556749)) (lf 3440925)) (node (node (lf 1269787) (lf 13690896460) (lf 1269787) (lf 1269787)) (node (lf 106115557187765) (lf 8117414143935113560072) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076870068535266164902) (lf 8560235109484052758588) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424599)) (node (node (lf 1319069) (lf 81370235961356) (lf 1319069) (lf 1319069)) (node (lf 13356277897) (lf 101160438923276) (lf 13356277897) (lf 13356277897)) (lf 16577880243) (lf 1134996726765027356))) (node (node (node (lf 2617319431) (lf 7084387479601361141788) (lf 2617319431) (lf 2617319431)) (node (lf 11289920815357093109778) (lf 1004413779926663224) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 102158438020456222141603906) (lf 9003001981259928535060) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 974943)) (node (node (lf 10403094675) (lf 102266661453876) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 666607512983797768) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 1098976173398556722) (lf 778331) (lf 778331)) (lf 3457327)) (node (node (lf 51129237020685) (lf 1080977167783460942) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 8560235080896750436360) (lf 532543) (lf 532543)) (node (lf 7181262891) (lf 9003002007648207601732) (lf 7181262891) (lf 7181262891)) (lf 3424615)) (node (node (lf 100617059360903) (lf 6375997452) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233316286277107722) (lf 945863679390810124) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 139104664576181) (lf 1135012670153392192))) (node (node (node (lf 9740061023700435124228) (lf 10469687324) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 64325255864371) (lf 1004411581708681284) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045637) (lf 8560136018197622521894) (lf 64327672045637) (lf 64327672045637)) (lf 2105473)) (node (node (lf 83418980840616371454885892) (lf 7527136373262611120182) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399583387) (lf 7231790284410349322248) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 8117450199120411656248) (lf 1892515) (lf 1892515)) (lf 3408193)) (node (node (lf 990879889489084564) (lf 983126) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17248559293) (lf 990873288056143884) (lf 17248559293) (lf 17248559293)) (node (lf 7584211023) (lf 1044950569250865232) (lf 7584211023) (lf 7584211023)) (lf 3506545)) (node (node (lf 57728185999369) (lf 828743701672427540) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132727140427) (lf 7248412684) (lf 51132727140427) (lf 51132727140427)) (lf 70926621122665) (lf 702640714760290320)))) (node (node (node (node (lf 1106053) (lf 9298077826646756917264) (lf 1106053) (lf 1106053)) (node (lf 7315365901) (lf 1004413778718703654) (lf 7315365901) (lf 7315365901)) (node (lf 120960038027460) (lf 6936777493816350752788) (lf 120960038027460) (lf 120960038027460)) (lf 9298289549712696230074)) (node (node (lf 5167521805) (lf 981886979388424232) (lf 5167521805) (lf 5167521805)) (node (lf 134702591025301) (lf 1099000917913403462) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029675210) (lf 828755797172748330) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326217)) (node (node (lf 1515671) (lf 113262583201856) (lf 1515671) (lf 1515671)) (node (lf 8389107771) (lf 6936804508817045258248) (lf 8389107771) (lf 8389107771)) (node (lf 7047274567) (lf 1098979471933669432) (lf 7047274567) (lf 7047274567)) (lf 3244363)) (node (node (lf 1269903) (lf 1004410478170505224) (lf 1269903) (lf 1269903)) (node (lf 15369543813) (lf 1044928579017981964) (lf 15369543813) (lf 15369543813)) (lf 16175194345) (lf 3506557))) (node (node (node (lf 106501) (lf 837755296490520604) (lf 106501) (lf 106501)) (node (lf 16174817425) (lf 1004410480989077554) (lf 16174817425) (lf 16174817425)) (node (lf 44535523155985) (lf 8560172037099036901396) (lf 44535523155985) (lf 44535523155985)) (lf 1153060609606975676)) (node (node (lf 7600842263877932630150) (lf 14630469672) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968320663) (lf 115455969452114) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492372788973043788) (lf 6936804531906789441586) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3440927)) (node (node (lf 10537361555) (lf 981896874993303628) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021045) (lf 7748515291257270468616) (lf 139100906021045) (lf 139100906021045)) (node (lf 13282196226605860044900) (lf 1044938474891575356) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391835)) (node (node (lf 1581217) (lf 122606955347980) (lf 1581217) (lf 1581217)) (node (lf 1908933) (lf 1098979471933243404) (lf 1908933) (lf 1908933)) (lf 9224480056519836713138) (lf 12080930868))) (node (node (node (lf 9597689991) (lf 9297996768450533867548) (lf 9597689991) (lf 9597689991)) (node (lf 102816485367955) (lf 101162318291000) (lf 102816485367955) (lf 102816485367955)) (node (lf 133605361344659) (lf 6789167522324991524902) (lf 133605361344659) (lf 133605361344659)) (lf 2105591)) (node (node (lf 14161207443) (lf 9298023803242437673012) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 846751500762972168) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 9002956961756329164850) (lf 1827023) (lf 1827023)) (lf 3309875)) (node (node (lf 85837127663781805736280084) (lf 8855419053356566134862) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 990866692060708872) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 990900775847329862) (lf 16846250155) (lf 16846250155)) (lf 3211625)) (node (node (lf 1035923583015338118) (lf 120952655151116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 108857020432396) (lf 129207314784459) (lf 129207314784459)) (lf 138554908754100) (lf 1335380))) (node (node (node (lf 1188972292932182020) (lf 138548935098396) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 64324987412501) (lf 945863680263340100) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262509879364) (lf 9002893904764476096550) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8658034801)) (node (node (lf 10537312389) (lf 918834387595395126) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 8559955857719852957704) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 891813886658396216) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 990895282853224596) (lf 138554572243056) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 565315) (lf 765703198936973324) (lf 565315) (lf 565315)) (node (lf 16175194343) (lf 120953527566416) (lf 16175194343) (lf 16175194343)) (lf 3309941)) (node (node (lf 129205167055019) (lf 1004410478975811604) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551710789) (lf 1098993765584617484) (lf 59928551710789) (lf 59928551710789)) (lf 13872528070710259515448) (lf 79170474672144)))) (node (node (node (node (lf 1138823) (lf 113259361976336) (lf 1138823) (lf 1138823)) (node (lf 11745452199) (lf 1044957720237375526) (lf 11745452199) (lf 11745452199)) (node (lf 120960038027460) (lf 6936804515414115024916) (lf 120960038027460) (lf 120960038027460)) (lf 114852675792889672658419804)) (node (node (lf 3154255887) (lf 105558753935400) (lf 3154255887) (lf 3154255887)) (node (lf 1098981675319574676) (lf 1044946171204460618) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956382669815962) (lf 846770195682263082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457297)) (node (node (lf 12416360585) (lf 119859653066816) (lf 12416360585) (lf 12416360585)) (node (lf 68723839311925) (lf 828737103596027912) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040927463) (lf 882808888305942588) (lf 16040927463) (lf 16040927463)) (lf 3244369)) (node (node (lf 1564823) (lf 945830694914506760) (lf 1564823) (lf 1564823)) (node (lf 12027664488512300269574) (lf 945853783786012684) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7852679251) (lf 3506559))) (node (node (node (lf 565253) (lf 1134992876326158364) (lf 565253) (lf 565253)) (node (lf 131954281660560) (lf 1004418177570586674) (lf 131954281660560) (lf 131954281660560)) (node (lf 1513254010252525584) (lf 990873288056635412) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 1056891)) (node (node (lf 10035389081661512728588) (lf 138546787581992) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651826838) (lf 120953527591004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733389981) (lf 846774591849726002) (lf 121510733389981) (lf 121510733389981)) (lf 3227941)) (node (node (lf 12550627475) (lf 8855419052257054507084) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472861) (lf 891787500258377736) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282196226605860044840) (lf 909834884116725828) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3539291)) (node (node (lf 434217) (lf 103360468844556) (lf 434217) (lf 434217)) (node (lf 127556637982856) (lf 103359462211596) (lf 127556637982856) (lf 127556637982856)) (lf 68727597867061) (lf 100066497577014))) (node (node (node (lf 11208351879) (lf 9298023790048298139676) (lf 11208351879) (lf 11208351879)) (node (lf 8929061901273753084066) (lf 1004410481660166204) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089990970752647314) (lf 6936804525309719674918) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2056439)) (node (node (lf 7748434236364146507923) (lf 113261777895476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 74772159496200) (lf 12953526453) (lf 12953526453)) (node (lf 13060808272824844976194) (lf 846777890384609336) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3506487)) (node (node (lf 103914386186389) (lf 704596) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 765693303332175884) (lf 1581121) (lf 1581121)) (node (lf 7584194667) (lf 990900776921169990) (lf 7584194667) (lf 7584194667)) (lf 3178861)) (node (node (lf 2751782921) (lf 7248535564) (lf 2751782921) (lf 2751782921)) (node (lf 120410416439435) (lf 111056043720716) (lf 120410416439435) (lf 120410416439435)) (lf 2023543) (lf 16107462768))) (node (node (node (lf 1138699) (lf 98961684070440) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 1044942872669577284) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 1044926379995037734) (lf 1794139) (lf 1794139)) (lf 17249050817)) (node (node (lf 810733704834072708) (lf 12214796342) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150620029082) (lf 6789149491433807593480) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 860261) (lf 990893079265935416) (lf 860261) (lf 860261)) (lf 3227973)) (node (node (lf 221199) (lf 107764958093380) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 891803990382395404) (lf 1614019) (lf 1614019)) (node (lf 16040911055) (lf 134148204101712) (lf 16040911055) (lf 16040911055)) (lf 3424633)) (node (node (lf 1053937981793255562) (lf 122605479264276) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551710733) (lf 127550597431308) (lf 59928551710733) (lf 59928551710733)) (lf 8389615707) (lf 7527082309176361648144)))) (node (node (node (node (lf 1335435) (lf 1134986279256752144) (lf 1335435) (lf 1335435)) (node (lf 16040452263) (lf 1099000915765919782) (lf 16040452263) (lf 16040452263)) (node (lf 61028331806791) (lf 8117396136133673811988) (lf 61028331806791) (lf 61028331806791)) (lf 139105067245789)) (node (node (lf 9731956871) (lf 13690830888) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 122609640030288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 891806191956049962) (lf 51133398294557) (lf 51133398294557)) (lf 3277077)) (node (node (lf 1319049) (lf 113263388508236) (lf 1319049) (lf 1319049)) (node (lf 4094074909) (lf 828737105475076104) (lf 4094074909) (lf 4094074909)) (node (lf 16040911015) (lf 945859281344397372) (lf 16040911015) (lf 16040911015)) (lf 3162451)) (node (node (lf 8191210140627507527822) (lf 1044909887320743944) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893165191) (lf 846777889042399244) (lf 13893165191) (lf 13893165191)) (lf 16846332147) (lf 819744752848519196))) (node (node (node (lf 107762072748165) (lf 810733700471226396) (lf 107762072748165) (lf 107762072748165)) (node (lf 32439284441139) (lf 1099000916571226162) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 8560235087493820203028) (lf 50033618231379) (lf 50033618231379)) (lf 1007735)) (node (node (lf 5570207763) (lf 11677646894) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813353) (lf 127550597431391) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510666272924) (lf 909824986633027634) (lf 121510666272924) (lf 121510666272924)) (lf 3162407)) (node (node (lf 14698373275) (lf 1135019264605880396) (lf 14698373275) (lf 14698373275)) (node (lf 9298023808194401697948) (lf 1044909887320621064) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131957033582820) (lf 8117513256112264724548) (lf 131957033582820) (lf 131957033582820)) (lf 3162467)) (node (node (lf 1368103) (lf 108858027065356) (lf 1368103) (lf 1368103)) (node (lf 58829979607051) (lf 103361341259788) (lf 58829979607051) (lf 58829979607051)) (lf 112434676557187077582389300) (lf 864793393975787578))) (node (node (node (lf 13356032135) (lf 113260167282716) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 103361341546556) (lf 1482805) (lf 1482805)) (node (lf 51132995624981) (lf 828753598149492774) (lf 51132995624981) (lf 51132995624981)) (lf 2023647)) (node (node (lf 10182836931262867980292) (lf 131953475846196) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550600218) (lf 74774038544392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 846777892263657528) (lf 1876163) (lf 1876163)) (lf 3506491)) (node (node (lf 121506840682645) (lf 983124) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 891794094777597964) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584194637) (lf 111057922818122) (lf 7584194637) (lf 7584194637)) (lf 3375473)) (node (node (lf 57727112241161) (lf 747678908379611156) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058123378647646346) (lf 1098989367538040844) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16577880247) (lf 6641530507245635469328))) (node (node (node (lf 13624270987) (lf 918834384642424872) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447603) (lf 909835982755938374) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825608357357961242) (lf 8560280133385698639910) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195139)) (node (node (lf 1499287) (lf 105565599039546) (lf 1499287) (lf 1499287)) (node (lf 35738222026805) (lf 8560036922513145774088) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564549) (lf 8117513249515194957880) (lf 7852564549) (lf 7852564549)) (lf 3162439)) (node (node (lf 778255) (lf 74773166129160) (lf 778255) (lf 778255)) (node (lf 1613893) (lf 91266713174028) (lf 1613893) (lf 1613893)) (node (lf 62129856946257) (lf 9003056058540317540434) (lf 62129856946257) (lf 62129856946257)) (lf 3539321)) (node (node (lf 352269) (lf 1044916484390510612) (lf 352269) (lf 352269)) (node (lf 59929625501773) (lf 747678907372978196) (lf 59929625501773) (lf 59929625501773)) (lf 16980599019) (lf 100065222246416))))))
set_option maxRecDepth 524288 in
private def p23199 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x145239fc7470a291ac63a4851489af1d0c26b46af8e82135a34ec73f09ad1a463a284d683031ac40c046878d5e0602061c69d018501ee348807a801b1a1c006467f8cfe003233dc67b0019391e01e839085bb0d2416e42df86920b7a23fc4c708fd11c6264847088e713242394475899211d21e1c37307850f1e1b983c687830dcc1e0444b86ea112a71fc1b31c8d38de1a88e3e9c3f0d3c70f4e2d8cb238b2715c1b11c5538c60d98e369c430d447104e1386fa38c26eec2d71c25376e2928ddc9b8f0dec6ed44598b5a11626d6c36f1b59123e1a48dc6844f0d5411341f3836607ca0fbc1b303ed07d60d981f488a7133424743e186f60f821edc37b07b50f661bd83d8884f133c2134425899e1092215c4cf08550ace1a982b2856f0d4c15b42b986a60ae2228c37d08a10bee1a882fa85eb0d4417a42f386a20bca0e8c1b103a107360d881cc83a706c40e941f9836607e212ac1b504a909660da825887430df422941cb8362072a158c35305610ad61a982b484bb06d412e4257836a095a12dc1b504b507ee0d981fa86f30de41d043dd86f60f721efc37b07bd115e1be845686db0d3c1b645d58ae2175224bc4cd092d124e2668492892313342484495899a12526c7c37b1b1d31b61bc8c6c9c530df47144e0b8366382a6e0c1b51b81394e01e8d969ca3055c0cf4b5196a20e1a727c0bf18dd1736282853f09ca1732726c6d70e531cf439446d38ef21b4a725c13302c939262e0876f870e1bec3b74c05817a31ba5fecbfd1809391e10c807d03ed391602b8c01039d31b602f85250741300605480a500410e1e1b7838681ab0df406a4bfd97fa30042368c6c97fb11942308bfc9a7f119469f4d4188da11946a046ad8de21ab2096c12d0bf610fc23f4e4380ea39060d681249c7f180c17a4e3d8ade15b42764e3b86a603fc15847778ef21dda577cb2915ba05145774ae595ca38ec0a4814b158d38ee576814515b535ee28d853e95cb2b945678147164d351e10b81f49a53311c6a384631af531f632786570c5931be1b7803501ca2d441c340d58b5a0352602cc0518fa118c6374d19940a2acc2318a7c88ab30a469484631a31035606a84549c732ee45ad8463176111f6095843f08f938de1bd855109d90bde1a882f69c6b060c0c681249c67062c0cc81249c63032c22b4e2f84ba00840f6813b05f138b632886309c57014c0e84e29899a1142713c5230a3e1992712c1a70249388e1be80cb08a9388630182f69b8719d46e14e1f8cee0db270ec37d08a9386e28780490a6a01b470cc7530d1b1cec3464e1781fe0ada70ac1b10a360732709c34f035e0cd41b64e11812e085217cc35105f1383e1a8860305f13836099816a9c17154404281f89c1319a42db861a9c0f13d429a438386de0e0a702c82b011621b2701c4f5070d3806335861a9bff00c46fec4fb07111bee39d86fa8d431cec3504dfb8b22163c3324df98c560afa5a8c6fd0d471b8c3514b31968a2d442308b309bef37dc235845f169537de5a2846516a1183e27184e50c1d21f6292887c9beb19dc3184df38ad20d3404b82129be315a42ae85889bdf19b41ae4ded86de0fec27d83849bd70de426783a08d931e043644de9835a379e05180b89bcb140427e8d4c88b3035422c429f86960a7a6f1c02b070a01a46f0c68b0de9377e01583849bbb0a8c43e4ddb826a04c41ed4dd98dca1b163c986c49baf06240cd80b88d4b1e243524dc98bb637226afc5ff0bfa13b20e7c1b1039d21f60d8887c9a6b0fbc69d8dcf1a690fbe6af83f107de2f9a6afcd5f08122f5a6eac5050a7d374e0bb80b69ba3180425c86309b9f0fdc1f78bc49b9b15a42c54429899e02b42144dcb9b9634ec2038be69b9710142058bc49a732f8c6b784091a7137261a581c10ad208540bd82a09b8f17ec09682dc9b8b0d443058dc38ada19926e0c5ad01aa09620b7c59d0ba105b60b6818302dd039e137846d017a039a6dfc4f7037936f60d680b89b771ad4345c7830d1536e6024806c9b6f19d43164db58cfa1bca6d9c61308d6170a6d8c2e7033d1d6e3b8875a9b5f0844058857d04691a0e341876d0b851c2e38587810de504460888105033d36b627f803508da0e226d5c6b90d3f1d7434f4d9b8da21e4c3b9400387d2000a6c8c37b1b21041e083819e9b23154404283dc8c6b00146d540c5818e03140cf44298af210a2319c6330c9a18d2003c1b505123642001c0070006366a6d5c599048936a607f82d30249369e26784289b4b1b0c383c73b0e0d368e10b82348dff1e04385439186ee0e4233ec67d0dfd365e1bb8d969b43007407b4d9f8e021c32390c6830e41367600380010e9f143c1cc46818d021d3a366c6830d991c0634087009b37150c1e246c18d821e0c3654d998f061b026cbc50907211c4606480f68d0b1a143884d958cde17ba35fc7810d7d364e288853491d7032c07b46978eca1a5a44dc10302020082443c0fd01f6008243ec05f03a1175626683c908510d7e1a3835e8b9f022c05a42bf8baa13742e742bd857e0b2c15e82c9110d0afe43e88eb057e226a43ec2c1059a21f26c8c0c90b4609626c7c131026a0f7a65ac46708b63412657ccb5195e09d41318cb8996b09c465a4caf995e32d613d8269196932be657826d19c1363632a86531b17015c02d819e9b1300a4019802f158d) (q (ReplayFast.packedGroup 6 0x270463689ac9ea301d411d4f4f8c1a04fc17c4e5f8cda17dc72f4f4d865e3882742ce850a65378e0c18de29e9701340e14f0580f20fd47824b0783fe2c1a570c26d04fa2b827a4c4e903f13d1e1708e0a9e8b19742c94925887a1264229847907ea24927a1c47912493d060fb84e3039d3cfe2a883de9e7b085c0e74f3b8242043c0cf4f39897a04d42614f37897a130c79ac135092d3cce10b81f69e63002c0364f2f85c2096a796c26d18213c9603c85431e493cae287804907313ca615181d09e4f180c3174f2587ee0f12791c5c90c5d3c86041808505f1374e1448dd29c2712047094f1f8ce20d7478985ee9e3b14042cc81bd048a1b243594f1b851a0afa78cc28d1bf139ce0d18e729e2f05442f986a78eee1a9a78ac0bd01bd3c4e377877e9e2319c42f7877f0dde0d82787c67106c13c3637e86a301c13c2e26d84e90b953c2637e86a301c93c1e02380668b8317a42e04f0588f20f1a768c6b30d761ad433e868d0d02143c024853300d610c41cc49ab8cc619544d58ed09e07143c780c5830a65367e0358d9d9c3214ca001c41d0006367c6ce4eff8a1e14ca77ec5a11c391bb637681bc9df709d40de4ef983ce00ac77bc6fd0d1e01b277ac48108a13bce2368c049c0f00dc70381bc9ddf01247774ef1806607847644eef83ca3b22298ce630a61381e35a86811c0d3bb672d81bc9dd700ac774c0491dc507ee1a883550aa202140fd4a19805209b46df477194321dc2773ce630a6526ae77089aa9dcb1c843824e6589ee39946df4ee39b7601b26d5c0bd04d636aa770c35306aa385276fc03304e636aa376c6bb0df60e120a7c6ed029d3b762838e469db7143c1ca4ed186aa0d3c76845bf8d721d142df4189832e06240924ed98b42172a76bc5a304ad39367268eba907320ec41c8305108536ae0728dab1b7d20fe0a3883e9dab143c024839a9da700cc0728dab0379381e2878e0694331d1435c49ab943208344d54ed18b2608ca2d5c053039515ae2d5856a8c3b17e430e4ecf983609f467e4ecd80fe104a765c02903c2140413a8ec980da3b1e6dd81bc9d8b011c015806d1bc20e0a761c13f0c1a124a760c09d013e008275fc5cf1b9e0d8275ec5f905b93aee2ee80f905413ae628183868d531d243544eb7894a127c4b04eb58bb60a82759c5d90bdd034e0978164819f034c067819e9d630b5c0924eaf82660cb40b24ead905610bc4a94eab86a204cc0cf4e7f815615c473f4ea9826a0f3c24a4ea792da20ac21889529d4b15e4056842a9d2703e47494e879d0e0e12707c3311c1d3a8e0998e209ba7168c2e846d783421a643558dd2830303e42ee81810dae0a7a74dce9b02720952750c04703893a6e6e08e9b04ad3a7e2a781f89d3b17dc30e4e9b8b56124a74cc2b10bbe096a74bc23f091d3a5606482549d27177414f4e9187a204f424a4e8d87923a32747c66b0342157404587689d1b193432884951d17063c6d346ad8d5a0542744c18f09293a1e29a8e858d021bd2741c03900a20082634cb2b03ae31a2740c4db09d2174273fc39f085539f62ff81f89cf707a417c4e79967e076457d4e778a0a174273ac20517cd39ce1af81510ddb1aac3764e5b9cb60e1a738c5a70bc539be0978131004139b62d08e229c1f04cc7074e6b8a121742734c64f0cae18c22b5c5a70cc9084e2b582129ccf06ac7064e658a6a398e34086b49cc3025c2b487689cbf0d7c30e87470dcd380e0778e029bbf04d46ef4e5d837a396e35e86fc9cb306540924e5791360ada34dc69b016d395630684969c8b177407c84749c5f03fc15a4e1787c2104a356c6ad0f2132866508e11841a2e22701c0eb004137fe28d8dfd80a6073a6e9cdd302a137c62b985929bdf146c0e74de3831e02e26efc3c9092918ee03a8de88b1b0f2421441778bf21de42b481eb0ebe1b1436d81770425161e2c6863b0b0d162630e86410b11373e34c86ec82ef05dc16f4dcb825617dc23fc43f08fd37262b582149b871c8437c4db38bee11fa6a3c41908260f242604051809e01440cf4769816e162434dc69b0ed134e62b8842a8f3313fc72447978ae2164a3cac00f003203da3c9c1b51c5d1e261a98e168f0f0dbc6f14783858e37223c0c1b11c8911f6263847c8ef319ac6f8477189f236ca3b6cdcb1a71173e0d085ce825b131c0964765881237fa3b1c02b1c051d762ff8dc28e9f06c46a3434d869a38423a5c3471bdd1cf61b78dfc8e770dbc6ef473586e21d3a378c3e91b9d039e01a80e686c30d1c1b04213869a084a1cac37107290e6e1b8839a85430d2c1504215869a08521e2c37307890d761a3835c86b70d1c1ad4359868e0d621c2c36f07090e061b7838087130dbc1c4444986ea11221cbc371072d0e661b88398888f0dd4223444d86ea1132377c6f10ddd1b8637886e08db31bc436c469b8de21a6a0c0c73d0301030e39e80c28e471cf439146ab8e7a1aaa371c73d0e691a6639e8698801b1b8c00646bd8dc61af2349c6e30d251a3e371868e8e371cec38d47498eca1d8a363c7650d8d1cfe3bc873e8e4f1de439347478f121e1a397c7890e5d1cb63c9872c8db71e4c36d46d18f261b423a2c75d0ed91ce63ae87388e2f1dc438b470f8ee21c3a38ac7830e291a763c0869c8cf71e0433d471f8f021c7a325c7990c951d0e3ca864a8e831e5c32545158e96) (ReplayFast.packedGroup 6 0x640e8497985360a8c51880bd048914ae54080350a5525d6267897918da25d2295c4d109aa14aa540c4450a52289e08d86848a5739241c3852b1cb927f60298f2893eb3d6c4a54993822e1a124b9c75b0ac5253e5188c6d140d0eee1d183ba9297133c5098c6d150d251e288850f0a52251a222c5110a1e14a422289478096209a222c445126f0364719469f83c606f2222c9371ed6143c1d58a87023219fc2228033017e1344072869f0df20ec41c3895a888b118c1d8895a8777143c7ad8a870a2224cc330819d0ca6062c2948a83138202e41dd8593088924de49b81990cbe0ad428785110a1638cc1d58e2b141924de0cc865f056a1444287886109a2142c0f18119126600a40de86bb0d1a24dc506806d0082074249bcdeb008201b2499c4cf132631b44c24861899e29146368a08904f133c7a948238d7e1a2240dc1d903ca261240ac0371dd91f8e3f1826304e228b23f1ca4104d228aa3abc68f0e110fb622d83ed1e851d060238ec88d230a8c12b4685809626a22f3c9af1ef627122f2ca9b08f22ac2222c583016611122dec4a512b10eee26785110a1e0eea025c04b0a8b3dec10681ff144d1116266844488f710747c141c38a22011c0ef81c2888b206c413843f10450fd627a8384878b133c024804707772a346368a1c8097012c1dd820d078a082453043c59ebe2ac44ea802f099a058c2088ac50b2e130430881ff078a046c1fa43c589e60bf412f828b14a20f142f485be8823058c2668f7087eb29444ea8ac50bd209d447043f186c60a2c1a243c58332197c12f8dbf03c607640f28a21148228244c4828500a6085c15a81ca877727544fa83bb078a27bc27a803107e20e1437986ff13ee10747928a02878f0d8c11d43c586e6275433f86610ca6133426789f707d610741e28a030b2613c42a185831e4a253c4a5870d0dfe1a141c586810eae1a444a3852f0ac6165422185b30c2238a42e58c42878b133c48f43bb93ea27544f983bb078a27bc50184cf18da27841d38983008e077c0128f8113f201e41b9867f09e2150c1e3874d1e0227da1e3c67b088a1a721e2ca0313ea27541f8837f0cc2194c2c989f70826160c49c43bb93e60eec4f783a713062754330819d0ca6062c26689f70172280c2c980b30b06209a1ddc9d500f213d401883f1070a1bcc37f8815078d012e4ea84cf0fc60f144fe89f5140a13cc20889ef0062119c7b386fd0d1e012c4f98c6d075627844c1804703be01b2025ca0513fa27bc23384f300623d9c37986ff07ea01e402583c3083a27da025c67f08ce13cc0188f670df21d14379867d06e625cc26284cd08f211ec4fc837d08b227942cc85bd0bca179c34e854507761d04394886108e211cc025839890c3133c4a4467f899e144428789e118da27ca2dec5990b7a184c501441193aa10444fc84790cfd20562a18a028cff27dc0ce818b099a133c1d183b113e6260c05c8f7c882301e41b984cd1c520e8427280bb00320ec46f5898313e627dc012841d009219fc3808f2a878b1f8c0ce818b099e21841e28f5f08220e8c1d880b9102a2a7c5438999083a02cc40b48158fc621841e2841112661174553819d03160e8c1d88a8f0172269420e80b3102924ce3f18861082211e449988610fc60f142088f5f13aa06740c584cd099e046c08c83a3017224dc55989a5154e2a3c23c8f7c926f133426785e914962924522845d08f210744a1441193aa2a7420885e90236291a208ca9d1ebe2a4c22e895e878b21843f189d51ebe24dc1b784f50062101c20883c515262a7422d859707121bcc34e84cf0a22143c5078c6d15010f16203803113aa13d41b78f5f099e01e47828ab3078a119c3b186fd0d1e07946dc8a8718da3b145094f05880e00c422d8f050e160e221e2c9d509ea3d7c559899908ce0eac1c48a870de61bfc1e2841d153d10467af84111526150c558441190c21f8c208893694cf31b41db4411880e116c2088926926f27545358a7d126e17a408d8a4292b7133c288850f141631b4533493794fa3d7c538845d08f224ce266895a9253133c50f8c6d151d2496064825a90c32a5420a8f5f155627543308653099a2ae41fb8aa10b26160c49b8933087e24a23f1c7e310c224947c3c20d157124967c38f5b0cb610447c48925041a2ac27c5c4cd093e24d2492c45b12493e261068a7a9f0f083454d4861882a394a3f1cf5b033a062c0c984cd13fa27d40b389f908f23e1c430845b13de0ec44c189f7017202cc3f14f8793ea27f47ad89f908f2196c0458f87082a24927c3cf5b13f206740c584cd08b627bc41283b101713e162d180c90512096a408c0b3083a20544084f83809a144c1cc4f81899a0e84714801909ca37aa387c70f1e49205626684cf102610fc40a46878e4e1a1a7bfc0551bd52b061378c6e93ab2b0410689d48d071a0c37c4f7d8166107440a4f7b899a133c7bcc0850aa20f827bbc5a304b53dd62068f6e9ee702cc3f04765805a02fc1ba84631e1a1d927b8c62b09813dbe26684cf07b60f6400884db07213db6170833c9ed713347ab4f6985c20cea7b3c40707113d962d185d28427026c1094f638cc2194c2c94f618dfa1a3c6dc45ad899a02ec05f80bd139a26cc2d684569ebf13347ac4f5d88da118c4ee89cd1eb716847144f5981960e827abc37d08b13d5613e81bc9ea7))) (q (ReplayFast.packedGroup 6 0x290c2ca800314d63dec1008a228b2b13dc78187550d7a36fc100820b04c6288c52b8723145d11161de83bf09ee01142218f030eaa1af400680330d5e36fc521826b0d0e28ba1dfc443001a198432985290e021c1c06d83bf0b261a2c013844514921a1c6d58a34877f1c1c38083b108862a9406d80d9008a06740c581930172209c20e85951eea059c4ec83bf157116562ca89c4904f133c4a2481b89ee14ca383c52900962764294804b0e02110c4e484f1008a3c0c3a6867d1e5610744e28f7b040226ba380c3b10a521c0402589808e030ec406d89950a52268c7b1868b8b0625722cac0b30fdd110e1de800d03c6110c06d868b0b2a0ec406c818b032607944c0898906c60a342248df9130e059c4ce826b107d16560f181e50b2a263a221c5290d0a046c2218a508d170ef40f287070762135e52b820913790ef61de81e309ae0ef44138529009626e410589d889af0ef429484d70d161c0440d84d7077a209e27a80db006a0e1c37e86bd0d5d206e08c86848d17011427a852900561a2c025868513b23bac0de8263040226cc4d7872385c23e12345c02b008a13d4345470189ea14a44c0804b005a1abc06d8e5a89af078c1dec4d709ea003429483bd0e02046c34280db017e1c8c40d812318de0794135898690370a3422c47238e020ef40f281230e0f262c1048980877b0ef4380c9b5041a29421dec03709ea0034294811b0d0a036c1c386fd0d7a06f412f826b0e020ef4106812313450ef64d983bd13011c0601b84f5008a14a408d86850d17036c7b0838689af13d47ad800d0a522734025802d01b60e1c37e86bd0e02292c3458529009600b426b81bc8d173d6c0f2868a8e0314a4025802d09ea036c1c386fd0d7a078c01686af84e606f226bc25f04d6135c51b468b82462662343c28309af196c0c985a30546112412c825706c6006426b445986c61122221c6610ca614a40f289890232164c52486850b06036c4ae400d8a52003402589ac801b011406d8687001a282c27a8037070e1bf43478c6f04e628240918985103636e21bec2e1068500361be8a130d0e036c02283b1130a28440138443141e00342788a1c888728444c280d9033a062c0c98f75142a059c4d680b9077f051c7b9400d80920dc402184cd099e10744a089431e56110c3848701001a0efc357437d81b6036402281990cbe1334267837d087a116415c868b14160ec45088e29074238cc274801d05760f84507841d128223c42ee80f91c9a11ca345c4cd06fa1164503868701b613d47ad8ac1143d1a1e26680bf017a284c7ab8a06877b196c0c9805305463ca416c81cb09ca095c1b183bc8cff0d8c16c45958762048c52144d783960ef610b82f881b7036c1de84d704be09e42ca8f5b08d2118c5558df914b516567ad8a7114ae117c6fc8a7489af0ef401984f701b6011426b85951dde263a2cacf5b006613dc2318eef1331135e1de8f5b006613dc02184cf09ae118c0918a4b03c606f435d86b50df61a041c28533153e151e21688a489af00cc27b80db0246290c0f181bd0d6a1a04021853314da160c53d43bd806613dc06d804506e2010c26684cf0cfe282c53e827d08ca29c41be8459074238a451780bb003a0064272859509d20f8453583bd131e38ac14d81cf048a1b3426b82170a8e288a33fc4f701b60364022837100861334267846d1a32287c1be8459074238a451f80bb003a0064272859509d209ac1f08a9d0cfe091414d81d0877b13dc1b8804913ea1acc33e867b0d3a0ef4795467f8d9a135c2a18ac481b70ec406d450d93ba11be1068ac481b7011428680db0883260410689a281b703646c48f7506fe012424c8371008613dc0f28db91c361a24347868b0cfa1d5435a8f2b073614cc4fa85d90cde097c13e827904e6036c2f7867b0efa1c8c23784410d3a0ef454e8df914b1143633f850d08be266454f84f703ca00a4024806d0d1e1d547818ab08a1b267455084f703ca143434787551e062ae233fc377099a133c22c8f5b074238a400e84e907c21a1c23589a5147e2a7455384f703ca00a4135841d0cfe06f2343cabd133a2a8454a8a3903ca107450c867f9e5614ae38386ba8a1b26740138db889ab00741f04475841a209a224c2a305b111160f284f704e63b7c0058ef0808b209c02283bb841a2a32070c6bb0d42037a022c4cf18da209c1068a1c8087142c288850f008624cc7bf89470a22143c02189330776142c506826b04e601144fe8860808714a449b8a270a1e1444021844512510116267894e8087143c2888937023619fc295895b005625d428684d109aa13147ad894b08c602fc1c386f30dfa1c7c351868f0892112c070812b03ca01bc03681a1008a010c3438474926f251c03189368a570eec28785110a56218413989468a5714a451383a30776097c2878511088a24a428485d10b4609ac518444584fa0eee28785110a5211140918933144e143c28883bb1252142c295895b0746283422284d109aa133401389f50d661aec36486a112f22a044a58a8307412a0605f846501c927d60f281bc877714ac4ad83b1077514ae2878511150214ac236846313ea24a2295ca810a1e144426884cf0a5631b46028a071ed6393c4a5452b950200d426884450a1e14442958929070e1bcc36484d50a1628344bc8c051462168c14182591507) (q (ReplayFast.packedGroup 6 0x2e0a655ccab17ed2f765ee83eb07fa34da5eecbcb07ca2f725c1c20d04022e0a7d1c1d917c9324e0298f968947128c4ac4c4b83fe324a376c503006e1bb25e3c465178d1dbe6bf84631895171627f803508da1dbc2e245479162151c44f4c039efe3d4a577cae503ca319c5778f9d028a075c601488f825604a44474c7f9f460b0c16788f695fb2bf40f281d718fd3ed628f81cc98af315c0eb8b0e9f67092471b42238a3e088a708c2011c213dfe7bf8aca9f6308245c84faf89ee01240334fad95ba07745644fab91422254162887e9f533ea45a981dd16013ea60f381db19013e9e7d381e103aa2c027d3cb1f03ae317a7d2cbad03fe323a7bfc20d1efd2b2e1068aca9eff075c7bf4bc398f2075c5a046f18de2100c1fd8bc29ea73d4c64081d716a53d4e0f281d916013cb67968f529f47246c16388e89f43226444282c511650e2623383889f3f119c22d8b4a95fb2bf40ec8b4c9f3b075c5be4f9b83c2075c6304f999592076456e4bfd83ae2ff260ecc191846118460e4f95817e118c6374aff98ba3e540f181d515fd3e567ca8b1c98bb07840f281d718b9352627b84fd0a0635227cbc51f039d3e560ec8af69f273e4c23684631a093e4e676846519c92bce62f8201189d2b9e7c98ae715d611845794f939f2611b42318b4a9f272ccc2328b2e9efb075c7be4a1987f62862633cc671652076457c4c6783ae07946334abd8cb219443178abd0b8e38f27a5c3031e953e3e7c58f8e9f233e440f381db18ed3e4667c81df18b53e2e0f08f8a9f1f316c0eb8b169f1b33e462d81df162d39e67c08e789f17075457d4f8183ca075c63b4acb84022b2a7bfc20116dd32ae0ff8caa960f2c1c56f4f7d808e019e014806695031cec0158a808f3300d423687989ef713f40de406f805201ba7b9c2930c560a527a9cf5310a93d9e1008b04991308046444f638092011c6384f618cb219443178abd0b8e1c1a7a9c30d11fd3d2e0948e7299eb2eb41f58cf49e8708345de4c97977e07fc64b45f18ce217c41b048fb861a23ea61ec0cf074130b661e846118593cf635f86b31b7d19ce33983609dbf176476f4f2f8e921612796c31906022132794c185032a02e2238c5d908e1241e4838305063a2132483c907060621ba789c18d032a021c44342dd853e05d416e45f19e2617c2791c04d03893c76184830b10ad3c0e3388f028dab1b1c36a4951885e2542783cf131d653c160788e249d3b092474e82f6903f16dc2dc881e9e0719a448e428182660a0417b4f019a162eac2048ce89de32154777c8ff06222472776c5d10c593bae28e837894eb168c12c4a1d8146109a427c67112311ede3388a7486bb19c41ae86e90eee28742f985d90f6d0bfe17f8315062e213a76fc5db11e93b5648a8ebb11d1286627d8a189d9315241ee4db18cc619847428e2b1b613b1e0078011015d3b162a581f69d7f08fc7494eb186f20eda754c081033d39964438e6500413a760c682b49d0b152c0fa42518cb219443174247865a09441234e6581da04922fac2d30be91d2e0d1831d0e963c4c7264e5d89ca13a42bd4e5b9ba60ad2081c2b50566040c0e74e4f836206d415949af899226bc2fb87438e5e1d0a28bc5170a7d1c1e2bb87069c9b19a42da85ee8c7304fc1a045f5849a38ba2f8c5f50c7217c2724c13502cd38ce2da861a915716e42db88aa9c5701f40fb493f927e16e446a4e298b76238270cc5b70b6a21da45ec4bb0c611dd63ba85ee917722ec21788bc9c0f007400c80ae9bd703e42394ddf80923b543abc75700d537765f285e917d13766195833504b5125624a8453027238723bac7470ee9019e76380669b97143c7324a238092288c77f444589c2137c2224dab827e04dc22b44178a12105a663c037037930163bb85ea95c300a40178ade95830cc431846ad8a263d2a171c0d105c505c609586ad1d3905565708af304d62c320a9c15302e2055255ec6590ca23c8a55cc26d17352aae17083409543016c0e84a95850e3cba549c4b50c592a0e09f82fa80bf017c0e74a819bc201ba154c05b055129d61ae8a6d9e2617ca535c13f026a0d0a171c2e304b5296633485b70bdd0aa615481d094730b9c0fc4a2f81920962511ce1900d528762ed85f285030a040b24a19805601ac6f0873a848f04cc17b4223844615ea05ec599017a091a50bce850709285644e83251061284e00b81f69423069475f4181899206022e0c4f30b810d660d28358941f076c7834a0d89e23c02505c26d1e39282627a8e06940f09cc7784177861e05da4fac4f713e91abe01986ae93fb13c478149c5835e3ac24d7c49f1b9511f624f847c931f140c4c749ad89523e2a4d1c4b71d51267625b8dde8ec70dbc3b149958cee3772006c00d142d263e01b8384930b143c2888c7092f30cf41a2813305f525d627a873a92b713fc1c3494f89020f7a4a5c0c501ed1a7e27a80370d3d251e28b85190cc9250e2d182830ba124de28d8f3c853f176c14f4933826a124a494c18d030a059a478c059033d0d661ac8dd9069920fe41f826b04fa331a41fcf2d1875209e2b5825a8e4713244b347078aea13b2380c5a30b951a2e041848707bd1a1e32886590c5916560d5836c888b221c0924443953a3dec51443bf850609621dec3bd077e29ec1de83bf14da0ef41df8443008a14a422286850236) (ReplayFast.packedGroup 6 0x54426d84cb02fa10d4389867d158605fc121c3a3151505fe26584350e321ce40a1817f041a0a84121417d82fa100c1ff8243139e0a8613d827d136e058c4d3417d8996275c20083eb156e2a640bc86b30d7619f438d8ac302fa10ea0bcc20902f2297c13e8163140105fe263820d139e184c259415182a20e3c4eb817f04870ec44bf802903ca3dec359867d15860e8c4df417f84fa269c12f826d01ee03244d8415189b608340a883eb15320e3c0bf817904be09f41368a010e2228ea0bfc20d0d6619f45618a8b02fe0e9c0f289a082ff1acc33e8ac315161aec34683a7134202cc0374151841a132c0a886b30d7619f438d8ac3086e05f654580b3074e26820a8c4ef041a00bc26582090112297c527836302a21c4c21b8435016215f411d415189b61bfc0208a9902f2097c13e826d1402054451d4179805e36fc0ff81d9144a286c0428f32818700e428380c313a5054601e87108187141c1068abe8113078c77d4039807226ec1068a7880f70ffc53c40658a562b0a01cc9db09ba13bc01c8065018600d403d83f908ce0e0437980890e3e111a03dc4dd09de2adc4fd83fb00f61c5437a838108c2388c55440c389ba13bc6e18089070a37b41fc8ab681131bd438a807b156e2abc1fc846708a2132c2648077081e0f244a0407b89960fec2c1843480f309f42fa40778992248a032c03913b6137427784cb00ca0ff40188dc3070a1bcc37a86ff0e2a010421a8583155e3bd454c40658072276c26e84ef0996275c1fd8583086a1c5437a8dad070211841e140418996131c03c403993b600e403b804100ca2684106897e80cb1bd438a84cb01120fec21b843501661bcc37f83c109de00ac6e184dd00f60194376827d139612c44d3407b8dfa082c24c86a309de191c0bc81730c7a01ec13e8a070aba171478b824280f71324379867d09960e5c37f83c109de00ac6e186fd0d1e137426f8ecb00da075c25786dd099219f4265839704161b241b784ef0c92191c321817902fa01ec100855705be1a740a885150db20a8203dc4c90cfa132c1cb86ff078213bc6e1836f0c92191c0bc817d02fe08042ab807b0d3a19ec06186b089bf132433e84cb072e1bfc1e084ef0056370c347836f09ba19243238ecb00da075c39f85570d3a12be2cc84af139612c670989c2895f27c44f389e31bb6277a1e1c9cb1c46269a121c46d04fa038a0a8c59904da090a044cfd71fa602cc4eb407789de01dc015873b1bda3f5a03bc9a1006e37b2020c6f90e7201dc4d0899b07f6119c020407789ba13bc0158dc300ee119c2368aa91c4627ea03bc4ef0df21ce432484c702f205cc31e807701123f5c55b8fd31f9212bc25880b30c2a0534354858481131be439c83fb00823f5405989ce80ef1bd438a86f90e7213bc265807707f601047ea8435016215f4105827d14ba1bb40f083c7149901de2638fd7156e3f4c7e4827d095e02c42be86ed0c2a078452f83c7149d01562408a9707ca1cec37986ff07822afa01cc9db023200e2020c4c71db500e601c83fb1fa23f4c7e4898f0dfa082c37c87390d4615f403184c702f205cc0bf820d016a1a54352855d0082269c23684af02a2038a020c27504fa27ac1e389e68073018c27786490996131c0b9817f0c7a00dc6e18fd71fa6263c7e486f30dfa1bfc351867d155e010401c8a010b0a1d9c34c80b50b9e02240ff820901ce0f0c5128a5f14763d1c54c403992fa138426f84cb098e131401c80cb004201dc1e18fd91531010626584c9008201541cb8a8a9fb3020c03f81109b8711846e14fd181623f441fd8fd29fa302c427784cb006e3f5c7e883849faf0ff44eb4dc3870e370c223c4c70992165c2234fd5899610dc7e383809db7184c25743c18996131c2a183c080d701ac347871c9587132c2648eda8d5f078c357407980f20f0a4edcac3041a276a7e9c4cb131e3f467e384369f93132c7e44ef79dee0e127e7c59b04893f36012806a9df3011c77c4fcb8862235a79fc0851e7d3a7e19c86329b17362c0e94e2985d23a7a5efc56b04ad24b62da8e28925716a42d2866491a324b446885b712550fb65ef8bf5179a0fb45f74fc9931e3f1c21a4d9b9b3639327e3c7170ded3f162cf859d0cc93c1e0d286711e0e0d827e1c60305f5185e2fb849d0c2d3f060d2831b06bd37260d2830106bd0c164b483051205026e04d8dc89de302b42bc8ef108513efe19985949f7b19142c54eed8a42199245bc4db09d23bb2455c8ab116d3eee07780eb06aa30040cf81311c053bb62ff8eec916f238445485bb116d3eae0d882269de3382c1134ea3834a0d7a6a5c0ff0249038601980e1037917c60d285f0941f16e4759476f8ede352a4faca6d06c105c60d08325011605c24d1c33305ae165244ec6590c9a164a1dec53b0a7a357a074c3bd13a9038e074800501c520be182882e911320c444e83111111241e4838ef0804f009c50742238a96088a427c66f109d17d601489f48a4b177c2fa42478c0e091a02fc52500bd23be30489a291cf0cc475142c39f560b0c473890a85870b0c16788ee91cf0b1c4734d3588060fa45d24bdd9a6a1bc63788bdc9f7333e40ec8c5a9f6f3edc7dc83fb08062e827dccba70812338a7dbccfb19d60ff45d64d37880e0fe45d34c979706325a650ce11194207fc5f34b85841a08045c24b838416)))) (q (q (ReplayFast.packedGroup 6 0x267431282bf084a369c02a85cb030e06540538e2312ae219c4b389691c3a0eac0098445138a0aec3a5891480cb01e40028009048601dc26480650cea172c15f850907ca0e5424084c301e2255c4b484ef0ac2132a032c005001201dc26480650c4a172c284896500f625a20b9c5090b9501de12181730012193432880050b4201dc249818f08560e8c1ca41738012193432880050b4201541e48079899224c203bc009000a189432686510b4201541e4864302e618f42648931098601dc03c896480ef25a44ab84dd0ca216c433c82bf122a091c18284b280ab10941c08da6801305fc00284c70992258c03b80550012219c0cd85cb0a120e5449883c9081d066e2cf85a1126500262648969098a12ac4bd84b1099225a4263896312ca066c004893083370f241e185a1082e172a02ac4c900ee25a42638963000a015428485050f2e25940cd807b1261066e1e4841282a304fc1e080d509bd015624c8723000a01dc15f84c912d2131c4b185b10c86172c2cf85a100aa24c41e4858d096e125c1e088bf10ce063c48185d506222594700878b0f0a149436986c511ea1e0c4564055800a01dc2e58499099213141f184c302a20e4401d8055104210cc4b285710b263f141d2819b0855054626384c912c600142d0859f1e6a167403b8969089a05442b8896500f7156c2234077898e13244b18005098a180403b8495096a24c403d83e50612369c212819b07023f1470e801307222f72184c4c9098e258c25a89310972219c00280770fa21f4c7b088db01ba13bc7298bdc80f713242638963000a01dc24a84b5126201ec282879709a6259203dc4c70992258c0028077092a121c25a89310972219c300851509de394c6e982f7120601ec46d830914aa0fec52f407b898e13244b183d50c021f443e980050b8e3d8403d84ec8a2b131c264896307aa001403b8495096a24c425c88670fa21f4c06e88db0b8e3d8427684d312ca14ec2c9407b898e13244b184c5089a01ec4a385210b2610ac4b280a308662082277ca010806269a24ac4c70992258c300863080ef131c26489630c0200143158495079224c4032c06500ee2ada24ac4950b420f0a275c13f09bf183417b44b389661e44377835e89a7132403cc43300f1132e557846314f112ce3e887d30c36129c49883c9133a10941ce8396896315c47e285cb095f14142c9448589c213ac2e5438f8fe210cc458407b898a01ec2268665090a0e3a226c97707f625f2223cfd714f1054600284c51f8a172c3328505090a2ad45398151156d10ee28285ca87cb0014284843b15320f9453c443b87d20fec53444378272008221ac3cf086d0e060c78423092d01560d48de680730e742bb842a800b131c2648963000a00e44ed83a700aa0e0421284270cb2063c24b4055874e001402a8425000a0e9c02a85710876132421a896480ab05fc01c89db07520e8c1d58a77133e13fc2338055156910d62648a1d086a208425a8433126110ee0bf89db099225a42da8722886f12d42074435884a109c32c8e888787114c24886591d150f0609f8e54874f132c2648948872f181430484ec854315c46d340098ab62ada002c009000a132449882a1075e0e5603d838f94e60fec55b407b87f201ea150c039156a10044e940098996132400482428083028c2154005898e1324002896309961324004c3c9129100164ed80090072090c2408041076a0ebc1c084cb099200145378997150a00ac02483970cfa1bcc6f68aae800b276c01c824309020e040048041076a0ebc26384c90b2e0a841c787090e0a1a3c3908447089a1184002800b131a01a405989ba854329941508990871f132c2648395072e134400080491b862632020c381099613245448aad00820ec453b84ff08c2370c2238001071d010655683811512132c26483b7133e01040248447071f3b941cb438187460eac1d4899f14ee2ab4150c02b09fe370a121c4c70992258a020ce47075e2ab423289fe807300e40208151137608340204179842e017a01cc3a3008205442c184cb007205e45398a6507fe2b0c049843482f301042c1803913b613cc26583b100ca10d4389867d158605e44c8406587fe100c4e7403993b601040a88583001200e41218a6514fe10341068064848701042c189db02a200242658ac30e061c5c21a83e3080626ec032ce47076201920a8c58307f63f22020c9db0082054453c817f08ce11b42308ab714022abc06584c9074212d44b485b512cd05fe264895682a3275c1d889a100820f8c26580b3086e054438940798c762082032c9a712fe26fc032807881271c5c38140778802275a020c0410762024c4eb80b3134101064ed84f3098e132453c89d707fa00c40208dc315322abc03b8ab7090224ba03bc46700ed010601880410e160e120bec2770b8105e60f28583099610d438e87150e361af43ac87530bea14e429985b70187134c2b1403989960fa41e084350e2a1c32004c0c313b6002401c41518cfa2b0c121409389920ec41d189a1151600a40f28dde801305f42c189d702a2136c265800915162b0c38487030d7a1c5c049843701660ec44d0409388020fac55b8179153100260be858313ae00bc0a8814309b60e9c4d080b303ca002420083eb156e2a640bc86bb0d1a01ba004c0b3099610dc38e868f0d263f34004809282fb) (q (ReplayFast.packedGroup 6 0x1eec3d9867106b61b9436282130c761ed2258c7a5052507ae18282fd012a07ac3d887a7065a22f4193879f0f7212c43d942938f5e02541088305036608c41938363052619b43d181c10f361ec43cf81eb011607545c047a3812a0844118830506c606c40d987a30f5b08041068b6e8f4b01d43d247a7860a1ec419787bc8f4b06c40d98fa704021e940eb81e115e51e960d881b3160a075457a47a3836625ec3d0c1b103661ce662881ff16fd12c60d184a50962081c72f45638ac6104a392cb7103b22eaa385c1910e711abe27d870a811313dc04445a984361c92149c2d70525112e2d4844a8b8b0b542e242dd89ee1aba080c10105b91e761978fb2800b00144e34759800a2a8a3a3c377042202546004281865a0a02392c54b1b6106061a58180894712a4251470983ca3eba2e7c1630831158e20c84b707c10d7e27d8562860b0d7c04a8305036a06cc71b87c103d606cc5c185ce8dd7082473a8b888b9f06cc7d8430586be1bac2e781b503660c6c19283050e4a1e8a375c5cf036a06cc3e3835f06020c643e187250f4d1b9e07f82b88d2f06141b6466d836a06c438445cf8fb60d7c0da81b3064a0c3c3e087590f490d7e0d98c9686bb06bc70f40958f5602544b142f59f462dea04ac7ad0f4208b404a879c816b0ce40b44095836206cc3d687a10ae6089c0c7822b036a1f1404a861d0fb63f0c37340958f5a25dc3d081b10ae606cc1158227032a1f3421787c9012a1f140d280b505ea1e94045897f0a521f6416781b503620d743db85d7057102d637487770f5a25dc3d081b10ae606cc1158227032a1f3421787c9012a1f143e780b51c4a0aec3ec87d10ce2176472685f30fb614a43df40b581e21eba04ac7a10f5a06c40d9822b0ae6089c0318095016a1f3a04ac7ad036206cc11587c5034a15cc113809505ea1e942e786970dd619b41af46e78f823724336c6710fb118763368fc0816b018c3e281a5030e063c04a86e70fb618743368fc11b9e02d2373c4bb0f7e0ecc20c461d8f8a06940d987db0cda0c6c7e08c970dce1d1c3ea820d0c391f563ed8499093a059c3ea80f1117a0cf230ec66d0c3a397c3e088bd0fa91efe33a85928f431e843eb89630f3a1eb44bb84310f991ebe0db87ae8f431eb40508dbd0f5a08a47a842f585fa0bd43d087a3061a1efa3d0c30106321e824c8c1a50ce50c163e3830f0f7d0bd60da81b305e60bd40c78659060926361d7841292ff06c44bec7211f3125ee0ea8fa492ef02b42bc830480ab01540964963836632824a0cc4b176d0a4e0da80f106660a4a45ec13f11791c7632b864f064e1c7417b493f8af23b22499c3371be924be2818f7c924736d41c2490388d2118c67f48d18ae60e5242ec035017e3c341c34317862e2172464c49f095625aa460cbb71a42051c61248bf8346068440148bd836a06cc30682fa8923125c2488601098522ee5fe8ae691573d9c58f47918bba1e42423c5031bc920e65658b06902b0ca42ca47f5835e0b5433b832b06d905d621f847302ea36ca3e9c5030f0d1f2e2ed82c50bdd1d0e2ec874302591e0e5e2878317c11e4621f8dea8f0711845f4475986521c923a9c363192d1d2e33c8fbe89630c74258414f829e3a8a39fc08b1ce51ce60c986648e5f140c66346cb853a0f943658d990a651c2e20e86d90e163c92392c13305e51c8e05f80e08a67144c791452b8cae18ba1bdc5330a550dde1bb837b08262f743e5472183ca3e7238ec18306d91c6e0d583371c3d1c6638c8d2b0402325238cc1fd0416329a38bc571084905a60d380f102d11c560d38eaa8e27069c724470d8956216a307cfc708710bae53582eb0c1d1c2616a8e3a822304440b345af8c9a16ba382c48109811bfe1aa80a50106067a36ec6771e4d1b661fe803107091ac61bc84e307c11aa6217890e8d4b10bc4524699806a0e1234ac8bb0fe91a4e01884f50a22285a33dc503102919262b88eea8147028c15046478a361852321c4bb083118f616388c08c2b03fc550419b8b32099c0cd460596a2038a2e2c1af1a95170624381408b3b02142a881f68b0b14242e9455b8cfa3caa29ac48108ad14ce136827b04fa303a295c52b04d609e465c452b985209a460a451584be22aa277c677066e22f2270c4db09d2174a17fc83905fe3c7442344df91920c0446744d38ad60972265c0dd0d2a1a940a644c9843a073a262c0c501ee042472844b38cde1ba437587770e923ef42f944b18cda04ac2528e72892b180c6fa4483839a072c2718a12861706340b24077861601da226c1f300fa3aa2225c48308a1111e7c98c1c886f386443d43a7874e2fec5e683fb17d1105e468892d127d102620083ff17950f960608fce8787030450543a7874e0ff42048d76874f35342018d3c872b197464982b6870307f45c8423f87f608fa188c4e309b614fa184c4e709c214fa182c1b31f550b7612582b0848f39bc0b24245970a326c0ff8bca84871444299423f86fe1db41fe83f917e5066e288829d03ba14d43a686bf0d920714005824482ff3e1c4e84139817e11942cb844a80f701ec60a8461182501ee2368463199d01e609c80d680ef17e411f82c100ee176c3b98a5880ef1b4436d82dc80cb1864320858480ab1cbc3924005800a0e9a004c13d086d001612180770012194432680050c8e13240328e8d0792) (ReplayFast.packedGroup 6 0x2754074840b8cbe17d2203c3af009626d21f9cf5f149600a4230895b0e9e1bf4430868f009218b4034419d89fe18c2006c4e50ba1001e003811b0c0a101c006800704fa1a141d787c708c2048c3e483f308de097c3a7845913c1003630280b502fe102c7ba8a9d13ba0034203819d0316133c1d887c90ec602e4408440b8c0a2814019800d07e6102c00387c71a32140c09187c9070e1bf43478db90c0a11bc003825f03ae116450f400d8816181426787c518da0ea41d5800d0d0a1f2413e83a30f8e34643a747c58c0a1f144f947c98c0a269413e89828f8f181453e827d13dd1d8e3b189f68e9f00a43a78eb88f8b09f454747638c0a09f4553474f9bc210f232fcdbb0879196e7c489bc8c0b11bc05a817f1e32001a237c00708de196c302827913251816530820d137111be302846f04be197c4c5898704f2168c4c08e770095197e32d860501d227540038a270c0a102c237825f04f2296c3e28509087a295c34784630dfa1d8a32dc6050a0a001c237825f0f8a250c13c811b13c918163028a6304162b12302c00704f609f408d89ec887b00a402381d700d9102e21e8f5b1ebe101a003c65b000e294c205827b1481102e32d87c70cb6001c529827d13d211bc515825f0332197c1708e95124a0adc274874e800f196c2378a2b04be066432f85a3081603a40df82b7000e095c30282e10f8f28841008a508817102c282865b08de374c515446f84d209ac11e865b016a05fc3e3846f13d23c641f9446f84da02d40bf841113ba02d40bf841108dd1f1e4f6865b023629023e2c0b502fe37e42e885a31459196e32d82750a19196e3e282bb0332197c07485050816396c32d47c58576097c05a817f0f8a18143e4862b04e6098c34287c713c91f26139827514091f1615d865f033206fc15b865b04c60aec32f8199037e0adc12f827504e228fc5318e9505c22b144ee82071451196e15d80b502fe001c20887e28ca73dac515463184de3bca316c9b501662922302c60513d209c44f6460584e609e452043e5853a0f922f3c26303c21bb22f2c0350c09101e26683f31eae101c4fc45bd8b321a0a0c9c4cd147a3d5c55840b5832602d21f3c7c91289064e0c985e707620ebc07481bf07ce046c57f88a687cf16f424c865b0ca618c42f383b103160ebc0cc8509024a250c2f3818b0332049414680e9037e197c15c867e832702d41d785e7016a0f9c22f865b0b7a194c24c8631032617943428291007a03dc00e80e9037e197c0cc85091ba60ae426684cf0762046c1d18aff0ba213a41f0862d0f8a0a745238a49083a29123e2ca33146a1074518462d899a220421f8882816b02d424c841887cf179c7ad80b507c618b4538846913f2046c525811913320f9c3b4c9d501d2198677c89748c5b179c7ad85bd03261794316865b0ca6126431889f9052200f407b80c9146e27e433083b1075e046c1d1899913aa1efc5258a9f150e098c3e287088c5b179c0c98f5b0762266454f89cd033a062c0a380b301721f922f3c5bd0932196c329862c8b7b064c2f385bd12c1179e26688c90bce127443745e7899a232443445e58bca127c26684cf12991796267885e8b7b064c43184cd0b79151646684a5836e2262251c0990ace15743b4440b8332062c1da8124832712640c9818b0816059a23cc0710041102e2058f5f099a11e44ac440b9ebe128c06c84cd01e2102c19884a50096273422e811b08f226d42a288dc894b02d424c83af0831102e0788f5f01b2179420588e3139a012c08d8a4b094a2acc23383af14e112967af84a50b46098c51b45e581e2133424e88dd036e22ba2a2c0d9009627741318f851365128e0c98499031605aa205c4cd12d225ac21f896087cf3d7c5388503006e0e1408d83a9076a1bf45258a8713321a3c02481e100d902d61f3840b11a612640c987d1016a128a205c3e7081511e623c8545041a179223cc9d9139a080423c85e6883f107c72247d187ce13343e7c935127a1274493440b836e227a203c27d15650fce1f98a0504da27921f9c27d04d628fa1f3c40707ce0ffc1f98a9087cf2a6c1f38aa4880f3dbc2038a7b081626f2203c405080e2762251c4cd0946218c42d849b10d1128e26689ad0946249a0bac78f0dc61e2c39381748e3b17746f5469785a21c7474e82b50c9a1a5a3e6cbfb03fe32b23e4c43112b91cf61a7867912551a0e27f8467080a184c341873c8f8f14147b247c58862237a3e1c6b31ef51f0613e8c0c8f53180454941c183821ea22e9c1c10f55129628285d280bb01744784171894a05c236bc08d0dad1ef609f860d1d86035417b47bb8f66059a3dcc1a71c6a05923dbc25b195d1ed605580208617069c18545398c5616846d58e2081cb10c43f8400b8002002c0724537806e0784771872e8a3b180431744d18a72134429b43978a3a3bb202ac0550f210dde1bb839680130ddc004424786ee091a3d9c3771cdd1ec61bb8fba8f5f0ddc72b43bd86ee0ef23d3c37715791e961bb8f128f470ddc732470786ee1c1a3d0c3771d811e7e1bb8e028f370ddc741478186ee1e023c9c3771c7919b61bb87928c770ddc6af44ed86ee226a259c377110d00861bb802089630ddc276429383b235ca0f5c52d0965070604a830509620d8c14987af03d607040d881b30f5a1e820f5c2d305760c1417e809503d6))) (q (q (ReplayFast.packedGroup 6 0x82c1068b9e93bf083467549dd974e276e1068cfa841f0204010420393b6083c1018c8e93b7337c1038c8693b312fc28e84c28c7b0b1447082cf0c79275e7d2820d04022e024e9cc6704163d4a44dc1f509c6153c06d889b03e90bfe4e982fe93ab14642f149d386323bba4e8c6750c5d273e27b8a22939b0f8c54049cb87ea067c14b485786260c7c19088569393367403749c784e609d461d49c592460ad24e1c9231c5d27061da86fe937f020451c49b99c6a352c4dc49bd8aa612c24d9c34513660d020d4c1a9068126ee04081f88c170e646ea460785f6181c30548c99d6e23244ac49b98a360fca4dbc0f30f4526d613f828b01ad25fe1a880db020e25fa4d6c6571359220e441844c936709fc17d49b18bd23262174c54f05d126b62a98922935303343a2460d8c1a2a0a4d3c41308320f3c26042e985d207d24d2c4111c3926861e68da6933f0074057494d80b6072a311c6231299038627b80e0933b248c06d499b8cae0b9415a499980ae07424cbc0fd00c1264e1698e2e931705f40e8498983421fc24c3c46908b5260e22d846d1a51260606b802092ff181c258497b893a245a411c82300d9182e30584b092ef138c44d4975882612dc7bc497388c611b45f749638822033e0678e1c92b72d745b6846116c9253631480da92973a947bc470589861c142094947928e11a42358cec928f339c2368d0888cf119c60f492b983e34242328cfe924717842ef84b09227084404a835503da0b9c259806a91e307e4274825c917b153406d489b89d2178a088c1a70221207e1368b948ff7207c3fd488785ce0cea441c2e700d522060c381950dea0492439c07d015d21c60d3816490cb00c43ea475192e61d42430c109022a01aa413cddd174d066e2f484f3033520466c88bdc8fc70c1433a83bd0c5d1f6e0e887b309da01aa39dc4fb07f6183c39d47d98fb20c6c18c88648fb3244c19288528873285418c831b106d024e04984388faf338413e8c168fab13d450b47d1823a042c03547c9808e14446cf47c7821a047c03547c5976a2ecc20e8bb68f63248c23d47a18f6601aa3cdc0c900411e6627b84fd17ed1e1e0c7819501ad1cf61bb873c8ed30d1455582948ec70024249475d8a0200cc7aa474f9c163b0c7bc4745833e09623a0c74117aa07fc64f4741840208345c3473d8a9a0f8238ac60102811c3e00483d1010d1c261398263182104ee5bd81d5174d04de09d813700411c0e3d080b88dff061c72c46f986a603fc03546f581da03cc3a346d9835a02840354697827e382a342c2d31e09199612483270d2d197e71884128cb71d1c1134653842e16721f2c26707c9016e02d805700d515d60c78dc71b1e15d4215462d89e6364a2d6c0d51c75116e2d6845b1886119c615445b88b6117461845ad985a311a2b5c0ad1a7114be040806a8a1b06ac099832902c90b1615e887111c20b144394007800e1cf202ec00700b90e5e003839689af001c5ef44d3800e1bfa088c0070221133e0038714898b001c26244cd800e3cea226c007089911d600384d288b3001c61e4443800e209a220c0070f611046003892a87eb001c7e243f3800e362a1ddc00712950e6600389468707001c6fd419f800e15aa0cec0071d55033e00380ce8327001c3cd4051800e01420c5c0070eb905f60038e26820f001c6e240e9800e041a062c0070189036e003866480d7001c0cf404b8cd238ca022c41d009201ac21c40438ba23d342e54007800e010c1f9820d1405010e003804b023226a2005cf090705001e02583b5082227540ec800b077203a40038ac513ba081c221400793aa036c021818b006a275422083f50df21d142f4817d0b2e001a021c18b00960114091819d0ca6292a003c3bb031600d44ea844107ea1bd434084f50086001c29787990b0616640c940458316275427a80071f29002e1dd818b006a275422083f50dea1a0427a80430096002c54d85830a5e01140748a9d0bd2048c523404593aa0764208400b93aa104400581d90089002e1dd818b006a275422083f50dfa1a8c379867d0086001c23d80db083a002c1cc444183160eec1fe83fb13b11046003818b0e5e1aec37d8503006a0eec6f686d913b10fce08c804a878b168c54a43bb8316012c1da89d509ea046431641999d5a24ea0c5c65b0762012a0bfc5130d3902d623d841d0e1e1c0a025c441009614341dd81e10052001c28081bd0d761a34765846f1b7211d41e2404b8776062c1f980d9016a012c22c89bd13b20fec4e440b5899a02d40bf818b0b5a12fc1dd81e107e6104415d8199099e3c1473b84e907b22f7426b45ad87c60eec0f0818b07e602d40bf841109af001c37684d688b31da402589bc87e70ebc22c418b831606641dd82bb02490eee1f980070882197c2d683bb13aa079410686ed07fa2a921ddc11b0a060ea41dd80490c5a02cc1fe87868b5b0fcc32f811b135216b47ae8503000e31ba32fc441000e197c4de89d9075e0e8c4ea89c1139207942fa8e6313f9197e003820d14f60ebc1d189d5151a101c55246319dc617d2316c9f7000e3e5454f8f5b1ed62a9c0ce8a348c0b137429f43f38332062c1f980d90249101e059870887e7262401489e9080e290c1f98a5308b20ea45228a490092181403480b313691816014868f0dfa37b4528446f8052075c3a04459800e) (ReplayFast.packedGroup 6 0x228c43f888b00ee2282181c303105d06a60d48ce68607222418e8303112520be41b882f106128ae25484ad12c128a644288b510f222cc03b88908a3b18cc28e84be944f13a42a789d501b526f63c989bc944b17642f949839a52260c69f845a8db318540d6805b0db2073a510cc6303ae2c8a50fc5731f690f6e04183da943b016c0e74a1b8a7a12c250cc3f51ced285e02f83b685930b2416788e0942b180c4e846018c02036a509c5d90ce229b41ad4a0583c2075457c49ff93fe28060f181e1165127fe66e81e5161d27de23684651a2527ce338835a93e303cc0768020939f1be41718e3a93933e5c2c9499b850a352a49ac3f5052924ae3d989fe91fb3ca409248539d8603543064849837e07340bec9ab02f9041e27184e90bc6041a421c8fd061a214a41dcc5903be2c42043c18d010e13b240dc85710760c6c42147d386020c6442442f384920bca3aac2971d5e0972331cb1b03ca341a32ac46b125518f612489928a1724d4493849f10b511ee44c88b3112220d4162c6711e950af61db83971d6101161a2834113360112140c3f50b9508b62568834835334dc67b83fd1751028e260841881270d44035406f857a18f2034c6550cc6164a001c0a3035a024c034822d0006017c2be80b1195601d46eb8de31ea620e46f4805d00de1a3c3aa83790a16206a051c1ad000608b42ce80a300ea06a2117c64f1e8906a66f18dd7035202e2049c09300ea378c2b88663000606b402e8eea812701a4116800300be15f405885930caa01d46f180931efe2b2c3e484f11bd206b44e4805d0a160de2049c07500d2164c32a822d0006167405183a30b3a378c02f841317ba024c0d684cd0353017471f84e306f1024e57f889e808b092417d400380d201d40d480030b2608b42be80b1008a35645ea8b370e82009427b8ec50536005c7cb8c72808b01a403a81a90006164c116857d016201147cb80171d8a20e45028caa808b024c11780930b3a281402240939ae632ac2ce8092835301d403480030b2608b42be80b105021d0476280171f2e0b14278820d16ee06a456942c5841a2f4a140c069045a000c2c980751bc6198c1408f97035a016a140c57d00d208b403a80b1058a167414042c5841a1e643e989cf13e211ec1628ad493e30b1456b47d397ca1f4c4f4c3e917b5273e1628ac88127024c5fb47a3806e14443d147d393ee2f923e4c201041a2e3a3d1c1d90fa90fc627b82c5805227c20d4c0290535000e034822d0afa02c403a8003035232ac3a0822f940a20e20d4cde30caa02c41178d59166e13dc570829b035231ca117c0b1045e2fdc5028ade845f16746f18655016206a47a98045058a35cc049cd6319020fac0494045968227a43e94003808a01d4034822d045e19d42be80b100061d04140c839040213f41068b8f03ca2802001cde300060a0214dc1df0f910a0632a80b109fa08345698bd3005207943e48b77035306a40d6894c8007193432a82810caa193c00141a9835a1be46c6807d1e81000e10684fd0b3a378c79480b1035a1be403e809f1e82046c15c8d890352000c14d42819bc63ca405882d9035a097c226894d0502082c10683f112fa13f43d18f7a87e300a46c483f1159d1e8e35d86b50d1a1a040378eff15b9011603a89f300d208b4117864f0caa19d42be80b10f46284c0228cab0e8220e40f082c595c2273a022c0b11426378c794859d058a0ad40d48a03008a2f541048d1a808b01140f081e316a50116570804517ee2b7c3cc8a22808b082468e8b2b07d60112509ca1319e10b160d981ad1c8621844a6803d00fa027c7a982c494272c7c6858a0589ee2b844f847a380ea27cc034822d045e193c32a86750afa02c43d187411072275c0f0820d0f322806100802914462e3a3d1cde31e5202c40d9859d140a28040d482b5035a390c05c894d007a01f404f8aff058b1e8c1624a01841a27ec500800384162ef45da8acf03ca000c1f4804483530b840d4844c940b27944ee820d174a2e8c5d58799000627c21c0cc9704120e02501cbe70412348a500c20b176527fe09b834093f7082c5db49f380d227ca102cb81040a2e7a4fcc4d909ca172a4fbcb7d01262f6a4f9c075076d0a6e106829b15ae2f944f8c1e5144527be1f08487083127b64df806a9137020c00483e08c1f0fec3078dec8fa72c0459b8093167111ee1f4809388f6107404947b1848214ca344c345068209fc3064537808e075c50c429b841a2f3a0dccc8919d501a60dc822d0162328403a8537035a02e404f8def07521d0403483af048901a641c8049053600ac03486890d1e1afc37e8ded0fa60ff444d8b7f036e14ca29bc1b900ea20e4650822f045a02c470a83a90e8201241d78245005601a434786fd1bda14dc16c825f0fa60ff43d8492f8d1e1bf44c74537907201244eb82bd0a6d226e1fe83fb0f6324bc5bf473b93ae078441c41bb86a612c4491819f020506e6116859d014615f4058889b00ea06b405c809f1c7e24dc2718379131a0ebc5ee889f03723e9c16981b711a506e60dc81bb041a1ec40eb8b7b16ee2dd439d8b788f632b4456b8ad515921ec4569473b883a1cea4f5cad703ae2dea4f4cadf07d62ce244dc0751bae14f429d81b30b22163c11681ad113602e44bf8e3f09d227524f3cd3519e92796566820d163d278e1048bac93c3)) (q (ReplayFast.packedGroup 6 0xd3c4cd8a19075206bc29e853b045629bc03d8109032e001c19584d71942091439d834307f60ff441e8878868720e412287410e7600ac497400794de0d3c00185d3000e0d0c0ab886114fe39fc053879e86870d0c261885307db08fc28584171b0a08046544197944e38ac441400794de173c003407b8b22163c1a7899b14320ea40d78a95045629bc00181250dfe03ec0cb842b134a0fb41958a5d14fe0f8c122873b152e01ec45343ed8b1e0d3c2c881af024a03ec4d280030ba6266c01f84b307521bfc2158e351432268c53f834f00060fe40428977082e130c24884050fc20fb24d1c58f069e16444cd83a91b1214f429d83e3000e25dc41c82450e821cec497c92f1b71266e53781af1346266c71d49a38b22163c1a7899514de0c9c4d1825f0456297454c84c3047e2a5a54cc22b0b22163c5378327069e297412f83e3152f1cec4a34a9594de06bc29e8a99152a38ec3c48d4b0bbe374c06482851bb214da54ac22b14de0d3c2c8858f152e0cac54a4a97953214f41a785910b1e0a0454b85379f6e105c67e8baf1a1e33b45908c61016614da54cca6f035e0d3c2c8858f153226541958a9b1c76352c064844295372a645378591069e163c195822b15292a6629e853b035e08ac53785910b1e174c54c8e3b0f12352c0dd85a7050a249440a89a695330d3c2c8853d0b1e14ec54b800712ee275a003c22b14de0d3c2e98343020e12c4003819f014618342ce83c0952f0d3c2c8858f045629bc1938a9594ba275a4a3c6ed048920ce00183168c931e5c3244205840a20cc04587ec88cf251c60c846718452a2e5458baa95271ea47bc4a9180fe0f7a4f0ca8f14f6076c10389e08d27000c2be8a830d261fb2547c0030afa2a3654186930fe1021e0ca80868d272a3454580b316221a4c57b4a8b959a2e840158a8b16e12a3658e80b317552a2e2888bab0faa2e82544c835064a22d2116c561045a2fca543c3e3045e08fc5ee87970a6a121c02e4a859a1a31840ef8b2095073e3467c8ce318b61a4c5d34975976232441038d168c93164c2b684130c92020c44a464980d20172177c975083101762c983b700ba1922159c1ef06a6248c17782b294ff1cec65086a58d4a227a52aca55113d29f60c7806094f72c7c62f81df1a151146208845094f30fd421d4a598d522422165c8b311320b2c43c46a58d4a1fc242cc01914b1201e1488df88fc3201c048808f0fc1201e42c808b100d29de0be8a1c948b29146584a73807a0eea442c88511660b0443c4a718cf21e5a537c1af0cf20db24bbc22b141619e440a82e903ea3a144bb4a6d8c56130a534c3a5082529961b382e901b5295652a870694c70a147b44a5f94be2b32530c1f1044d297e0f28baa94bb289c0fa4889885602ac6f747dd873212c2102c091011e1f720f3c579015a089a0edc2051f5a079c0ed8b7c8ccb085c24182310cca07d444481f2907720ec6744483842e120a52dc0db072e178a52cc0170282016a52bc923056529567d381d503c208345644a5389ea13ec68549e39842301c1038b5893c3323458281df189d08165d58acd03be2dc2101c203040a2eb2383c9e113c61c1a528c0cd04b905c62ae866b02e1293e67c81e5162d293633c881494971c6c11d4a4984363b12523cc8b040233ea522c26d19f9290e02d8dee9483055c02d4233869e08ca505c6790b29280e066825a8e0f2e7c1068cde8ce710cc3fe43618e0e10921aac67306c2213c4b6423386aa08c6119823093f7382c214495184122fda3b6cf431a5d102665b826b18490a4e1498c78847f1db411f8408921b10cc4a846a98d52200a204c4091a8a100c5e448cb92de20b42188954907b2ae45fd43eb97ca08346b9405591d2245c48a805511fd0e061f58d608647280c10689fa863b2e0c1c04317846237c411d4315862a232c41e831d11a908ce0018232862b0c54486832310a10c5618a8316818303040178a0a947f3cfc214420f841e01aa0b0c16102b601aa4c1c009092d253e1bb8492905f19744d6445b80420336066882e880b260c22d846b080901ee131807a8a6b22f41ec4257929e13a429a40d194ea168c049c0d1019a024c12b4a3d917a0f7a518ca31131d180633b8600947739741fa48bd8a9222f251cc481074128ce46f8fcb0ff9233e1928319119d0fa620183e917b12676519859c86a70d4c4ce4a379a422f8c0a28c36946b3a941fc465f89c6136c274865e8bc317846fe4a339d4a364249cc809123e10c449c4a319b6a3e0a4bbc97701b51816272860481cb22c407288a4945b1c1c21549ef8566177c2e549c7859e3a9a4d4c52d101905d624e817490bb118c42e4247860a091a220c1a70881065e0cb89a88f9719c43e543bf8b460efa342c0ff0d092716240840d09b60f7c00e84dd08ad05f60df817c829f06840a7473f86321cfa3d3c3050f4d26f6253886e930f28ac431481184f209ec61143f987c62042005c035001506a61fc81a89217174c4de48a385a61e22450c9c71d9d22564f7841291272f7416144ed856a393c276488b860a1e7c4384875938a06c41584831906221d416582c9114121d644a82cd121520c643a82c91195101622f89871a850fe620283f910612226271887f802e073a41bce23092d1ebe72787ae880b33ec671840519ed20c62008ba0905f0344035407790ea) (ReplayFast.packedGroup 6 0x8c2241c31d0906274a3e4c7c91955256624b8a7d13050ef61de889c9233167418e491384022e4a467c2191225206e467881a8f6b200c3da8918900b2fa413e8b628e8b16d4783434d81360d34402435186a21d12250c961094225624d6c08b159e077c5b949a797e2079456d49a381e2130a1f3c8cb0b6a0f9a4d0c4ed0cae260a2d6c5ad1169267e21788d68b9b0a342e6499b8ae63e5a0e9c17d03a5261e1d1842693031ecc4c0406993f23b640344825904a2024250882c9193206421789448a4f036c293837690e7046c38a816c84430884439463b919218ea4bdca4f03c2078c59f497783c2078c5a64787844e1e1c32d439d873a28b24b9c07f145925ae1db805f000d256e6df84f71dcd18b63468f30893b2364471849d11b9129e24d84a712d506266ff8188894719ac25141dd83ba18b21f4c3ff07d11b761948e668c030d3c300454b86561b72112c54b04491e6e0da879a8fb706c43ed483786ee20da0c4c1891371128e21884a2928331fc7d0463b8c76218a49cc61502490f9e1f38818909720ec1cfc39f10790c06180884a926b2d9c5fa846517d524be56b81e517c924060e180291e790c8657f80e48627022c420430786260c1c19089008297052c51b490f996a33b2486c995047523ee04382b48eab034c3aa48c1947e079a454c0a303ca2b9a375c6eb12811f7e04787de844b08947154897924a28bc07f84ce8c5b17a4316481189ca177c08147d780e2091a138c27110221f5a23cc07308f1224e50b8afe84e309cc1388275185119ce3398b30911b033412a488b964a02cc5dc4181813206022bbc39d0aee109202ac0551221214e429846b08ba30d2055c42900be02aa440c033005e2d8a0a5c14b118121864298d6508ca30da429cc3b1ad6117c6b848518a0211ba41ec76508550d461a88254907700843b289a08a431484738440990a60cfa0a5c14902962d8a107c20f004109a6204827904d2304240bc95f10da12ac4b847f38f2a0eec4cf80f68fd73ce444584c28157109c21280ab1f2d1e7e3cf8938830f063c0c381648fd306fc0e589ab14821e52178c2a5054e0bc4385806a8fc32d540eb8c828fa707940ec8b028f6b10c4487479f921a205c21688288edf0e3c44f4765814e1ed2373c6e705b11c363868c668e2b130c79c811b10e1057e0af815900d50bc603582f114051c36134827b161a079466946938822388a339cf9f165e117459945c3834e170a2c3c52d0b0d19264bd891c8c7721bc24e88688b9f261c49345c382da383449244379b4a14ca1fec86b0fca10c442f4093812609621eacea510fa079a177c8d30ce6237a0cec1cd02fa180c0ce422d89b2138c2728925138506760df89ab039a072c4a6817d002e006438a40a38ede350461f8461185d01a61bb849680bb145421b88e0800f001c116805d0e360f5202ec19d05de001c11680a300d2069c537867902ae01720cec22d05de03c40ce8007083206a415f8417150a343c6768d0d18c22c84278802b008e3bda1d0c67904610bbe11681a7033a38d40b342b392b6076e4b98bc7179906762e7819d014708b40d38007000608bc18b82310f121944159806f01e2028c7578e0a833b06740038aff0b8506762e7822d096e08c42be800707c6076c11681a702862a3c4f08413150620ec53d82ef0432382c018841b033a183c07d810907fa0e8458c876515c5173e1a7822d034e29bc0ad8679000e0172297c7d311f62142116c007045a0f54003822d15fe14bc0d7834f0cea2a1c44f45c39f6e1a4a2d6c4ab1069158679f8ec31c15142e3f987eb05821fa21fec0b31f21076e0ed8a8a87f32024045885a845b0fe400384c300062bfc102889f045a22d21fcc00707f2142c11787891f420ff229bc70d12790ff600380030afa0fe429b84c303520ff229bc007000615f41f18a8c8a5f001c285c1af0cf219221fec20515150fe60038afe87db08cc43043d58cea20ca1a1c07d10c10b2e2b085c2858b18ec31742b38826224a107c4b300c106ee1a082850c19040603e852e81472204113407b84023022003c0070b22163c2e9853d075208c4119807b1c761e2407f85df0146352c0dd89250566275c39d82ca8147174c29e807b0f12248c32b85ad1c760ea40038231046616442c78183030e069c1138551092e040450c8f6913a2028c51a88310a6d04061d4807b01fe061c03085d30a7a1e24491858f000e08c453081010042045401f419791522234162889680f708cc0038231075216442c785d300f6065c08481bb00de3edc1078343144e08644f6420f832e001c2e9858f075208c4119807b021206ec037870683771bd407680f300c2083c113419780f60ea40038231046614f429d85910b1e174c09286ff01f6089c4d28a35144e12c41fa819700de00fc22384b3010a263449341978466163c2c8853d0a76174c00382310dfe089c51384b1033e24d203dc3a9000e08c4119853d0a7616442c785d3030606140c38115034e01841138a35144e12c40cf841101ae01ec01f802103da021419d898d14a901ee2c78591046614f429d85d3000e08c40c38227144e12c40cf83f5022a0a52003c1af045629bc1a785910b1e000c2e9853b0a7a266c50c80071c761e246a581bb0bbe273c49280c90fea205417080f7134e26b476384c307aa0fb2003c5910b1e))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c4e781130cfe03a444386f88a2708cc30586210b9913d611981a70f41091e0d3824685db0bb41a0445b8b861c421cdcea504610a7e752859d08b509062b88ea51111084e613820d16b501360ec8513009a00dc27d836f131e1e8c27a86ed0de6155c100867d0d7e1a7439a839b0d5a14cc10982c1048203e436a829e8a9f08cc49b8217002e1c2c2a74a1984662862283c507072128b603a8da2941b08cc10b82e904620d941b3819114ed27de4fb8209041a34c24fbcbfb04162f024f4c233145927165d38363176d186601e84188bc3178430c44fd8bd227ea13ec27d059511be27e846e8273103409c44f589ea3a1a4d4cee1148525264988821085e25224a5c20b03fa302a462cc33028e2f5244bc765084d1fb62408f3e8ed709443df40c3818628320a2c1451a5911564fb8454834706ac0b2414983463c3a0a2c149028a2fd238fc80b13521fb2387ce0b0b3a13ac4a543719e7e13ac705417f86e205fa03dc07b187118b6742834e842b15a410a45e18c6e178223bc4e50a4a074212bc2a3077d00ee1fb83e317ca0ffc5f8803b17da04e64e283910022004c12b403b8c5a2da45f283ff17e20f8c09c8bf91b2e00ec56e84fd07462f4c0248a0717563c6446241398c5a2da41fb83e3027211dc79f87c88c5b0f8c7298bf907462f4c1d8811b15ba2eac27cc0491d950b2e019875d0c5a3b4a09cc27d09f2165c23281390e3e1dac16543f787ee100c4f443f787ee2f9200fc01f0e1d06460c781908b4f13d477f412b893e04aa264c1af0b4d0e7e07888968037006c1cf405780ae132224ac32b0929088602b822091f7393c47d41bb83760d121a7c34f14c91c3e00b870e873f003c1cf422d89ce08b2162c305058910de21b8f82945f12c41e7890a945b04040fb48eb807a23aa4b9c3df12e60f62445c88b1a3d24d649a8a2d13f6117c5f74a2d88ba11ac5b24a2788ba2baa502ca0518ad246648c8412942f069c3dd4a03805200cc57445378a6e173a4fec8e1058e230a4fdcc4d041a2db21e3c075078d27d64dc823093db098c4b043f787ee35724adc51112b527865d3814718350ad60ca82b51331243e505823488c311844878d0888c3278467f846119cd278665a845d19c9277e6bd831114ad274611d82310ae6089a0c9c233032523161058bbc89bf26ec0b2431b834e174c0398071021605843dd4307860e137c187831b1189212e2e9876f109603924e7c2191305273610c823088b710941128426832306340c8888287870a741e14093833e024a0fdc1b503f6021422d437d84be0df413844c78692131a126c24d10211c2e32b864f02fa1c2a4dcca6f04691d0e33882cf13e917ee1a4849f098f17ec2638742936f066452c82cf0d4920be00e801103da196a043c087105e0ada4d5c501005209d40f081bc92c325845ce462d8c5a1aea4bbc075046925861068cd4853702cc14d49038c9e19e437347dd8a0a1f7421d48fd82de036a478cf0711591f5e0d384588a57193c295453f834e01cc3eb43998c4a187c1cc853e8fbb189430f83f50fb9224e2e9801300321eea301c6031581181e4df81668b7f140413a85bf037903d607a803e85e3063c099860681270bc4049447f9b823b0c74d412b825611fa43aca0304b60074027486180ea08ea2a7c54f01b5214e4ef8ba0906f08c44c1871a8f872d5c1008b6a8f571afc3e145ad8b5a229a3cdc0db054e135a137c2850e2106ce0d984b304dd0d0e07780eb036600843d9834284df07e40fb8747099d02f613780bc8ea312ec0b6404f809e02ba385c2ab03991c0e25d86328b5f193c2d7454f8a9e07da36cc85310c118fe6bb820d17d10a966b7820d17c50a6e2c1829a84530a9442b806a838b14440e241ad841a31e2074c15701d102763028e7680eb01d404e822901de03ac0d685d30e0508a6114863e8ce70ccc118463f835a23f22f0c63f0bd90ac615885e11c5d181e4dd82268a8f07843394491897e08fa246c083091a1c2a0cdc9b917b9027603a809c8173275c0f187c8816327ec1ea40a189e2160c3a889fc813f066c57d409d835a02e40508003013e02741888e2a813b06b46f380b9013e08a47948e41075e028404e8dd71bc6000c30283111486388c65085470f3602c41ee8490816302c41f186070db11e6e70b84be8a8f106439d85468db320e412285031501027e1148f291c8206b405c80a1013e02746f38de30db206cc71581f30b3a26dc27184db09d23ac42e888371c8e1054260854b12c11b660d680b9014208a46f3800301621b646a48893194220e412289cd0a8d1b6611481ad0172028404f809d1e5239046eb8de3007a1e6c3d586d909b221d23d5c1ad01720274794809f1c822bfc47887ab136d21d60d6894d0db2138c43a48f1835a02e404e8f291c82027c01e879b15fe0ac444289d68cb3339c4818c1e8a4f125c32c852687e706fc4d58d4b1c6a0fca331c9770cc5123624683de8c0f3dfc7d3400d89b20032176c2870c0d020604080cd05da23c2114c9cf06d608a416a8233035a274405c8e2b044a138c274854f0bc6036a4e8c9cf06c60c724e7c1ad12c1215e04082ed1e92280a2d3c2d51c761e2432785a7139e0db240dc8571035025610880949373121c1ed492b85fe319a030c0611255260e1b182308c133b0c70581f90c12114a4b0c0b90142) (q (ReplayFast.packedGroup 6 0x1ce6201803a87030fa41c04145828a27ea1fbc3f71b050b9606d82e50885117622e8d7f08d630fa386c45d1b0211ac620409384be024c13846dd80ea1e7a36cc6a50e2e1dba343c20119490c061808842869709d44f6434984be1eda1a3c34b068e0d2447246458f5a1ce2313c41317ba216a082c105048d180e5ac820d184117b603a8a0d042e27d226dc4db09850bae0e686ad05d621222f0c3af000d175630f862501b5019633580650eee17842f6878d0c8a3cba032c66b0ec21e2c03245c381e21b74116427d89e6079413e45859ca600f42d185c3051212ec2c2455795be082c56745398ba620ea290c2630d9513fe308835e89b71754260445d88ba117c4fd44af84e6155a157c2af00d511fe51b82be871313fc1c4433b8c66110c00e812f01990b8e7ab853883fb252c0fe8463194507ce03a81f284b30fb4385803e83e707cc315841901a2096414385a305c63e1412d833b0026007423f82bb035e033409789c1001a015c65087af017208bc3b7447f850e0344171833b0b46096c12c801d035e0b54066812f13ad0b8e0f982e105c611fc039803f0236275a23fc32b03e618ac1438419047e20c2171c32b03e618ac20c823f050e20c412c85a3050e0b8c17089d704a613343a3898284b301d426d828704b23b5c17086270c42148447e84af08fd14861438ed7065614842b982308a430a1c12c8ed705c211fe3cf8ca084b3168c1438259003a3b5c195862b08fe189c3108603046e10a475285210fb5180e2b884af11f9136e0f9862b0831089e2d182870ba107ce2d182871cd507c64f08cf682fb05f40e7412f843207ca068c0d106623e142d183390c56096c0098019036a285a068c5a303e21724068825b025e3e1443840d18266383c0f885c909b6069c71f86f901a107c66e981870616133c2d186870cea180c2e881b50f26187c06d89431ba61b64386825d06a61c6c0c384bb0462089c0f887591b2e008403880068eb30c2c0398f048e1b004c00c82468db30ab429181d1003211d2301c6031f0a05b2343c9431495192e03a890c8c67086c74240e1817e0382002c0050c951736313862101b506ce0d38101036515d60298da90399144e02d81d0890703fc27a445b8c9a19d44bc409381260dea22bc50507ea12c21cfcf850512168c2e1845b06620afa002c005041a1d6218bc1d5062e08c40d5832908ae0e7c39c445783ea08c21cfc20d046206ac194820103ea2dba1a1c2e11c750c5e03a82bb121e08c20fac1f50c5a113427184e901fe178a0c9c5cd0c4e144a088c19302220c5c1d880f11c8e137426d839f124a394c0b1825102b23b7407780eb034e01d42e983430f7e1e7c177884b0eca10ac38686f910f90e7e07780eb11ce383c1cf807d03650d0e0b18322862f04440d383af07620e8c1a1818702ca15d44c3832300ea1a943cf86750906171418b4343832604443148337046b20cc4304193875e04440d38075032600f40b3816d031e04cc19c83a30fae15d421382351d02189c4dd8ca100ea1e7c6f88836846b1b643cf889d1b6d064e0c981a701d6224a0c9c1111b2e0e4434387bf0c663a7c26e84570746069c03a85d3107a1e7c36c84c50e8e08d2088c1a700ea174c25e834300e201cc1d987b30f7604440758193022e1d9403e8ca101721a921a1c3af134a209407580ef1c8e136c0d98017068520964d284bd034e01d40b3816d031e04cc4dd81910fae3c2c36c8935144e02cc412821715fa1fc24d2c4bd034e269451f8167074615d251fc9a51c8e136c5488d8f07d9269625e81a70ba626940b380eb01de1e94035876500ea046c53f49a5934a055c18e49a5831e12f40b68e350fae3c6c4d24a3d883a1d5a51dc5d90e8706943a145318e16001a044c5e90a620222082c5d301de041427a424187520ebc12083b5000d0c662ec895686030c6418046d580b61b523abcf2b00921d5a51bc67514311c3e387831c8f370b843cd48c5918a355a3e0c20d0f8509b613689fb04d62582136c26d0f81289e6fb89fb144e2bb24d2c93503fe08344d24a1d8bea00a477449cb820238a24d2cc0b194e117c651498b934a3ee2392c98b0e4926960ea81e318ed262e0ea81e316f91f467348e2d084a18043ed423384661f424b1c23314a10c6e119831a820308cc08048fd846623f23ebc2330fad1f7611987dc873308cc1cc4875846621d23cdc2330f3508a61198228812708cc049434384660d0a293c2330a4d0206119808090af08cc42b494d846629ca446c233111924de1198a1c8d2708cc349415f8466057a3f9c2330fe511461198450917b08cc53c4889846629da443c23314b5220e11989a490b308cc42c47db846628f2066c233019905861198160819f08cc06747c7846622f229ac2330a691e861198a3a8e6b08cc441428184660a02388c23313950af611982bc8c4708cc311470b84661f1a36ac23313151ab6119894c80b708cc02d467f84661f6a1cbc233072d135e11984d6822308cc08844c584661312266c23309991136119844c88eb08cc23a445984661162221c23308851046119841087eb08cc1fa43bb84660eea1c1c2330705067e119819e80a308cc028418b8466062a062c2330189036e11980da80d708cc035467d843e324a305c23312c5170e14487108aaf09d44fd411380223682074c23306c6) (ReplayFast.packedGroup 6 0x1cbc57f8f1913a5123e19885051286001a242c5a3055a0a8c234c72f090a2c6434f8469168d12162fa81e11a0211a6198843b0c3e0e0a1e2c0d5078911061438df8878b076c01a86a301be02ec07184630d7a0f141da81231a061a7c6be43c58402082c10683b5024611041e28b8a8883336434f8d2683b71a8c071846d06fe110413280d5041a076a220c6bd0d46038c231846d01b20dfc397844101aa2d2c0f08d048883035445d88a90546385410b86871b010e9e23480e2873328d4650430b8616135a1c7c95f059e229a1a4c81d10020b3c3f7419b833608fa198c505073207fa185c2550cd22232183c2b10b550bce106891285bf14442878c7484db1b2c4b0426584ca048c6874265823201d44fd84af076a361c0f182dd0d6a1a041d883ab1a9a35dc6ad86ed0b4e15f41c7423b83c622ca11bc90705e6206a0ffc9f91ba907a62c88d7a82cf078c0f08adc807700ec5fb415f819203ac07b4159895a1b5a0abc7af0fce20f209ac365046d04be136827504c904462e7853681e321640be40ef914e03bc24c849b115e03ac38940ef906a12a4453405580ea174c2598071009e13d2025c0f10e6e1b8402588cd01de015417e80eb034e04440b38713031e04cc0988e35122e23fc2478e97047a23a471d82b1025e071c039867e8223246c078872d0f0a012c46680ef1222015417e8075100603ac24c8df90222247470485f702ae245a088c911009623342dc811081e3012c466891100aa03c448e891b0b7204d43158111897612e44848111074d04d648d805501e22474198804b119a03bc07581a700ea226411d82cd13ae19d445b848481e303c4488804b119a18440778075100603ac15f813502af12dc48485bb011e12bc5d741359236015407884990096233448882fd122e17dc70489150bb205d2078c9110c2203ac0d381670e2604cc48b8649026a23fa025c91100aa0bf407581a7065a0ce447f891d0096059c3898127122e192407886e3026b04b448a40f18bf21b7c16f81e903f1012e02a84990672247419688ff0bf2244417e891b00961e2c3bb805506723c0c488891d0b6a24542ec8eb30bd6078c44c40ef9222015417e82bb0a8a0cb419c82d311fe2474474891b0bf216d42ed80ef0932186a077c5b501d61c4c324861a80ab1294466805501e20a0c07740f181d60c2c29f8e2480ab03ac25288cd053203ac43884a5119a05b424c81a71c960b4c09a805481df03ac0c384a5119a21c4098813502da12640d38e4b00aa0b4c34289931c7601cc03885230cfd03ae07580ef0212046c07884cf0e8e08c4194882481e3057c07882bf02b204240d380eb01de055c0358747089a03c40af833d05fa0bac08d85c303663a541a589fd145107e60ff8201041a2e320d9ce990f11056608481a701d603bc0ab806b0e8e046c32d4157823603bc0d385d302ae1ecc183882506da193c0ac81c70f1105660af80f102ae0c1c15f811b141604d40ac810901d603bc74a8caf11c2127418e870703f227dc0d985e90622082c6c1430782be03c418381f9826a055c0ac815f0236042407880eb01de0c740d984e909c20d2424e87de82bf046c08480eb01de069c03a85d30e3608c411d874708820d4433a806b02be005c0ab8e6903f20c722e1c15702c603c40d387e90b8624da32dc825046114e627489d50f8d139e2b9865a853731845908d0f1a1a0a6c67e448d8ae214e21cec7c709190e4626c839c803f004400f435186620e42097c4e7118101f603e812e8323060c0c84081831e020200dc18f06a1006600c801a8cd3000c33446078f4212c226fc5d3145d12461f1849086130c244ef44858c0e137a034c48500d10d561ab8354856303fc158439d89ca0e72040c18301010d460c1885685cb0d4415682e48a2b0a5443c851504cb27ec4b0826504d9233e0f18ee705b911de15f84770b951d4e4b1829685d71d4c4eb419d833a0baa407c5d30f7601cc46782fa9017022c405855d101d20f604587f68fcf02443d7462f811e02443f341f9843607e42ff80da88a719dc2a58e7d0c5d0e46473800301a22852081c103113e0ec41a6c3af12f5040e00183af076208bc44e890f0aca19442b785710ae61a940cc869515fe06fc0be8a1f107a003c00c81031b2e0e4426e834d0d8a1b9406a84530ed6376417e89b713e62962229cf3708a61f3c331490f875e164c33c83a307360ebc2c986790762000c35289b715fe08c410b89d6921b021415048fd86c61a222abc557041a082459548e5876a1782299cc6b0a6634ca2efc7891c76177c49245cf945626f42e741ff97e607fc65348c189b2138c0e48a5690ff14ec50d484b8b1e115a421c34b148900de01b802f178920f62b9856f0ae221fc764483b80ea28ca357cb1f1622001c58b88ab0ca605e458a8b130d5e2b32417cdef1391020e766808300d50e061f4838117e51dd646489268cd315cc2b88e068c3719a43ba861a860b0c141de8df4904b01d44dc47df9a5608345dd4585933a0c721cfc585073d0d861e583608edb1db410589508faf09d42f48dca8f8726c464e47c182da2b9442d47bb80e201cc09b47b786c625e212dc01d105e096a3d7c7df10b51eb645f88548f27230410b83d485370094278829a8f1b0ddc2284771892618ea3b7c9291c491d863e087c303fe302a3acc7710eb9))) (q (ReplayFast.packedGroup 6 0x18d436081c4813f140412f83af037a1ad4340809f1986314c0ee8cb080db14040de86bb0d1a0ec418283a300d9027e1d883af07460c0459f809f162d0c0612f8300860b2c5c57d8b0907862cea180c501037a1aec34688511b7231c2149c057077505160a2820105260c02161c7bf10c10a4e16183b30526083417a4301828a0b0c18040fb833e09fc17080fb0f350c065e1820d13d50b0e10b8ca0847328344c1898a844f2ba40eb8bfe828b080411381450699089e1d88200828b05144bb420393e61ba43bb87ca840334ec1068bc483ff048c0e0c20d168106a63da89c701c9062e77f8a230e9a10bc2ad416782ce297a0bfc6c30d1a01b2082c3a9053d02fe51983a91d4901860c6818f00c1029e5938c6508de34aa020c56702fd002e1d78041014e14ec2e9800b09d20412005c3af0016174c020865f10fd002e020800b014f0cc420c400b808210642c7847f0b2222f402080750ba614ec08284350bfe154c1e983b5014e001c02b818b07ea178c342879d028211444ca825f07c61264315820303520d24180888b042625d405f800a83533cb471c81a910aa022c40141a99c0a0b3c41a86710fe2223c39f4193871e24420a0c3ed01da0502053c58f0b2222f42e9853b020a062c1fa847f076a046c0908da90bc502762a6859107060ab429c4041813a01041d78bdc813b02741d48193014e12f43158584832702741d48a6d0b09029e04e83310a76174c25c819280db3d8c036409d80820ebc11f40438e0227ba020c041075202740218075014e26dc75282410471029e0e0809d00ea07fc02083b5075e14140538007060a08ac11383351c2a20442e8404380ea07fc0e0809d00820ed41d78043014e001c1828a0d13ad029e33b85d3075214146ea85170f3e14641c885cd014e1f42021c5d3013a070402083a90a0a16c40d48dd50a2e0c44302879f0a32010a0d4c529048206a40cc41ff8382027402085b10a520cc43158241000629bc0cc89b7035107060ff853b0ba6064e7858104813b064c0ff81931baa146430283110a0a145c0e08041075201d404e419380820ea42d88003057614a40c98199017606a640485f114b1064e7528144813b1e7c021cea50472109430089728083010c20d83a9075e14140208dd30382046c1208d7b1baa145c188860503fe0c2404e85190aee25cc30082c2813b338c6778a3118b501061d480431d4a14140e0809d065e064c6ea85170622181428c8577008225cc11c860103fd064e1af824082ff19bc2c5409d8382010c15d82411baa27041c840438646010c1da83af0a0a089c04e8b411a76179c662409d80860ed41d483af0a0a02740bf8a0d194105fe1138f8b02fe1bb412f870904c608046fc8e6d197e1584642417f9f16064a04ec04305760ed41d783b9013a001c0bf4193965a31ac65d8029053a098c3d5853282ff14146ea85170a3217340ff409d8a0a06c428d8d7b141a04142c784e90aa60ef42e54043876a0ea41d78505065e02740218ce319de00ac27d838503521bcc37e8cf30d7a150c1058cd7044e32c40bf8a0d148d05fe35f8c5b1f1e05fc3d8872e813b07041af8505076a35ec0c983af074e027412f86ed041628821afc3af0afa163c2c8853b08ae15041af8e81051a0e9e1058d1086bf13ec08d83b514060e1437b875b06be184445e432f876a0ebc2828cfb1a76046c61c898f0dfa1af4197858f0b220fd41d3828d0ba10e9e69182790dda1bac2a78bc2865f14146bd81931786348c13c872e835336441008c8a8087010c1d786ae816b001c32382828087181421d83af0662010c2828d7b15ee375428c83a9162606a428b8b17163e173456687c1016a081c6e98b1506e22c12021c043081e1abc1984043963e1414455820b0ca615447058b0f0bc226fc113860500850b161688752850f0cbc50a428381d63892137c6370c82162a12bc0eb048d07f6075826e83d303ac47541db98f635d44808b42836b207c5f44145817608c2083c57f135d04162c8884a81fb083449a40fb88861a4400e8e2913a1038e03880730209037e10e86f90a25035e07d80d68177046c06f812306c619e416b80e3007e02ec29d853d0b1e286416280fd048e2764088823f082e051442d40fd86c619e411582d5035e03f418e844d020e27a2071c3af017708ac1b18679035e02ea06fc22b06c619e40d780df0177164c2b6810f0175037e1d783630456246205dc9e9063900d60ed86a301c611b401a8f15036a258406f84630d7a02ec77e83b519961a7c0918cb283b71a8c071846d006a3c540da896101be02ec23183a70d7a1a3c0ed81fd1616095c0f485f5199507a60d883310a0a146c2be8ccd198237b41fd86f703d2163c425875b0502150427f4257961610f462a41fd806a1a8c78a80e301be02ec0da846d1dfa25820f7c5d310fd076e77e8cc8836b00d435180df0176038c23183a70d7a03640ed83c5036a07f412b8efd03dd097614182be83fb06d41e281db0d460e9c35e81fd0a0a2bf439741fd8d46076c06c86bd01c60e9c23183c5036a250c06a81ef86fe2d1432c81e10e5d06d606a83c503b6168c0da80350d46037c05d80e308c61af406c8485077e29d412e8287091e1cbc234864f0cae21240f789ff0cca082c0fe41ef8cba1f740f7831c891f0dfc2478aff0e5d12161bf8485091e) (q (ReplayFast.packedGroup 6 0x275c1188679102a07d201ac0430e96097c0a185d301d601c403987b3076a01241f1822f0f1208c44a0803480bf01cc03887b304321c2a01ac60307621c2c10c8035037101261da80730006174c03887b301d61d2c12f814307620eac3858231000215ac10c89b70372278c7db803594a600d437e86988087174c029874b04620874086807309e900ae33a87a8804f06bc0fa402587421e5a000c061040200a41068001009233ea000c001075e0faa000c04300ce0dfc19180010052083461c8273004a051427b82dd0d761a84013808b0e463c546b480d51989009e014820d06fe0c8c0008c3904e6010c0338145143a0b7435d868d0056009c02f406180920dfc0218007194228341914043876a010c024c02b13060c8a021c049005600a4650832307d6276c2ce8a0d07de06b4000851100850126015857d0052328419183eb13b608e450681ad0a22219400080438afa13dc10688cf187100ce10e8482805700ac1d7802b07520e64115802b001600cc3f183b507523a940218675000615cc1008927194218fc10b821908da239407480fb044e20fc37640438cea328401bca93082500ce019802b0456174c6508323042e08642f080e9007e0ea403084cc80670ed4015c03319420fac01582170afa0eac1d88a35130a080401b87d4806700cc6508217000e08ac2b987bf006625ec01489db11660fac2f4863f1942085c2848043128100ce2b987bf1942085c73c8323116622d44538f1b0b6a18fa015c02919420c8c506898b1f0207fa014c32300522fa4024800b17ca32845068b7b0a220bd45f3857d0066140c1bf836f0f46090c1f183ef047e15643a68e0b0fda1a741708be10b362e52014c5b1005609ec4028bb700523282015c06d15ae00cc2818323018202f435d86fb005502f6019850306fe00dc0de81d7017a3282060c06d15ae16c4024857d006611b45b1811b174e078427c89ab179e1ad41d4868117ca209c268406d8b62048c1da8ba717ca209c0364049809225da026c3c70645012602483a9075624bc45883a907562b5c5f2804d174e2f9c01983231942157c506866116f501365f382bb009a0c8c78c825a809b030456b4049979e013400583b517d22b5c0248ecb174e030608d80c0809b2f9c019837f17ca2f3c1918ca1141a28d40268b7a81832fa40198b63100a11b433d8ca10646075c05eca0d16f501b60198be904ea078c50483ab179d00ce019806d00022f1406083a302360ebc5f28bcf07622b5c0a28bb7172a2e9c1308a1c80db2f145b180330a12002c1d88be515ae13dc09c8bcf0092281c5d38943172a09ac0734033978a0ebc5e28be5017a00cc12f806d100902f60a28bc5036a0ec41d18ad7143a2f3a019cbe500662d8c000832280672fa4019846517c202f45f3403397d205140198529027207a40918ad709ee0b2a09cc3a3178902f60a28bc5006611ac5f1813917ae0dcc2a180bd1b7e1acc27b850f1b9616cc34e40e7828a00cc31840bd87462f3a014cbe900522e9c13a800101ce1cbc35d86fb0d661b241bf803701b2058c05e8285172a04ec1f18bdd0fda194c5f083e516f5058e1bf8be3047e0e22014c00106fe00dc06c8be9051600a45f380bd172a06d42de8be2817b2d8c5f4800106fe046c05e8783174e039c13a8876817b045408485a90d260d9c31480bc8277097c37640e7941a04ea05ec33d068a3db416d814302c62e545b180bd0d9e1b3435086b901ce05143ae425b9c22082c4e2823104360c8c5d38a0d17c60a745f4861304ce096c7b681b504da21ec1bf814484cf2fa412f828b04fe2d8c4408b9504ce16640a2875884b731f416085fd1c52096c37342c19b6e218214ec2310436002c1618f1a84db2f8c20c8be7047e184c46a426797d2097c5ca85990d062f9a131c0ff017608ac33c839501b5006e05681e700361be212ac0eb0edd08a657380b3056507a65d38bcf17ca1f5c5f440ef81de227a0eecba3083a2e920a5c65f0ac5038661b8d6d1aca052c07041db81060f820eac4550425072e2c883830a7a1e320e2c62302c213020e0c1d51605017e6a9805f18f100ae0158386836317a4459417f83ca2fda0aec54708c1030601e839e813f35b459e8a1d1a9d000608d800080cf070456b4001840200041d1806701da042408a8075007a027c3298ca0813f06c444b8ca1042e088439a4067807a057c075811501ee131400e806709da0226291805680cf03ac08a803d098a1e5410e81ca80530d8c0648a6305c2057403e822904a900061008145075e000408d802918ee316c63d850907620e8c6e98afb18e2314c1318a1c80530e8c08d83af005235d467c8d510a1239b46e98d670a42330a014c3a30762046c1d784f701122d0c6aa80470052027c12f81db00ce36bc4ad409f99fa00f40f4815f1ad6210c136408987460ec408d85091cda374c0448b3b162e2c242908b348113046c205808911660b044ee4089805214441d1817f1d41000608d800080db00f40af4001840200f40fe85b1040205141d7800103d2210c0368cc318a632c45ca8cc109e617a4288802f06ea165c2df8089037a1acc34e8555198901b62d8884303d2027c0368ba6813f0ebc0f48267013e17a4470406d805e01b204fcc7717ca359c14e80c0800308040a2825f075e027c000802f174e2dec5ca8be5053a) (ReplayFast.packedGroup 6 0x73c06780130022030c20985c10831033e08a80de8187046c08a8119075e001c28d80eb0f2a073c06f8119075e046c003851b01d61e540e7822b0a5200040cd88310a5e066412d8a130615028608d824102320ebc003851b022a03ac005800101da03cc3c083ed024e0284061819b124e09d406c815d08b2033c24585a507050366075885b0332036424c89a3132a14bc12d819d0ce2053a061c3ed022a042407584130832020c24381408143000409f82871eb213042488419124e057413a403b8a360a4a01ac91d12e2284c4b44015875e00ec3b68e53075e0e8c1d8803b014200d46cb80111b1200542ab85830f3207945c1820b0b0a0a7c5248bb30f8a1efc0c58920806b1e646c48b6b17aa2fdc56f8bbf006a09e476885f48143028401d8209005d028601d83af0ed900ee01d820d0076005431581f31ca60ec46c483a3075e039c05980a11892360c66881470185039e01d80150c560ec47298b4f15e21004493837308be2d22050c0b3014232f46ab8c33118a030e200826b10b60ce40b140a183ca0fc43ab857d085a0c4201dc01503e6394c1d88d8907460ebc3cc803b16d62f545fb8adf006a2e6c1358ed101cd00ee1d78799002a18ac72983b11b120e8c05083ff007603c45e88adb134e062a050c3af0f32005431581f30c220ec41d18e5301420dd41b78bf115b6269c06140a196be2b1c5b481e50142150c3b0899d16c10dd649383af0f3200540f986110762117c1b98bed172e2b6413581e50187030c2fa43739b2e004c77e436f973209ac5b341499dbe17bc3b9877f0da21bbc76a81491e2205160d2814480eb174c23c406d80ea01b20e5c5d303950c8603a8320817f01d405f43618ba626020d4c07503510d7e2e98606826b01d409a420f8ba6083a1a9c0750c5d0d3603a880a8693174c1b0434380ea1eb2198c5d30f75055e03a8156865f01d436c40d180ea0342176c5d305d9081603a8204862f01d44db431180ea1c7a185c075129104de2e981368613174c50b430780ea2742182c5d313e1021e2e98086809f01d402743018ba6149a17ac07507cd0bce03a877485df174c4ac42dd8ba6268216dc5d30ec50b2e03a88c8844301d411042c38ba61d92160c07505dd0ac603a87f2855b01d428542a580ea0fe214ec5d311350a6e03a8e0484f701d434a419980ea066213ac0750d4909b603a86a884cf01d446542638ba60d4a130c07507f9096e03a8a588487174c39e423980ea2622116c5d31385089e03a87fa8407174c4bf41ff8ba6248a072c07501c907d603a881883d301d445f41e38ba60dda004c5d30011075e2e987a4839301d475340af80ea02ba0e0c0750ff900862e98020837b174c25841b980ea204a0dac075105506ce03a8820835b01d4414419d80ea20220c4c075101905fe03a87f882fb01d43f8416d80ea1ffa0b1c0750fed051603a87e4827b01d4401413b80ea20b204ac4b3012a08c209cc63b098207e207dc55703ca1db2078c5830e7103a60f28d0c81cf2b840de409f95fe002c7cd81c11641005600a809f098503864be84031ea5027e00a82bf0a12172c2cf8f0b1db2365c008800f07463cdc1ee8ea50ce61faa00acd97002a0044005850907620e8c72980e11db20afc78589f901ce097c074810300ea1bfc71a8111129e198c1ef84270f3e027a074c0e101ce216c2848d97001e002c1d88e531e36227c23b8aee81cf394c07340e19ca60384073c16d1e36039a070c0f10222365c00a8011001614241d883a31ca63b6415f8f0b13f2038412f828d01d20f7c71a894e81e3044415240e182220afc12f85091db2002c729837f01e2051407040f182220afc12f800b07620e8c2c280e987ee0fa46ab8bf3080e2d3a073c3b104a9033625384a0805f08341d88b2b01660794017831d0746346c14f8a3d1a3a1c3c2c280850aa210341f080d50c11030e2c186b70d6a1d6c34080c2817b174c1de406f81760d74115806f017607cc05e82b1045601bc0f980bb017a204419a832b0c420d9438d86751cd6001c078888902fa04f400785d10f2a111205ec06f001608bc05d822b00de0cac19a800b0c5a02f2060c3b1024902f64eb80b9110901be05e822b0a9619d405d8a6f035e265438d88e5033a01bc0c440bd817629bc17e81af0456152c0fa82eb0f9202e445985e900ef0bcc3e6406f8f2a08b40e7406d914e257c48887431031019e05d82d880c319c410189f30dd21ddc75988f480bf03fc50683430899015607f80030505010e2da85d91e3d00d60bf8ade806718ec2608afc804b0a6c5d74003808600d40018133004a00cc526806e8067069c07580ff11a21e2437c864f1382164a012c003034e04cc01a8025045601bc0e480de804b0c1c2d58dff055a08c444e82628007069c01a800300aa00cc1838dfd1bfe139401288748067015402980350ba608ac03780730065015601a800300be015438d883700de38ec3c480d10a55017e01a822b00de1e2432783b51be101560d3803500060c5c51480ff1c761e240d9864f019a381c1da8796809300d42e9804300e201cc3d9804900be01bc33c822b14de0cdc40a830700c20ec41da870b14e23b3402a4061862e01da02fc1a700de19e440a830a809301cc03880eb0ba6120c4e0889d045e098c3c4821d0461010e02185d300be275a021c1a70e0e)))) (q (q (ReplayFast.packedGroup 6 0x138c4d982a902c203340fc417381be05b600d8d9081bf006c009800b00020ebc06f4169876a006c6c881230036000405c827482c71c44162415f915a22644598043116905764af88a7122207d418c8742800f0e8c43e800680ff01fc057415b85ce13320a7c3f502e5016e110805b055e074a06fc0df05e5052627b89d700ee20e43a085e91c3502860a783b1029e14246e9803d01d6002c08a811b0642056c1488149014208b43258f0a814302840e64149864206fc0e485b109c627e41168995109e06a40a4415b9ba60eec006816f0569053e005811b02320edc6368320829700a44f389d707c6052c5d083a51339052e1bf8fb6828b1c942f689d6828704dc42941418caa180a09bc3b113c904c633c822b0b2620bc33e856d002e07dc18e83630e750406081800681fb01fc11940f994ce001a047c08f054903d607e870d188a35e42328d8481c7236446188dd0f22236a03ec07d01c5033606687ce81e703ac3dc40f1800225da076c00110c1039e075887081a702ec53740a9866e19dc6e8409185da0d12040c37d025d01f608b831a80c302441a6404b8cf2116a01ac0eb0611001616981a701d621840028297006a0d4433a87a701a611d201ac04b013a001401a806100fa03ac14b80d505a60aec04080a9115222cc4568745116902a600282d3034e03ac1d18755030e034c438871509ca04c41c68247041e15d4050c21706390206075829702d2020438c407d806a03ac002829701aa027415d849908ba289c0f280a1116501860758297047a0b4c15d81b3036a04ec0b68edf1b363a4a01ac0eb000a0a5c430823d003603ac16982bb122221c409381f5128a255c47981a50301001643080050036000417982bb06720cb4052810f013a00d47a98f7f00fa382c0b08414806b0bf407582d312be0aec48880611306027410b87610f9209f441c400585760b4c4308339065a029404e801b05fa08d40008667000a24741ad86e90da625c401a88f912d203e40ec8eb4800b02a41a3804b12a6259c47b890506b617742fc86e90dde0014393841e815316d4030804a814b22cc453817d014322d42da88f10095027643085910b1e03ac04e82d30016069c05087110ea902861d7809d065a16442c7801b01d6097c00581a7108e029430580a1080a056c26640a18002050c17984131c160282052c00b013a0cb413f8231000216442c7853d003614ec0758123032a02a403e80a501be0bcc07a841301ce0d8206fc0df0489039e12184510822137a06fc76108da01da050c2450bca1d8204ec123034e03ac430853b0a7a163c2c88231013a072c30588830822195c10c890b1dea224a04ec0eb034e0b6407f88610142000400d83af0016101404e8275036e234c4cf81c0813b0ebc07581a700da12ec04e40a18462000429e801b0a760ebc179841309a60282065c1e9028a0d0a058c35310b6022c0c440a798ba05f2026c3ab1d49011675280e480730004026403189fa180a00dc01b0ae201bc3df8231075215aa00dc0310ae2006406580df045e2274538801b0dfe34e415080390746001c3298939030a069c26d8e3503a2011471782f9046e03543b68213092618ec66d8d2b1a2a349464a8a0109e2081c231819710b9006e06f8a710196043c118856b015a133400d825f05a621f405883d5099e04fc17384db0c762bf421c80a68037037c53882310ad6048444e85710b26032c01882bf05b2006c0bc82a312f21db42ab837b03ca21e200dc01b1205037e12080bb07520e6a065c0310246032c1d689c11a710366790824f00e9032e5388231075615aa063c591033d00c62b8801901be19d406380f3006219e407380f101d6193400081111c8e141c26e80cb120e04dc17b82f90192057c124866d0b3a0b0c6d340cb977600bc3b640c78062037c33a867901ce03c4075864d0ae20064000848d018e03b406580c9057e16bc17b83b105fe155c06c876d005e079402e8bc08063037c33a80eb1a8e037c33a803101e703ac26140318ae2006406f867501d608fc42d81010cf2039c078841b01e600c2080c0eb022103ce0758315120e03b409b82c307d900c6000857d1776345469580310116183a078c0eb007a03cc6a3811109860afc11f8417062a34b2073c0df0cf219d43268571003203ac1a2834101da0c140798285026e0b0c48682fa81bf15c4009859281b314f40f78349079629a201bc413010600fc11884130cea1ea42b9856b0c46114401b83e10a720a9c1558786813b14f405d853b0b1e260c04e80cf00ae086401f818f0e8e1e1c4da82a700cd033e0b0806b0c72130204ec9830b1e16441c1820303c6272c1a0833d013a00fc0ad89b509cd02862948243018501b62c7859100161f8c0878121002602ec1d783a90a7a14ec29480a103c60e0c2eb80cf09d223bc1e784df02a2273403689070c160752067c53d03de07fc38882d8814302ec0508418818701b42eb838281431f8c26082310ad60c74080814a813b08740e284188027046c12080a1002500ee20980831129004e08c83af0236001c28d80eb00161e540e7822b019e004c09f8f590076066c4188927097e118201dc0eb0f2a04641d7811b000e146c00581150076073c0678013027e004420988951ef202744eb834b1072078443c4013875e046408d80070a3603ac08a803b0f2a) (q (ReplayFast.packedGroup 6 0x3e200ac0070012000c00088a7000a10643828123023608a40be40078006229c002800908321304013800701fe0052013c2bf000600242098005083213041e8801b114e004c1178007002a264c16982b7049631b403a83b6800f0afc00184190826004c44e822f0c7a009c220825d01b2001c1db4027800610642098487079e13ac3068f1b141a38fc2984015800a032c181802a801300140658003002608bc1c58009081a130400a8ed9057e1c041e08027114e0c0c4c9802b9282057a013c0030716001400484c1081a0054034818d0306009c78d88070181009e0098026802b0054015800500060024260840d02a100ae00a8013000200ac3b6802f004e002424c800508f500ae0028906804f0ec407d4015802a001400484c1000a0d040668688802b00140048015068a0a5408a810904621bd406740158006004c0028009098210341c6889d03fa005413f876903ae03040c180d5092d005600283448013002400184150716006c76c874f0006002415f89f90716001400a8f1b052202441a083311c6900260048003082a00141188015068a1bd40138551137e0fb2013c009000a00540dd804a802b0c74001841500363de43de8e0a80130ec400482bb0326005428a80d501e9005600482bb1c6a004c44e80050cc618ec40b8493059e0b3406a829511990026009822f00120ec401380150066264c00480130762009c00a8005005603ec50684088067004c44e800501aa0a8c71a87710cc5005607f8013045e001445182b90066017c06a8ec280130dfc00a80630286019c004802b8006001431d802a801301c4001838d00262274002801b1d22002416d809b0466035410c88fd052d005600980050002005403381370c06009c0b3866301d202cc40b846b044d00560098005004e005409b8603052a198c0b380e9028e03540a08862804f001406588a71512057a00ac003082a004c00a8afd004e00dc09f8e0b03f100de001802b882a006c7bc81f8802b000c20a8013000a00ac00a8f530c2621bc5778c03019a382a015c0050c76000c20a80270d2e001431d80130d1203ea013c121099a08743564013876a0ebc0098043005607bc01380bb00060014209841907a6130401f8095004e002c3f18003083202ec1d48121006d010e01581ef00060f3c4c6402b804e000c00d84e90056045c1d98071021601cc08e8413053a020c11980fd07c2113c33480c701ad00ae00580530056001401380bb0196000c00582bb0a520004009806d075e057417e84190e0a2b9c15980b3027a04ec0d980430369014e27480270006006c1d7810f0242076c209404b8c7607e2013c3af0a52000c2098419004e0ed4009800b00a60154240804a80ab009c1da80030026002c029858f0b22106429480050982114405e84470185014e2c785910006104c29d853d0002064c4a0805300aa1144114405582fa06d4167813c80a7078c1e782628097111c0ae40498432275a013c0030832104c002806f045606bc260848713522392002c053075e000c1f180050092014c1c680f30506095420681d7009608c452680268097000c002805307c60124079838d0506095420681d7141a2bfc25d80550456250405240058176069c075800300fa014c1c688330462194433a8087013a048c0878005099e392c03389cf0e8e094c0254087834e03ac15f8f0b1e36059404382f0813b01f400188330cea08c40758053071a048c1d1800500ce0cf412b8187038e265a029c053016a01f605d809c80a7000c05a84130036106425b8f7900a601f41db80bb034e043c04186b100b20c1a03ec1230169014e00180b50826006c06f8053034e01f40858083043a02ba06fc01b14cd02d600183e3009202d41db8055000d02d600183e3009202d2015c02b000503364e7815a8137013c119408f822a00f415840878cca0c7202fc33f125500563e987e0800703340438bdd00be026c00080150ed6000c0438873011d026e00080df0746000c091836305fa021c02f80cd113a1c5c13a82cb04da03840df8449141a026c3df87b68137000c15d819913e61b9436286e90eee19c42b2857304f60d6404d81b9141e05fa06fc3a30006048c1b1808700be0334169828d000a000406f8a1f01c20cba06fc05f0f7e023e06684c302220e02043c19d127624c400180bb011e24f433a8086811f000c05d890905763c1c2da8926810f20cc02fc3af019a2f7400080030a52006c13a81990176096c0ce8a3b0615000e066800100061bc41d88001019a000c3788169075e006c13a813115fd000e00d800102d209d41158679019a040c0018199058e23b40d780d300be021c06f896a810f03fc0398071072a20bc2c9853d010d000e080801b000203340018145075a067404781dd123d05160018001003609d4152814482d305b400180cd02d2040c31389090036000418b81990ce2018c0ce891f013228420b6c1690036000418b81018202040c00d8001019a31b417983b70a7a14ec323800b00260a0c22384670b22163c225841113b22834485416980360004066831713cd03f607e8074819b05b400d81690002033439d8274819b05cc3e4816910720c740008363130620cc33a827503be191410e80cd11fa371c26640cd82e60c744c1816910721f24000827503be191410e8363106619d444e83d907b6) (ReplayFast.packedGroup 6 0x4cc6f9864d1cf5010e470801d002a00a4471855d00720aec01d81c110f227f42c3875f035e03fc36d836d0c9e1e24717821d042e08f403581270086231c2678f4f108205c446e4043861e3af200ec039003a21e44fe80eb0006171200ec365002a00a4471855d0cd600e401d81c1108200740d081711cc2128c46e88b911ae29ac056887900d603fc4fe402980720aec38d801d002a00ec0144039802a00ec01c80470006010c301801510f2171446188e111b62364337852d144a1df43b987290da21c7475d8465037e027a023c01500760704466899110f207ac47040438382005402188cd1322238401d81eb10f1010e00a88e10cde03ac420803b038206bc46d85d910f214b42f988d90efa1dec37187490082373413788d7117204ac05688dd129a16344698f01011a052a01dc8e1038200ec02880430b1a001a01dc8dd008610c446d803b06ae069446c843f008e08c4752842907260ee4238847d0e56210437780110c3a238a023c43f0bb21cc439987370e4e1b1c37784730f2211c4027817b07260b247528437042a22e201dc8cd11b62374028866f11b210fc01d85b1125a238c33b80470a962104463849f098e15942b4857f0b02114445c80631af900ee46c88cd11b6176446e80510cde00ec02388e302ea157430b4047866e13bc25d87030bfa0044735840e8077236446688db0bb223743378841093e00ec4718047009a04b426387310b023012026c8db11ba236421f88cd118e12542a582e3001635f42968878808f237446d88d9108200ec47185d90cde160c2bf85eb0bf61df446387290fea038a01dc49f0bb219bc3088175057e130430b8abb020d00ae10f802a803316d44fb40178386011c4114003802e0ed409183b1003204641d580071d4a104c20c8073021a01c408f806709a6008405c80030aa238fc0fd8078806b275c1398760802f00d407680f10762048c00c83e30232005c2098323010a382c1b28e291e8e203a01ac0350075006600c8049006b01340034019824603b401483b100321c6c01a823f10b60d7402a811903e1015619a820501620b340ab40358052046438d803500aa0cd4034815680ab19dc38d851c806b18ac1ae401987620464039810d00e2047c003801909863ce40b281610432328200cc029006a08fc088885b00aa35ba00bc201148e1bb4139807a8023001419b86770152005c381852b04a214d43ed80190022095a00bc005066e1c6c00b89330bfa01b43218751051e39aa036c3371cd238b433b81ab073a05aa034c1231141019e2408ef5147213a426a40319d4a001a00ec3130381005e00b89950009005e00580070c56189400e84b500ce1034018861f1d0208d400b857907ea221c16a835c802f0f8400b82bc8063019c30f86250c563a0418e80851c7e292432983f5110e13240184067803a12d431580030639007603380691d0218943158dd1090e187c00e83dd00da17541fa816f0a1216142118019063a221c705837104a60964010406d927e001a00ec01d07ae3c840898f77009200a4134815680d318ac312861f0b92171c18e899d072e38c2033c4bf01d601a425f800b01a218943158f73000a068c0338dc680d33a04315868b01ce12fa033c235000e0b443c9400180020282022c0010089018e00080be80c300044ae405f800222c202ec00106bd0166000813480ab0004030405380020bd2028c0010581013e000835480970004133404980021b72021c001107500fe0008260807700040724037800228b2019c001044500c60008f50805f00040e4402d800235ea015c0010af5009e0008964804b0004435401b800206b200ac00111bd004e000896c801300044b74007800225da002c00110c1000e14f8f788003004c000867500de20ca000c0070176000c00980070cf2164c2b6856f04562274002800912d60e2c0de80011092266c12687950b8900060018013000e19e42c9856f0ada08ac004896b071606f41d18001045e001457f88390aae08942ce8e8503220b8419383ed082a21e426081550b420c02004c3b10006004c00386790b2615b400d80090306063401d4009800e000c209822b003601c403f870a8003004c003801b00c608ac000816712d6229c00285ad074622cc45a85b50012023c15f8879010201da004c00701a6000c00986790b2615bc2b6838b037a0e34115889d000a149419388490c6607e403b840d09823b640eb82ee8003000405980090006004c00386790b2615bc2b6822b00c625ac1c581bd113a00542928849014d00560d78013045625ac33c85930ade001400d808f0b8a0fcc57f82ac8013004c003822b00c625ac33c85930ade001400d81af00120afc04783f315fe0174012400981a6004c33c8593064e18cc4eb40078006002420c8413000a130424383d1000e006c01582bb002a009c385821d009d00ae00280030012106420984c1090e0f4400d802b004e1c2c024804e80570014001800908321c1400984130982121c1e88007113a006c09184cd02360edc02c80af043a0de410c89f9136622ec431815d03ea1f644d64015802608bc15d878918fd001e0028003001210643828013000e104c26084870036229c45983e30afa00540138119023e0eac028870b01460acc223803100fe17a40168219043a099416f82070faa1f0a013c0130036))) (q (q (ReplayFast.packedGroup 5 0xcac010803f0082217a007c55d0b6a003c0058d0e802f0d8c16b82d5002a211475f8e930f22213411e84eb10d1004604c869a80030004008800305ae03ca008c00100220c740038219043603ac15f850d00450006194833300020d9c0d5836301d60cec00a8011057e04ba000c0010666005417e82eb00ee09dc07587608003001c00585b106520d8c00682110042000c04f87c90002003432288391b12005a008c02b0022001a015c005066e0c8a008c0110852012400884bb082900860068ef0803f003457f400f801a3ea453d400d800600ac010898d001e00dc021800d0066001419a83670f9217a403b802d003e087c0a7402d806e00cc00283630e76003412f802b07c6251a00fc50913f23c2c1d1803100b9003e01b8021194202ac017400d800a00cc1b18015001a00dc01a400d8066007c0028365005600841b18037001a00e40fe88fb01121312006c033000a0d9400f800d1332074400784c4801b001400f80370a3e0034029401f800a00cc142828b006e00ac0108367066a0ccc0168007043e08740e386930272007c16e8039807a104a016c033006e0a4403b80430516046401c84dd005900e6010802b082a00cc01b829100ee010c1458119007200b6016873b03621f2201cc03306660cd42608007043e0d941b384d90a2612242f180da806700dc18e402b805605e40108038805700ac019829f00920c8a019c02b004200cc375402b804200ac01ccca1006702ac024402b842e0a7c174819104620164019836700b60d3a011c03906d60da40498163002900863298043057600840018ca1000a001c2e2887d0e760112010c0470ca600ac18e800506ca0d9c010800b0a36001c02b821f1d4a031402683a501d60cd46a3402181d6011c01583cd0ca60c7400283650076031403a83c900460c9c19a8859004200f46a340238ca600ac023804305761cec18e800506ca00ec06287c9079203dc01186191ee20524210805280570014027802b0ca632840288053863a0d9c0218015009a03241a5402b8a92147c01540518ca60c7403b833500a600ba027c653000300046504047809e00141b180470ca6000c39d8051100e03bc0fc4051800a0d8c003821f06ce0d942e281251c6a185436a84d90c420a02027c6530639011e329804700ee010c3e485e904750136021831d002a0b941a54047800e087c329851b00ae0ea4650842b0091010e18e82fd05d6001201dc21d000d00e61388299002900a6219866b095a0c940ac87670f1e162200ec5d91c9900560028015008622e200ac01d0052238c01c82bb002a00ec0e08569012e1de40bb8e8f0ebe231c42086c50b2a) (ReplayFast.packedGroup 3 0x461928061004e006c25580dd003a022c353815280130044004805f132a06dc00a4011803214b40078007036e00544ca813b0116068400f804b12aa0044011401f85ae003400181e7020a007a011c04b0082255200cc00f001a000c0be88ad116a08e404585d9132a229c00a80dd063e16e400c8d950efa1aac0a9814d093204a424a88908033265415d88850b8a1fd42ef40178aba001c0be808b005205c4251889f115e1634452400f800e00040068003106a219c4368863001e0aec16682c7002a21144ca85c51c7621bc14482850031003e00080250a5a19bc512877d0ee61dec39486d10e92005c007886f06ba)) (q (ReplayFast.packedGroup 2 0x2644af84cb016d002e004800f000e000c00581b7002a0b5c0068a05061a2412005c1b5011600342ab831d0e4207b4005845312e100464598009801e0024008805f0472005a008c009001e00340018011002a006403082d70b6a027a00cc3250aba00347d3836318d1004619282cd0b6e00442ae852d00c9) (ReplayFast.packedGroup 1 0x280090026003c00480070006004400c8000800f06840da40018012003c003800100160bf44b8833506560054010829b036a241401789530252))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23199 : (runProg 6 (evenMask 217) (s23199,get4 s23199 0) p23199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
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
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h70 h76 h82 h84 h86 h88 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s23199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4852 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z6163 u118 118),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z1939,Z7062,Z1939,Z1939⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5241 u84 84) u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1317,Z6572,Z1317,Z1317⟩,⟨Z2326,(R Z7395 u118 118),Z2326,Z2326⟩,Z3320⟩,⟨⟨(R u79 Z550 79),Z5662,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1502 22),(R Z6777 u118 118),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7675,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3644⟩,⟨⟨(R u15 Z741 15),(R Z5956 u70 70),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1733 u36 36),(R Z6934 u70 70),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2865,(R Z7842 u118 118),Z2865,Z2865⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4890 u48 48) u107 107) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z6304,Z1167,Z1167⟩,⟨Z2015,(R Z7116 u118 118),Z2015,Z2015⟩,Z3210⟩,⟨⟨(R u79 Z334 79),(R (R Z5283 u84 84) u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,(R Z6640 u104 104),Z1366,Z1366⟩,⟨Z2356,(R (R Z7472 u104 104) u118 118),Z2356,Z2356⟩,Z3418⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z5793,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u22 Z1518 22),Z6828,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2634 113),(R Z7714 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3703⟩,⟨⟨(R u15 Z760 15),(R Z6023 u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1817 u107 107),(R Z6972 u70 70),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u113 Z2946 113),Z4142⟩⟩,⟨⟨⟨Z88,(R (R Z5111 u48 48) u112 112),Z88,Z88⟩,⟨Z1239,Z6452,Z1239,Z1239⟩,⟨Z2086,(R Z7161 u118 118),Z2086,Z2086⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z426 1),Z5510,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1398,(R Z6704 u118 118),Z1398,Z1398⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7612 u104 104),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3500⟩,⟨⟨Z669,(R (R Z5817 u106 106) u107 107),Z669,Z669⟩,⟨(R Z1550 u86 86),(R (R Z6867 u104 104) u118 118),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2700,Z7756,Z2700,Z2700⟩,Z3767⟩,⟨⟨Z922,(R Z6068 u70 70),Z922,Z922⟩,⟨Z1892,(R Z6991 u70 70),Z1892,Z1892⟩,Z2989,(R (R Z4498 u48 48) u112 112)⟩⟩,⟨⟨⟨Z139,(R Z5173 u106 106),Z139,Z139⟩,⟨Z1289,(R Z6528 u118 118),Z1289,Z1289⟩,⟨Z2144,Z7342,Z2144,Z2144⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z481 u12 12),(R (R (R Z5582 u48 48) u112 112) u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1478,Z6735,Z1478,Z1478⟩,⟨(R u113 Z2529 113),Z7642,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3596⟩,⟨⟨Z713,(R (R (R Z5849 u48 48) u106 106) u112 112),Z713,Z713⟩,⟨(R Z1631 u24 24),(R Z6893 u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u22 Z2773 22),(R Z7813 u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3828⟩,⟨⟨(R u18 Z984 18),Z6108,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1923,(R (R Z7016 u70 70) u104 104),Z1923,Z1923⟩,(R u127 Z3062 127),(R Z4761 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4872 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u22 (R u18 Z1093 18) 22),Z6248,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z1943,(R Z7075 u104 104),Z1943,Z1943⟩,(R u127 Z3164 127)⟩,⟨⟨(R u22 Z250 22),(R Z5247 u84 84),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1324,Z6591,Z1324,Z1324⟩,⟨Z2331,Z7424,Z2331,Z2331⟩,Z3351⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5721 u48 48) u112 112),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1506,(R Z6811 u104 104),Z1506,Z1506⟩,⟨(R u113 Z2575 113),Z7684,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3651⟩,⟨⟨(R u79 Z745 79),Z5984,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1737,(R (R Z6939 u70 70) u104 104),Z1737,Z1737⟩,(R Z2883 u24 24),Z3875⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4898 u48 48) u112 112),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1216 88),Z6348,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2027 u104 104),Z7127,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3219⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,Z6659,Z1375,Z1375⟩,⟨Z2366,Z7485,Z2366,Z2366⟩,Z3455⟩,⟨⟨(R u15 Z621 15),(R Z5799 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,Z6836,Z1529,Z1529⟩,⟨Z2647,Z7722,Z2647,Z2647⟩,Z3722⟩,⟨⟨(R u79 Z786 79),(R Z6032 u70 70),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6978 u70 70),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u113 Z2955 113),(R Z4218 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5129,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1262,(R Z6468 u104 104),Z1262,Z1262⟩,⟨Z2107,(R Z7170 u118 118),Z2107,Z2107⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z440 65),Z5531,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1405,(R Z6715 u70 70),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7619,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3553⟩,⟨⟨Z690,(R (R (R Z5824 u48 48) u107 107) u112 112),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6872 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R Z7766 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3791⟩,⟨⟨Z961,(R (R Z6076 u70 70) u104 104),Z961,Z961⟩,⟨Z1899,(R Z6997 u70 70),Z1899,Z1899⟩,Z3009,(R (R Z4606 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5183 u48 48) u112 112),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u18 Z1293 18),Z6539,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2154,(R Z7351 u118 118),Z2154,Z2154⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z485 u12 12),(R (R Z5604 u48 48) u112 112),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1482,(R Z6741 u104 104),Z1482,Z1482⟩,⟨(R u113 Z2534 113),Z7649,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3616⟩,⟨⟨Z720,(R (R (R Z5859 u48 48) u107 107) u112 112),Z720,Z720⟩,⟨(R u88 Z1649 88),(R Z6898 u70 70),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2815 63),(R (R Z7821 u104 104) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3832⟩,⟨⟨Z1023,Z6124,Z1023,Z1023⟩,⟨Z1927,(R (R Z7021 u70 70) u104 104),Z1927,Z1927⟩,Z3086,(R Z4770 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4876 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z6268 u104 104),Z1129,Z1129⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z7100 u104 104),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z3177⟩,⟨⟨(R u22 Z267 22),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1333,(R Z6604 u104 104),Z1333,Z1333⟩,⟨Z2343,Z7434,Z2343,Z2343⟩,Z3365⟩,⟨⟨(R u76 Z602 76),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1510,Z6819,Z1510,Z1510⟩,⟨(R u49 Z2598 49),(R Z7690 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3668⟩,⟨⟨(R u79 Z749 79),Z5995,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1763 u106 106),(R (R Z6944 u70 70) u118 118),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u88 Z2903 88),Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5062 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z6416,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2040,Z7136,Z2040,Z2040⟩,(R Z3227 u118 118)⟩,⟨⟨Z353,(R (R (R Z5307 u48 48) u84 84) u112 112),Z353,Z353⟩,⟨Z1388,(R Z6668 u118 118),Z1388,Z1388⟩,⟨(R Z2370 u48 48),(R Z7571 u104 104),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3465⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5803 u48 48) u107 107) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,Z6844,Z1536,Z1536⟩,⟨Z2669,(R Z7732 u118 118),Z2669,Z2669⟩,Z3737⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6051 u70 70),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6982 u70 70),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z2965,Z4422⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5139,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1268,(R Z6488 u118 118),Z1268,Z1268⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z7305 u118 118),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z449 65),(R Z5552 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1421,(R Z6721 u70 70),Z1421,Z1421⟩,⟨(R u49 Z2509 49),(R Z7630 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3572⟩,⟨⟨Z695,(R (R Z5832 u48 48) u112 112),Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6880,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),(R Z7779 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3795⟩,⟨⟨(R Z967 u84 84),(R Z6088 u70 70),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1906,(R Z7005 u70 70),Z1906,Z1906⟩,(R (R Z3015 u106 106) u124 124),(R (R (R Z4678 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z5222 u84 84),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u18 Z1299 18),Z6548,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2210 u44 44),(R Z7363 u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u76 Z497 76),(R Z5625 u106 106),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1492,(R Z6746 u118 118),Z1492,Z1492⟩,⟨(R u49 Z2542 49),(R Z7658 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3620⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5871 u48 48) u112 112) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6920 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2840 127),(R Z7829 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3854⟩,⟨⟨Z1065,Z6135,Z1065,Z1065⟩,⟨Z1931,(R Z7031 u70 70),Z1931,Z1931⟩,(R Z3095 u44 44),(R (R (R Z4780 u48 48) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1158 88),(R Z6286 u118 118),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z7108,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,Z3199⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1340 u82 82),(R Z6623 u118 118),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2348,Z7450,Z2348,Z2348⟩,Z3397⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5747 u48 48) u112 112),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u22 Z1514 22),Z6823,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2622 113),Z7696,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3692⟩,⟨⟨(R u79 Z753 79),Z6008,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1788 u36 36),(R Z6967 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u49 Z2921 49),Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5103,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6436,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2053 u36 36),(R (R Z7156 u104 104) u118 118),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5427 u48 48) u112 112),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1393,(R Z6696 u118 118),Z1393,Z1393⟩,⟨Z2384,Z7587,Z2384,Z2384⟩,Z3493⟩,⟨⟨(R u79 Z657 79),(R (R Z5811 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1545,(R Z6861 u118 118),Z1545,Z1545⟩,⟨(R Z2673 u36 36),(R Z7750 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3746⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R Z6060 u70 70),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1871,(R Z6986 u70 70),Z1871,Z1871⟩,Z2981,Z4450⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5158 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1285,Z6504,Z1285,Z1285⟩,⟨(R Z2135 u107 107),Z7333,(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R u127 Z3254 127)⟩,⟨⟨Z459,(R (R (R Z5568 u48 48) u106 106) u112 112),Z459,Z459⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z6725 u70 70),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2525 113),Z7637,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3579⟩,⟨⟨Z704,(R (R (R Z5843 u48 48) u106 106) u112 112),Z704,Z704⟩,⟨(R Z1627 u24 24),(R Z6889 u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u22 Z2763 22),(R Z7794 u118 118),(R u22 Z2763 22),(R u22 Z2763 22)⟩,Z3811⟩,⟨⟨(R u18 Z974 18),(R (R Z6096 u70 70) u118 118),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1918,(R Z7012 u70 70),Z1918,Z1918⟩,(R u63 Z3024 63),(R (R (R Z4714 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1305 18),(R Z6563 u118 118),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2300,(R (R Z7381 u104 104) u118 118),Z2300,Z2300⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5649 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1497,Z6768,Z1497,Z1497⟩,⟨(R u49 Z2546 49),(R Z7670 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3637⟩,⟨⟨(R u15 Z734 15),Z5918,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6924 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2852 127),(R Z7838 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3861⟩,⟨⟨(R Z1074 u86 86),Z6148,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1935,(R Z7035 u70 70),Z1935,Z1935⟩,(R u63 Z3128 63),Z4818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4855 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1084 22),(R Z6164 u118 118),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1940,Z7065,Z1940,Z1940⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z238 65),(R Z5242 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1318,(R Z6576 u104 104),Z1318,Z1318⟩,⟨Z2327,Z7396,Z2327,Z2327⟩,Z3324⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5694 u48 48) u107 107) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,Z6778,Z1503,Z1503⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7676 u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3645⟩,⟨⟨(R u79 Z742 79),Z5960,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1734 u36 36),(R Z6935 u70 70),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2871,(R Z7849 u118 118),Z2871,Z2871⟩,Z3868⟩⟩,⟨⟨⟨Z35,(R Z4891 u107 107),Z35,Z35⟩,⟨Z1168,Z6312,Z1168,Z1168⟩,⟨Z2016,Z7117,Z2016,Z2016⟩,Z3213⟩,⟨⟨(R u79 Z335 79),(R Z5284 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R (R Z6647 u104 104) u118 118),Z1369,Z1369⟩,⟨Z2357,(R Z7477 u118 118),Z2357,Z2357⟩,Z3420⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5796 u106 106) u107 107),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1519,(R Z6832 u104 104),Z1519,Z1519⟩,⟨(R u113 Z2635 113),(R (R Z7716 u104 104) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3713⟩,⟨⟨(R u15 Z761 15),(R Z6024 u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6973 u70 70),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u113 Z2947 113),Z4146⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5114,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1257 u17 17),Z6456,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2095,Z7162,Z2095,Z2095⟩,(R u63 Z3239 63)⟩,⟨⟨Z429,(R (R Z5517 u48 48) u112 112),Z429,Z429⟩,⟨Z1399,(R Z6711 u118 118),Z1399,Z1399⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7615 u104 104),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3505⟩,⟨⟨Z671,(R Z5818 u106 106),Z671,Z671⟩,⟨(R Z1551 u86 86),(R Z6868 u104 104),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2706 49),Z7758,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3771⟩,⟨⟨(R Z940 u17 17),(R Z6071 u70 70),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1893,(R Z6993 u70 70),Z1893,Z1893⟩,Z2990,Z4510⟩⟩,⟨⟨⟨Z141,(R (R (R Z5174 u48 48) u106 106) u112 112),Z141,Z141⟩,⟨(R u18 Z1290 18),Z6532,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2145,(R Z7346 u104 104),Z2145,Z2145⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z482 u12 12),(R (R Z5583 u48 48) u112 112),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1479,Z6736,Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R Z7645 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3613⟩,⟨⟨Z716,(R (R (R Z5853 u48 48) u107 107) u112 112),Z716,Z716⟩,⟨(R u88 Z1643 88),(R (R Z6894 u70 70) u104 104),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2774,(R Z7815 u118 118),Z2774,Z2774⟩,Z3829⟩,⟨⟨(R u18 Z985 18),Z6119,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1924,(R (R Z7018 u70 70) u104 104),Z1924,Z1924⟩,(R (R Z3068 u107 107) u124 124),Z4763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z6256,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z1944,(R Z7080 u118 118),Z1944,Z1944⟩,(R u127 Z3165 127)⟩,⟨⟨(R u22 Z261 22),(R Z5249 u84 84),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1326,(R Z6595 u118 118),Z1326,Z1326⟩,⟨Z2340,(R Z7427 u104 104),Z2340,Z2340⟩,Z3352⟩,⟨⟨(R u76 Z599 76),(R Z5723 u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1507,Z6812,Z1507,Z1507⟩,⟨Z2594,(R Z7685 u118 118),Z2594,Z2594⟩,Z3661⟩,⟨⟨(R u79 Z746 79),Z5988,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1750 100),(R Z6940 u70 70),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2884 u24 24),Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4899 u48 48) u112 112) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1217 88),Z6404,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2028 u104 104),Z7131,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3222⟩,⟨⟨(R u79 Z344 79),(R (R Z5297 u84 84) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,Z6660,Z1376,Z1376⟩,⟨Z2367,(R Z7486 u118 118),Z2367,Z2367⟩,Z3456⟩,⟨⟨(R u15 Z622 15),(R (R Z5800 u106 106) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1530,(R Z6837 u118 118),Z1530,Z1530⟩,⟨Z2656,(R Z7728 u118 118),Z2656,Z2656⟩,Z3724⟩,⟨⟨(R u79 Z787 79),(R Z6038 u70 70),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6979 u70 70),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u113 Z2956 113),(R (R (R Z4238 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5131 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1264,Z6472,Z1264,Z1264⟩,⟨Z2108,Z7171,Z2108,Z2108⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z441 65),Z5533,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R Z6716 u70 70),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7620,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3555⟩,⟨⟨Z691,(R Z5825 u107 107),Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6873,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),Z7767,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3792⟩,⟨⟨(R Z964 u84 84),(R Z6079 u70 70),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1900,(R (R Z6999 u70 70) u118 118),Z1900,Z1900⟩,(R (R Z3012 u106 106) u124 124),(R (R Z4608 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5187 u48 48) u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u18 Z1296 18),Z6540,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2155,(R Z7355 u104 104),Z2155,Z2155⟩,(R u63 Z3266 63)⟩,⟨⟨(R u76 Z486 76),(R Z5606 u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1483,Z6742,Z1483,Z1483⟩,⟨(R u113 Z2538 113),(R Z7650 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3617⟩,⟨⟨(R Z721 u70 70),(R (R Z5865 u48 48) u112 112),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u88 Z1650 88),(R (R Z6899 u70 70) u118 118),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2826 63),(R Z7822 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3842⟩,⟨⟨(R u22 Z1025 22),Z6127,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1928,(R Z7023 u70 70),Z1928,Z1928⟩,(R Z3092 u44 44),(R Z4771 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4877 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u24 24),Z6272,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z7101,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,Z3194⟩,⟨⟨Z269,(R Z5257 u84 84),Z269,Z269⟩,⟨(R Z1335 u82 82),Z6608,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2344,(R Z7437 u104 104),Z2344,Z2344⟩,Z3380⟩,⟨⟨(R u76 Z603 76),(R Z5737 u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u22 Z1511 22),Z6820,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2610 49),Z7691,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3689⟩,⟨⟨(R u79 Z750 79),Z5996,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,(R Z6945 u70 70),Z1765,Z1765⟩,(R (R Z2906 u104 104) u118 118),Z3881⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5064 u84 84),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z6420,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2046,(R Z7143 u118 118),Z2046,Z2046⟩,(R Z3228 u118 118)⟩,⟨⟨Z366,(R (R (R (R Z5308 u48 48) u84 84) u112 112) u124 124),Z366,Z366⟩,⟨Z1389,Z6672,Z1389,Z1389⟩,⟨(R Z2372 u48 48),Z7572,(R Z2372 u48 48),(R Z2372 u48 48)⟩,Z3488⟩,⟨⟨(R u79 Z647 79),(R Z5804 u107 107),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1538,Z6847,Z1538,Z1538⟩,⟨(R Z2670 u36 36),(R Z7734 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3738⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6052 u70 70),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1860 100),(R Z6983 u70 70),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2968,Z4426⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5141 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1273,Z6492,Z1273,Z1273⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7325 u104 104),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5555 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1423 76),(R Z6722 u70 70),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2514 49),Z7631,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3575⟩,⟨⟨Z696,(R (R (R Z5833 u48 48) u112 112) u124 124),Z696,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6881 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2750 u118 118),(R (R Z7780 u104 104) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3799⟩,⟨⟨Z969,(R Z6091 u70 70),Z969,Z969⟩,⟨Z1907,(R Z7006 u70 70),Z1907,Z1907⟩,(R Z3016 u106 106),(R (R (R Z4680 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5224 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u18 Z1302 18),Z6555,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2212 u44 44),(R Z7368 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1494,Z6747,Z1494,Z1494⟩,⟨(R u49 Z2543 49),(R Z7660 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3632⟩,⟨⟨(R u15 Z730 15),Z5882,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6921 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2841 127),(R (R Z7830 u104 104) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3858⟩,⟨⟨(R Z1070 u86 86),Z6136,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1932,(R (R Z7032 u70 70) u118 118),Z1932,Z1932⟩,(R Z3096 u44 44),(R (R Z4782 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4886 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1159 88),(R Z6287 u118 118),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1977,(R Z7111 u104 104),Z1977,Z1977⟩,Z3200⟩,⟨⟨(R u15 Z320 15),(R (R Z5266 u84 84) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R Z6624 u118 118),Z1341,Z1341⟩,⟨Z2353,(R Z7451 u118 118),Z2353,Z2353⟩,Z3399⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R (R Z5748 u48 48) u112 112) u124 124),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u22 Z1515 22),Z6825,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2624 113),(R Z7703 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3694⟩,⟨⟨(R u79 Z754 79),Z6015,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1789 u36 36),(R (R Z6969 u70 70) u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u49 Z2932 49),Z3998⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5104,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z6443 u118 118),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z7157 u104 104),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,(R u63 Z3234 63)⟩,⟨⟨Z406,(R (R Z5477 u48 48) u112 112),Z406,Z406⟩,⟨Z1394,Z6697,Z1394,Z1394⟩,⟨Z2394,(R Z7590 u104 104),Z2394,Z2394⟩,Z3495⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5812 u48 48) u112 112) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1547 u86 86),(R Z6863 u104 104),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u100 Z2679 100),(R (R Z7752 u104 104) u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3756⟩,⟨⟨(R u22 (R u18 Z877 18) 22),(R Z6063 u70 70),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1885,(R Z6988 u70 70),Z1885,Z1885⟩,Z2984,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5161 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1286,Z6512,Z1286,Z1286⟩,⟨Z2141,(R Z7336 u104 104),Z2141,Z2141⟩,(R u127 Z3255 127)⟩,⟨⟨Z469,(R (R (R Z5573 u48 48) u107 107) u112 112),Z469,Z469⟩,⟨Z1447,(R Z6727 u70 70),Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z7639,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3589⟩,⟨⟨Z707,(R (R Z5845 u106 106) u124 124),Z707,Z707⟩,⟨(R Z1628 u24 24),(R Z6890 u70 70),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2767,(R Z7796 u118 118),Z2767,Z2767⟩,Z3813⟩,⟨⟨Z978,(R Z6099 u70 70),Z978,Z978⟩,⟨Z1919,(R Z7013 u70 70),Z1919,Z1919⟩,(R u63 Z3025 63),(R (R Z4718 u48 48) u112 112)⟩⟩,⟨⟨⟨Z218,(R Z5234 u84 84),Z218,Z218⟩,⟨(R u18 Z1306 18),(R Z6564 u118 118),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2303,(R Z7382 u104 104),Z2303,Z2303⟩,Z3317⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5654,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1499,(R Z6772 u104 104),Z1499,Z1499⟩,⟨(R u49 Z2547 49),(R (R Z7671 u104 104) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3639⟩,⟨⟨(R u15 Z735 15),Z5939,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6925 u70 70) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2855,Z7839,Z2855,Z2855⟩,Z3862⟩,⟨⟨Z1075,Z6155,Z1075,Z1075⟩,⟨Z1936,(R (R Z7036 u70 70) u118 118),Z1936,Z1936⟩,(R u63 Z3140 63),(R Z4819 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1085 22),Z6168,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1941,Z7067,Z1941,Z1941⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1320,Z6579,Z1320,Z1320⟩,⟨Z2329,(R Z7416 u104 104),Z2329,Z2329⟩,Z3326⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5703 u48 48) u112 112) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1504,Z6781,Z1504,Z1504⟩,⟨(R u113 Z2569 113),Z7677,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3647⟩,⟨⟨(R u79 Z743 79),Z5968,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1735 u36 36),(R Z6936 u70 70),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2881 u24 24),(R Z7851 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4894 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1171,(R Z6343 u118 118),Z1171,Z1171⟩,⟨(R Z2024 u104 104),(R Z7121 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3215⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,(R (R Z6648 u104 104) u118 118),Z1370,Z1370⟩,⟨Z2358,Z7478,Z2358,Z2358⟩,Z3452⟩,⟨⟨(R u76 Z612 76),(R Z5797 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u22 Z1520 22),Z6833,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2636 113),Z7719,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3718⟩,⟨⟨(R u15 Z766 15),Z6028,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1847 100),(R Z6974 u70 70),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u113 Z2952 113),(R (R Z4174 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5123 u48 48) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1259 u17 17),Z6460,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2102,(R Z7168 u118 118),Z2102,Z2102⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z434 65),Z5521,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R Z6712 u118 118),Z1401,Z1401⟩,⟨Z2401,(R (R Z7616 u104 104) u118 118),Z2401,Z2401⟩,Z3536⟩,⟨⟨Z688,(R (R (R Z5819 u48 48) u106 106) u112 112),Z688,Z688⟩,⟨(R Z1552 u86 86),Z6870,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2712 49),(R Z7764 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3773⟩,⟨⟨(R Z941 u17 17),(R Z6072 u70 70),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1894,(R (R Z6994 u70 70) u104 104),Z1894,Z1894⟩,Z2991,(R (R Z4538 u48 48) u112 112)⟩⟩,⟨⟨⟨Z147,(R Z5177 u106 106),Z147,Z147⟩,⟨Z1291,Z6535,Z1291,Z1291⟩,⟨Z2146,Z7349,Z2146,Z2146⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z483 u12 12),Z5587,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1480,Z6737,Z1480,Z1480⟩,⟨(R u113 Z2531 113),Z7646,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3614⟩,⟨⟨(R Z718 u70 70),(R (R (R Z5857 u48 48) u107 107) u112 112),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u88 Z1646 88),(R Z6895 u70 70),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2806,(R Z7819 u104 104),Z2806,Z2806⟩,Z3830⟩,⟨⟨(R u18 Z986 18),Z6120,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1925,(R (R Z7019 u70 70) u104 104),Z1925,Z1925⟩,Z3073,(R (R Z4764 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4874 u124 124),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u22 (R u18 Z1095 18) 22),Z6260,(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z1955,Z7095,Z1955,Z1955⟩,(R u127 Z3166 127)⟩,⟨⟨Z262,(R (R Z5251 u84 84) u106 106),Z262,Z262⟩,⟨Z1327,(R Z6596 u118 118),Z1327,Z1327⟩,⟨Z2341,Z7431,Z2341,Z2341⟩,Z3357⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5724,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u22 Z1508 22),Z6817,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2596 49),Z7686,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3663⟩,⟨⟨(R u79 Z747 79),Z5991,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1751 100),(R Z6942 u70 70),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2885 u24 24),Z3877⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4900 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1218 88),Z6408,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2033,Z7133,Z2033,Z2033⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z5299 u48 48) u84 84) u107 107) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,Z6663,Z1382,Z1382⟩,⟨Z2368,(R Z7488 u118 118),Z2368,Z2368⟩,Z3458⟩,⟨⟨(R u15 Z634 15),(R Z5801 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1532,(R Z6841 u104 104),Z1532,Z1532⟩,⟨Z2665,Z7729,Z2665,Z2665⟩,Z3733⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z6040 u70 70),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1854 100),(R (R Z6980 u70 70) u118 118),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u113 Z2958 113),(R (R Z4354 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5134 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1265,Z6479,Z1265,Z1265⟩,⟨Z2109,(R Z7172 u118 118),Z2109,Z2109⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5538 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R Z6719 u70 70),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7621 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3559⟩,⟨⟨Z692,(R (R Z5828 u48 48) u112 112),Z692,Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6878,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),(R Z7768 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3793⟩,⟨⟨(R Z965 u84 84),(R Z6080 u70 70),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1901,(R Z7000 u70 70),Z1901,Z1901⟩,(R Z3013 u124 124),(R (R Z4634 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z5188 u48 48) u112 112) u124 124),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u18 Z1297 18),(R Z6544 u104 104),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2156,Z7356,Z2156,Z2156⟩,(R u63 Z3268 63)⟩,⟨⟨(R u76 Z488 76),(R (R Z5621 u48 48) u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1490,Z6744,Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z7651,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3618⟩,⟨⟨(R Z722 u70 70),(R (R (R Z5869 u48 48) u112 112) u124 124),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1655,(R Z6900 u70 70),Z1655,Z1655⟩,⟨(R u127 Z2834 127),(R Z7827 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3847⟩,⟨⟨Z1063,Z6128,Z1063,Z1063⟩,⟨Z1929,(R Z7024 u70 70),Z1929,Z1929⟩,Z3093,(R Z4775 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1154 u24 24),Z6280,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z7106,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,Z3196⟩,⟨⟨Z300,(R Z5259 u84 84),Z300,Z300⟩,⟨(R Z1338 u82 82),Z6616,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2345,Z7440,Z2345,Z2345⟩,Z3393⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R (R Z5739 u48 48) u107 107) u112 112),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1512,Z6821,Z1512,Z1512⟩,⟨Z2619,Z7693,Z2619,Z2619⟩,Z3690⟩,⟨⟨(R u79 Z751 79),(R Z6004 u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),(R (R Z6964 u70 70) u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2912,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6424 u104 104),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z7152 u104 104),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,(R Z3229 u118 118)⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5309 u48 48) u84 84) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1390,Z6691,Z1390,Z1390⟩,⟨Z2382,Z7577,Z2382,Z2382⟩,Z3489⟩,⟨⟨(R u79 Z648 79),(R (R Z5807 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1539,(R Z6849 u104 104),Z1539,Z1539⟩,⟨(R Z2671 u36 36),(R Z7741 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6056 u70 70),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6984 u70 70),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z2977,Z4438⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5144 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1282,Z6495,Z1282,Z1282⟩,⟨(R (R Z2133 u106 106) u107 107),Z7326,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z452 65),Z5558,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1426 76),(R Z6723 u70 70),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2515 49),(R Z7632 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3577⟩,⟨⟨Z697,(R (R Z5834 u48 48) u112 112),Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6882,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2755,(R Z7781 u104 104),Z2755,Z2755⟩,Z3800⟩,⟨⟨(R u18 Z972 18),(R Z6092 u70 70),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1911,(R (R Z7007 u70 70) u118 118),Z1911,Z1911⟩,(R (R Z3017 u106 106) u124 124),(R (R Z4694 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5226 u84 84),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u18 Z1303 18),Z6556,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2214 u44 44),Z7369,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3292 127)⟩,⟨⟨Z502,(R (R (R Z5639 u48 48) u107 107) u112 112),Z502,Z502⟩,⟨Z1495,Z6764,Z1495,Z1495⟩,⟨(R u49 Z2544 49),(R Z7665 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3633⟩,⟨⟨(R u15 Z731 15),Z5890,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6922 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2846 127),(R Z7831 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3859⟩,⟨⟨(R Z1071 u86 86),Z6140,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1933,(R Z7033 u70 70),Z1933,Z1933⟩,(R Z3097 u44 44),(R (R Z4809 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4887 u106 106) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1161 88),(R Z6288 u118 118),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1978,Z7112,Z1978,Z1978⟩,Z3201⟩,⟨⟨(R u79 Z328 79),(R Z5267 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,Z6628,Z1343,Z1343⟩,⟨Z2354,Z7452,Z2354,Z2354⟩,Z3408⟩,⟨⟨(R u76 Z608 76),(R (R Z5749 u48 48) u112 112),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1516,Z6826,Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R Z7710 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3696⟩,⟨⟨(R u79 Z755 79),Z6016,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1797 100),(R Z6970 u70 70),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u113 Z2940 113),(R (R Z4034 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5106,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R Z6444 u118 118),Z1235,Z1235⟩,⟨Z2083,Z7159,Z2083,Z2083⟩,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z5484 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,Z6700,Z1395,Z1395⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7603 u118 118),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3496⟩,⟨⟨(R u79 Z659 79),(R (R Z5813 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1548 u86 86),(R Z6865 u104 104),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u100 Z2685 100),(R Z7753 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3763⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z6064 u70 70),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1887,(R Z6989 u70 70),Z1887,Z1887⟩,Z2986,Z4466⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5164,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1287,Z6519,Z1287,Z1287⟩,⟨Z2142,Z7340,Z2142,Z2142⟩,(R u127 Z3257 127)⟩,⟨⟨Z478,(R (R Z5577 u48 48) u112 112),Z478,Z478⟩,⟨Z1470,(R Z6728 u70 70),Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z7640,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3593⟩,⟨⟨Z709,(R (R (R Z5847 u48 48) u106 106) u112 112),Z709,Z709⟩,⟨Z1629,(R Z6891 u70 70),Z1629,Z1629⟩,⟨(R u22 Z2768 22),(R Z7800 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3823⟩,⟨⟨Z979,(R Z6100 u70 70),Z979,Z979⟩,⟨Z1920,(R (R Z7014 u70 70) u118 118),Z1920,Z1920⟩,(R u63 Z3037 63),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5236 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1308 18),Z6568,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2317,Z7387,Z2317,Z2317⟩,Z3318⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5656 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1500,Z6775,Z1500,Z1500⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7672 u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3641⟩,⟨⟨(R u15 Z737 15),(R Z5947 u118 118),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6929 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2859,(R Z7840 u118 118),Z2859,Z2859⟩,Z3863⟩,⟨⟨(R u22 (R u18 Z1081 18) 22),Z6156,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z1937,Z7058,Z1937,Z1937⟩,(R u127 Z3151 127),(R (R Z4822 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4869 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1086 22),Z6244,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1942,Z7070,Z1942,Z1942⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z244 u70 70),(R (R Z5245 u84 84) u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1321,Z6580,Z1321,Z1321⟩,⟨Z2330,Z7423,Z2330,Z2330⟩,Z3327⟩,⟨⟨(R u76 Z594 76),(R (R Z5704 u48 48) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u22 Z1505 22),(R Z6791 u118 118),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2570 113),Z7682,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3649⟩,⟨⟨(R u79 Z744 79),Z5980,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1736 u36 36),(R Z6937 u70 70),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2882 u24 24),(R Z7852 u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4895,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1181,(R Z6344 u118 118),Z1181,Z1181⟩,⟨(R Z2025 u104 104),(R Z7126 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3216⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,(R Z6652 u104 104),Z1371,Z1371⟩,⟨Z2365,(R Z7484 u118 118),Z2365,Z2365⟩,Z3454⟩,⟨⟨Z618,(R (R (R Z5798 u48 48) u106 106) u112 112),Z618,Z618⟩,⟨Z1527,Z6835,Z1527,Z1527⟩,⟨Z2645,Z7720,Z2645,Z2645⟩,Z3719⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6031 u70 70),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1848 100),(R (R Z6975 u70 70) u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u113 Z2953 113),Z4186⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5127,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1260 u17 17),Z6464,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2104,Z7169,Z2104,Z2104⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5528 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R Z6713 u70 70),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7617 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3540⟩,⟨⟨Z689,(R Z5820 u106 106),Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6871,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2719 49),Z7765,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3787⟩,⟨⟨Z960,(R (R Z6075 u70 70) u104 104),Z960,Z960⟩,⟨Z1896,(R Z6995 u70 70),Z1896,Z1896⟩,Z2998,Z4550⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5179 u48 48) u107 107) u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1292,Z6536,Z1292,Z1292⟩,⟨Z2153,Z7350,Z2153,Z2153⟩,Z3264⟩,⟨⟨Z484,Z5599,Z484,Z484⟩,⟨Z1481,Z6738,Z1481,Z1481⟩,⟨(R u113 Z2533 113),Z7648,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3615⟩,⟨⟨(R Z719 u70 70),(R (R (R (R Z5858 u48 48) u107 107) u112 112) u124 124),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u88 Z1647 88),(R Z6897 u70 70),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u63 Z2814 63),(R Z7820 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3831⟩,⟨⟨Z990,Z6123,Z990,Z990⟩,⟨Z1926,(R (R (R Z7020 u70 70) u104 104) u118 118),Z1926,Z1926⟩,Z3082,(R Z4766 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1096 22),Z6264,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z1971 u104 104) u118 118),Z7096,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3175⟩,⟨⟨(R u22 Z263 22),(R Z5253 u84 84),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1330,Z6600,Z1330,Z1330⟩,⟨Z2342,(R Z7432 u118 118),Z2342,Z2342⟩,Z3359⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5728 u48 48) u112 112),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u22 Z1509 22),Z6818,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2597 49),(R Z7687 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3665⟩,⟨⟨(R u79 Z748 79),Z5992,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1754 100),(R Z6943 u70 70),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u88 Z2892 88),Z3878⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5061 u84 84),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1228 88),Z6412,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2034,Z7134,Z2034,Z2034⟩,(R Z3225 u118 118)⟩,⟨⟨Z349,(R (R (R Z5303 u48 48) u84 84) u112 112),Z349,Z349⟩,⟨Z1387,(R Z6667 u118 118),Z1387,Z1387⟩,⟨(R Z2369 u48 48),Z7567,(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3463⟩,⟨⟨(R u79 Z645 79),(R Z5802 u107 107),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1533,Z6842,Z1533,Z1533⟩,⟨(R Z2668 u36 36),(R Z7730 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3735⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z6044 u70 70),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6981 u70 70),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z2961,(R (R Z4406 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5137,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1267,(R Z6487 u118 118),Z1267,Z1267⟩,⟨Z2128,Z7295,Z2128,Z2128⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z447 65),Z5541,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R Z6720 u70 70),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7622,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3560⟩,⟨⟨Z694,Z5829,Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6879 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),(R Z7778 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3794⟩,⟨⟨(R Z966 u84 84),(R Z6087 u70 70),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,(R (R Z7002 u70 70) u104 104),Z1905,Z1905⟩,(R (R Z3014 u106 106) u124 124),(R (R (R Z4658 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z5189 u48 48) u112 112),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1298,Z6547,Z1298,Z1298⟩,⟨(R Z2157 u44 44),Z7361,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u76 Z496 76),(R Z5623 u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1491,Z6745,Z1491,Z1491⟩,⟨Z2541,(R Z7653 u104 104),Z2541,Z2541⟩,Z3619⟩,⟨⟨(R Z723 u70 70),(R (R Z5870 u48 48) u112 112),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6917 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2837 127),(R (R Z7828 u104 104) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3848⟩,⟨⟨Z1064,Z6132,Z1064,Z1064⟩,⟨Z1930,(R Z7026 u70 70),Z1930,Z1930⟩,(R Z3094 u44 44),(R (R Z4777 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4879 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1156 88),Z6284,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z1975 u70 70) u118 118),Z7107,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,Z3198⟩,⟨⟨(R u15 Z308 15),(R (R Z5261 u84 84) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1339 u82 82),Z6619,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2347,(R Z7442 u118 118),Z2347,Z2347⟩,Z3395⟩,⟨⟨(R u76 Z605 76),(R (R Z5743 u48 48) u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1513,(R Z6822 u104 104),Z1513,Z1513⟩,⟨(R u113 Z2621 113),(R Z7695 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3691⟩,⟨⟨(R u79 Z752 79),Z6007,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1787 u36 36),(R Z6965 u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u49 Z2920 49),Z3885⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z5072 u84 84),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6428,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z7154 u104 104),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z377 u24 24),(R (R Z5312 u84 84) u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1392,(R Z6695 u118 118),Z1392,Z1392⟩,⟨Z2383,(R Z7581 u104 104),Z2383,Z2383⟩,Z3491⟩,⟨⟨(R u79 Z656 79),Z5808,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1542,(R Z6854 u118 118),Z1542,Z1542⟩,⟨(R Z2672 u36 36),(R Z7746 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3741⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R Z6059 u70 70),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6985 u70 70) u104 104),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,Z2978,(R Z4446 u107 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5147,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1283,Z6496,Z1283,Z1283⟩,⟨(R Z2134 u106 106),Z7332,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3253 127)⟩,⟨⟨Z455,(R (R Z5562 u48 48) u112 112),Z455,Z455⟩,⟨(R u76 Z1432 76),(R (R Z6724 u70 70) u104 104),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7636 u104 104),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3578⟩,⟨⟨Z703,(R (R (R (R Z5839 u48 48) u106 106) u107 107) u112 112),Z703,Z703⟩,⟨Z1606,(R Z6886 u70 70),Z1606,Z1606⟩,⟨(R u22 Z2757 22),(R Z7792 u118 118),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3810⟩,⟨⟨(R u18 Z973 18),(R (R Z6095 u70 70) u118 118),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1912,(R (R Z7009 u70 70) u104 104),Z1912,Z1912⟩,Z3018,(R (R Z4710 u48 48) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z5228 u84 84) u106 106),Z194,Z194⟩,⟨Z1304,Z6559,Z1304,Z1304⟩,⟨Z2295,(R Z7380 u104 104),Z2295,Z2295⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z510 u106 106),(R (R (R Z5648 u48 48) u112 112) u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1496,Z6767,Z1496,Z1496⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7669 u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3635⟩,⟨⟨(R u15 Z732 15),Z5915,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6923 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2849 127),(R (R Z7832 u104 104) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3860⟩,⟨⟨(R Z1072 u86 86),(R Z6144 u104 104),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1934,(R (R Z7034 u70 70) u118 118),Z1934,Z1934⟩,(R u63 Z3127 63),Z4817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4888 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1162 88),Z6292,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1983,Z7114,Z1983,Z1983⟩,Z3209⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5281 u48 48) u84 84) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R Z6632 u104 104),Z1364,Z1364⟩,⟨Z2355,(R Z7459 u118 118),Z2355,Z2355⟩,Z3417⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z5792 u48 48) u112 112),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u22 Z1517 22),(R Z6827 u118 118),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2633 113),(R Z7712 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3697⟩,⟨⟨(R u79 Z757 79),Z6019,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1798 100),(R Z6971 u70 70),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u113 Z2943 113),Z4138⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z5108 u106 106),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1236,Z6448,Z1236,Z1236⟩,⟨Z2084,Z7160,Z2084,Z2084⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5495 u48 48) u107 107) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1396,(R Z6703 u118 118),Z1396,Z1396⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7605 u104 104),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3498⟩,⟨⟨(R u79 Z660 79),(R Z5816 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1549,(R Z6866 u104 104),Z1549,Z1549⟩,⟨(R (R Z2695 u84 84) u124 124),Z7755,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3765⟩,⟨⟨Z917,(R Z6067 u70 70),Z917,Z917⟩,⟨Z1891,(R (R Z6990 u70 70) u118 118),Z1891,Z1891⟩,Z2987,Z4470⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5168 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1288,(R Z6527 u118 118),Z1288,Z1288⟩,⟨Z2143,(R Z7341 u118 118),Z2143,Z2143⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z480 u12 12),(R (R Z5581 u48 48) u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1471,(R (R Z6729 u70 70) u118 118),Z1471,Z1471⟩,⟨(R u113 Z2528 113),(R Z7641 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3595⟩,⟨⟨Z710,(R (R (R (R Z5848 u48 48) u106 106) u112 112) u124 124),Z710,Z710⟩,⟨(R Z1630 u24 24),(R Z6892 u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u22 Z2769 22),(R (R Z7801 u104 104) u118 118),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3826⟩,⟨⟨Z980,Z6107,Z980,Z980⟩,⟨Z1922,(R Z7015 u70 70),Z1922,Z1922⟩,(R u127 Z3057 127),Z4754⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5238 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1315,Z6571,Z1315,Z1315⟩,⟨Z2318,Z7392,Z2318,Z2318⟩,Z3319⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5659 u48 48) u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1501,Z6776,Z1501,Z1501⟩,⟨(R u49 Z2549 49),Z7674,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3642⟩,⟨⟨(R u15 Z739 15),(R Z5955 u70 70),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1712,(R (R Z6930 u70 70) u118 118),Z1712,Z1712⟩,⟨Z2862,Z7841,Z2862,Z2862⟩,Z3864⟩,⟨⟨(R u22 (R u18 Z1082 18) 22),Z6159,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z1938,(R Z7061 u104 104),Z1938,Z1938⟩,(R u127 Z3152 127),(R (R Z4834 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23199 ok23199)
