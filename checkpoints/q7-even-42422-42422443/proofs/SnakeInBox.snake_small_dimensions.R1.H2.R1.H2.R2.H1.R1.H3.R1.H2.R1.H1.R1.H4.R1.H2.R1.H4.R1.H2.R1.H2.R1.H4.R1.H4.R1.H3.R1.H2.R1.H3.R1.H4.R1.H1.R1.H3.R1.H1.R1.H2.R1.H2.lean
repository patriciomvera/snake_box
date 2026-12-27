import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s32917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 57349) (lf 57349)) (node (lf 846764701413179532) (lf 83568521445400) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1135012671898730652) (lf 801722103908155412) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860028488) (lf 9002902897670079692812) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10268778631) (lf 3522881) (lf 10268778631) (lf 10268778631)) (node (lf 11745419399) (lf 12214403126) (lf 11745419399) (lf 11745419399)) (node (lf 614413) (lf 1044940128856637490) (lf 614413) (lf 614413)) (node (lf 16175194345) (lf 8560118002699601379364) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715085) (lf 3277173) (lf 10805715085) (lf 10805715085)) (node (lf 32439284424723) (lf 9298023799943902789678) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061571222) (lf 134154915668084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259515448) (lf 972888582535069752) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31338296188937) (lf 7084252365015470014480) (lf 31338296188937) (lf 31338296188937)) (node (lf 66524279136281) (lf 105014769737770) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 8707709954294892953608) (lf 876645) (lf 876645)) (node (lf 1153060609204256956) (lf 1099005866923688040) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1335435) (lf 3473695) (lf 1335435) (lf 1335435)) (node (lf 1237135) (lf 131951865233436) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705568800) (lf 1062954525352886292) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 9003074034455920082956) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3440975) (lf 11476885643) (lf 11476885643)) (node (lf 12416491657) (lf 138550948364346) (lf 12416491657) (lf 12416491657)) (node (lf 16040714383) (lf 1062954527768805432) (lf 16040714383) (lf 16040714383)) (node (lf 7718199347) (lf 1062968270321975332) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 12685041829) (lf 1080963973643927606) (lf 12685041829) (lf 12685041829)) (node (lf 138003407855819) (lf 7305541231908302716936) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956054201) (lf 891816086486958140) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 119307817394313) (lf 9297978747454954586128) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953526425) (lf 891787499385962504) (lf 12953526425) (lf 12953526425)) (node (lf 1925315) (lf 1062968268442927112) (lf 1925315) (lf 1925315)) (lf 2023663))) (node (node (node (lf 9463472261) (lf 3244331) (lf 9463472261) (lf 9463472261)) (node (lf 10805813393) (lf 864776895999770652) (lf 10805813393) (lf 10805813393)) (node (lf 12027736550504451858438) (lf 105014367060004) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 131957302051044) (lf 972880883537641492) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 85771370446980) (lf 3490139) (lf 85771370446980) (lf 85771370446980)) (node (lf 129204361715851) (lf 16643981384) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470512451469814947858) (lf 108864469696582) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 112434676557187077582389332) (lf 909818390368567334) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 86321931657363) (lf 12215148598) (lf 86321931657363) (lf 86321931657363)) (node (lf 846777896962130068) (lf 9298122889031309770816) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 8389369947) (lf 6936714436824497684488) (lf 8389369947) (lf 8389369947)) (node (lf 16980599003) (lf 8707908141265799938108) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 8855139800492854706200) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648923) (lf 860277698176778252) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443580645) (lf 6567779557548658819084) (lf 16443580645) (lf 16443580645)) (lf 17249050873))) (node (node (node (lf 13355835527) (lf 3522871) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 8855446047466539712540) (lf 1466531) (lf 1466531)) (node (lf 6107553867) (lf 860290894329774122) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 1098997066267262996) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 3211625) (lf 13892968591) (lf 13892968591)) (node (lf 11745452175) (lf 138552827412566) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045589) (lf 118761350226002) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 7748542335944778924082) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893331) (lf 1008906383028650038) (lf 10268893331) (lf 10268893331)) (node (lf 93694038668630720082395158) (lf 1080987063388209224) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778319) (lf 8560090965708674318344) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 1044946171204436042) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 6715398552731947221016) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 118760074739724) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 6936804511016068513804) (lf 15638257831) (lf 15638257831)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3293461) (lf 155659) (lf 155659)) (node (lf 221199) (lf 1080947480969510936) (lf 221199) (lf 221199)) (node (lf 516151) (lf 891817739512496148) (lf 516151) (lf 516151)) (node (lf 16712016101) (lf 8707773006888699510796) (lf 16712016101) (lf 16712016101))) (node (node (lf 1138699) (lf 3260741) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 761869) (lf 891817741928415288) (lf 761869) (lf 761869)) (node (lf 17248952557) (lf 8560136017098110894116) (lf 17248952557) (lf 17248952557))) (node (node (lf 1319057) (lf 3375481) (lf 1319057) (lf 1319057)) (node (lf 11289920813158002606098) (lf 1116988373153153070) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709622509721) (lf 129749620613212) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775554793) (lf 945857082992246840) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345598984) (lf 100065222246416) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1405189058262908952) (lf 860264503768612872) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942187) (lf 891787499184635912) (lf 942187) (lf 942187)) (node (lf 1056863) (lf 1099008059235991644) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1318945) (lf 7084333436405832597532) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 860285396368900132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772246187) (lf 8560027921910960783380) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3162451) (lf 1155085) (lf 1155085)) (node (lf 1908921) (lf 117660629778496) (lf 1908921) (lf 1908921)) (node (lf 15101190289) (lf 909832140706365500) (lf 15101190289) (lf 15101190289)) (node (lf 16443662515) (lf 1098968476817260580) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443138213) (lf 1135009369000935482) (lf 16443138213) (lf 16443138213)) (node (lf 1126021967331868874) (lf 8559919828922833928200) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445854497302812229816) (lf 909830484996472892) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7969714099905612644488) (lf 9150449830861283524624) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622809) (lf 945830694914506760) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 1098953083654471688) (lf 1876069) (lf 1876069)) (lf 9445859000902036996286))) (node (node (node (lf 11074183301) (lf 3359023) (lf 11074183301) (lf 11074183301)) (node (lf 12953329817) (lf 9298023790048298139676) (lf 12953329817) (lf 12953329817)) (node (lf 127007486173319) (lf 1062939679261188132) (lf 127007486173319) (lf 127007486173319)) (node (lf 1957999) (lf 891794096254402580) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3408225) (lf 1140973575) (lf 1140973575)) (node (lf 1053937981793255562) (lf 123159127523406) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 1062958370959122502) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028083) (lf 9003074048749571244070) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537345173) (lf 1597512) (lf 10537345173) (lf 10537345173)) (node (lf 1098981675118133396) (lf 9150666030031676768320) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 68725987057749) (lf 8707601867903835865096) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250203) (lf 1044953874094161990) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 100065759117336) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 860280996711710732) (lf 102816351084699) (lf 102816351084699)) (node (lf 1099008067021611172) (lf 738667310877016076) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 17249018097))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1315106069256880132) (lf 102266258800686) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7181262859) (lf 118758665084970) (lf 7181262859) (lf 7181262859)) (node (lf 1974385) (lf 8707908119275567382548) (lf 1974385) (lf 1974385))) (node (node (lf 18143082815497) (lf 3309933) (lf 18143082815497) (lf 18143082815497)) (node (lf 96218744414351) (lf 138553095848026) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248573974) (lf 1044950575089516626) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880279) (lf 1098976173398655026) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 1116994973108994106) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 8265105228598277226574) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 7305739390291907379208) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 1062968273408983122) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86322065875085) (lf 9297942723055982067736) (lf 86322065875085) (lf 86322065875085)) (node (lf 1423205656064114716) (lf 1044940126306500620) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16577781927) (lf 828739303424589836) (lf 16577781927) (lf 16577781927)) (lf 3178761)))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 1204357) (lf 1204357)) (node (lf 1319067) (lf 102265050841116) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 945860935041040404) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 118756651794444) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3211591) (lf 5033517067) (lf 5033517067)) (node (lf 1515687) (lf 105565599039546) (lf 1515687) (lf 1515687)) (node (lf 12322920488879339946054) (lf 945860937456959544) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17248952553) (lf 8707755005684329529380) (lf 17248952553) (lf 17248952553))) (node (node (lf 3422724115) (lf 3506553) (lf 3422724115) (lf 3422724115)) (node (lf 16308953267) (lf 864791188845625398) (lf 16308953267) (lf 16308953267)) (node (lf 123159866687640) (lf 1062977062656868447) (lf 123159866687640) (lf 123159866687640)) (node (lf 136905775325369) (lf 1062968271664152632) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 119307280507017) (lf 113259361976336) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639129) (lf 860277697908342792) (lf 12416639129) (lf 12416639129)) (node (lf 1990885) (lf 909801897694150664) (lf 1990885) (lf 1990885)) (lf 115457138689183988937637950))) (node (node (node (lf 2483101701) (lf 3326245) (lf 2483101701) (lf 2483101701)) (node (lf 6509830173) (lf 7084369465202851627036) (lf 6509830173) (lf 6509830173)) (node (lf 696393) (lf 891817740586237988) (lf 696393) (lf 696393)) (node (lf 7584194667) (lf 7748380189865518874644) (lf 7584194667) (lf 7584194667))) (node (node (lf 1946296333) (lf 3342675) (lf 1946296333) (lf 1946296333)) (node (lf 32438747488267) (lf 136352327729216) (lf 32438747488267) (lf 32438747488267)) (node (lf 16107815056) (lf 105015977672764) (lf 16107815056) (lf 16107815056)) (node (lf 16846315699) (lf 6936804525309719674918) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496389) (lf 10939924496) (lf 15944596496389) (lf 15944596496389)) (node (lf 16443220153) (lf 1008911876090298432) (lf 16443220153) (lf 16443220153)) (node (lf 9224371956382669815962) (lf 7305577260705321746440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 945859282015502396) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161560200) (lf 9298275985030361579536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622809) (lf 74773166784520) (lf 16711622809) (lf 16711622809)) (node (lf 7047258149) (lf 6051198665889813790732) (lf 7047258149) (lf 7047258149)) (lf 8658067553))) (node (node (node (lf 2617319431) (lf 3522863) (lf 2617319431) (lf 2617319431)) (node (lf 8265006124671490523280) (lf 1134992876326420508) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1035941177349128326) (lf 118758396649510) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960527) (lf 8707773011286746021908) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 3514795) (lf 5301985295) (lf 5301985295)) (node (lf 25841409253391) (lf 14362001492) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 118760812568650) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 118758665060394) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 14362632278) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 1008919572671742024) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057693) (lf 765686709618032648) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 1098987168514932806) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 113259898847256) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 828739303625916428) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274567) (lf 7305658327697637818380) (lf 7047274567) (lf 7047274567)) (lf 17248952513))) (node (node (node (lf 13745036271621) (lf 3277117) (lf 13745036271621) (lf 13745036271621)) (node (lf 1876133) (lf 11677630510) (lf 1876133) (lf 1876133)) (node (lf 129206509461643) (lf 1098983323848310826) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657386792662171752) (lf 972868789983297572) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971784712) (lf 3441009) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1974447) (lf 136355548954736) (lf 1974447) (lf 1974447)) (node (lf 135804250415303) (lf 1098993770618060882) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 846777891189915704) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 83572547584016) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 1080987063388209236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 8560117987306438590472) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719037) (lf 1098993765584699474) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914654638229) (lf 8855256894083166552088) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472891) (lf 1062926485121916940) (lf 139101174472891) (lf 139101174472891)) (node (lf 66528037642343) (lf 972880883000770572) (lf 66528037642343) (lf 66528037642343)) (lf 3326217)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 1269911) (lf 10469670940) (lf 1269911) (lf 1269911)) (node (lf 11806208975238779568160) (lf 105013293318164) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040960235) (lf 1044912086343974924) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3195211) (lf 11476770955) (lf 11476770955)) (node (lf 15637733513) (lf 119859250413626) (lf 15637733513) (lf 15637733513)) (node (lf 16040714443) (lf 105015709237304) (lf 16040714443) (lf 16040714443)) (node (lf 7852679251) (lf 945846087875969060) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 12685090995) (lf 963870381587365942) (lf 12685090995) (lf 12685090995)) (node (lf 136354476007576) (lf 5460866824533992112136) (lf 136354476007576) (lf 136354476007576)) (node (lf 136905641238745) (lf 1098979471933538360) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 119307817394325) (lf 136349106503696) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416639129) (lf 860285394489851912) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 945830694713180168) (lf 1990887) (lf 1990887)) (lf 2105535))) (node (node (node (lf 106501) (lf 3309863) (lf 106501) (lf 106501)) (node (lf 4362346513) (lf 8855256896282189807644) (lf 4362346513) (lf 4362346513)) (node (lf 47834058006599) (lf 945860936114782244) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091627) (lf 6936804515414115024916) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 702640716170477700) (lf 3473751) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 10994736874783047434250) (lf 14362001480) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 1098983325056270396) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 8707709970787567370278) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10182981046451145187346) (lf 837759151089598488) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12684927125) (lf 9298086860234290741312) (lf 12684927125) (lf 12684927125)) (node (lf 53332555816989) (lf 8559955857719852957704) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 1098997068951617596) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644179) (lf 7084252369413516525592) (lf 3959644179) (lf 3959644179)) (node (lf 67623924949035) (lf 1062924286098661384) (lf 67623924949035) (lf 67623924949035)) (node (lf 958565) (lf 7748299120674179547148) (lf 958565) (lf 958565)) (lf 8658034753))) (node (node (node (lf 10134560903) (lf 3309875) (lf 10134560903) (lf 10134560903)) (node (lf 417827) (lf 1116978477548601372) (lf 417827) (lf 417827)) (node (lf 4899528713) (lf 1062954526560845862) (lf 4899528713) (lf 4899528713)) (node (lf 16175194319) (lf 8707809040083765051412) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 3260771) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594852390) (lf 16643981396) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5704933397) (lf 1044946171204460618) (lf 5704933397) (lf 5704933397)) (node (lf 2023543) (lf 8560118010396182773810) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 16107462768) (lf 5838675991) (lf 5838675991)) (node (lf 30239992635415) (lf 136347495596104) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369885) (lf 7305712368694143107080) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366077) (lf 8707809069770579001418) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537319477269) (lf 123155503644696) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227823600260169882) (lf 909832137485139980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 6936777489418304241676) (lf 6912794663) (lf 6912794663)) (lf 3187075))) (node (node (node (lf 9740205143286557491204) (lf 3408193) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 56628540203047) (lf 136351119769646) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173196812426) (lf 118760075051058) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192107241) (lf 6936804524210208047140) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187983) (lf 3539313) (lf 1187983) (lf 1187983)) (node (lf 1974417) (lf 9297978763947629002798) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 127557845188703) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295481) (lf 972886383511781432) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 31337759301641) (lf 9150269686876188377104) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 105012488036360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272225) (lf 7453331357280361742344) (lf 15101272225) (lf 15101272225)) (node (lf 9445872513900345131196) (lf 127557845188700) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 720662262378037388) (lf 864774696171208728) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559197) (lf 738671709124853780) (lf 12953559197) (lf 12953559197)) (node (lf 13282196226605860044900) (lf 972886380558991372) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3375377))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 90117) (lf 90117)) (node (lf 270359) (lf 1008889885857742872) (lf 270359) (lf 270359)) (node (lf 1564735) (lf 860288693830090772) (lf 1564735) (lf 1564735)) (node (lf 16175145191) (lf 972888579582279692) (lf 16175145191) (lf 16175145191))) (node (node (lf 10268778629) (lf 3547567) (lf 10268778629) (lf 10268778629)) (node (lf 15503581351) (lf 113261912113206) (lf 15503581351) (lf 15503581351)) (node (lf 6241738765) (lf 1044932977064927282) (lf 6241738765) (lf 6241738765)) (node (lf 1974511) (lf 8707691955289546227748) (lf 1974511) (lf 1974511))) (node (node (lf 10805715085) (lf 3309941) (lf 10805715085) (lf 10805715085)) (node (lf 63225878470707) (lf 927837185985019950) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061472918) (lf 127556167467100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164280) (lf 909828285973217336) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 84626873552489231146975240) (lf 702640712344371216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023577) (lf 12818571356) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 9002857859474782650376) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 1099008065946943596) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597579) (lf 3490079) (lf 1597579) (lf 1597579)) (node (lf 1564823) (lf 136349911810076) (lf 1564823) (lf 1564823)) (node (lf 12953559225) (lf 1062930883168428052) (lf 12953559225) (lf 12953559225)) (node (lf 16040943787) (lf 7748371182666264117268) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 3457359) (lf 13624369291) (lf 13624369291)) (node (lf 15637880997) (lf 12885491776) (lf 15637880997) (lf 15637880997)) (node (lf 131405532717255) (lf 1062950674377728056) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 1098997067341004836) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 12685041813) (lf 1116992771199762486) (lf 12685041813) (lf 12685041813)) (node (lf 120410684874907) (lf 7453115184498247565320) (lf 120410684874907) (lf 120410684874907)) (node (lf 136904835801273) (lf 8560181066288524214332) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 119309428072601) (lf 7084387473004291375120) (lf 119309428072601) (lf 119309428072601)) (node (lf 16711688377) (lf 909832137216704520) (lf 16711688377) (lf 16711688377)) (node (lf 1925283) (lf 1098997065461956616) (lf 1925283) (lf 1925283)) (lf 2023615))) (node (node (node (lf 10000343173) (lf 3260715) (lf 10000343173) (lf 10000343173)) (node (lf 12953329821) (lf 8043645193033766928412) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504854511622) (lf 90166329573412) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 138554573168874) (lf 846758099980615700) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 85771571798148) (lf 3539291) (lf 85771571798148) (lf 85771571798148)) (node (lf 129205167022219) (lf 16912449608) (lf 129205167022219) (lf 129205167022219)) (node (lf 12470512453668838203410) (lf 108858027245638) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 13724936103172250681444) (lf 9002956955159259398182) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268876947) (lf 12483584058) (lf 10268876947) (lf 10268876947)) (node (lf 1098981675520901284) (lf 9298140903429819285568) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 6241869853) (lf 7305649318299359805448) (lf 6241869853) (lf 6241869853)) (node (lf 16980598971) (lf 909835982554611782) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 9150287705672744402968) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393267) (lf 738667311078342668) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443613413) (lf 6789140486433576091660) (lf 16443613413) (lf 16443613413)) (lf 17249050865))) (node (node (node (lf 11208417415) (lf 3211577) (lf 11208417415) (lf 11208417415)) (node (lf 1351717) (lf 9150593952646429409308) (lf 1351717) (lf 1351717)) (node (lf 7181295691) (lf 891817740988891178) (lf 7181295691) (lf 7181295691)) (node (lf 16040911023) (lf 1044916484390486036) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 3309929) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16040452267) (lf 123159932829786) (lf 16040452267) (lf 16040452267)) (node (lf 7852433429) (lf 118761349439570) (lf 7852433429) (lf 7852433429)) (node (lf 16712130791) (lf 945853784457363506) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893319) (lf 864793393975787578) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 1135030259721961544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 8707664918298619166728) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672121417788) (lf 1062960569982353482) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127537679366701088780) (lf 7084333434206809341976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 118756651819020) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 7305739392490930634764) (lf 16040911047) (lf 16040911047)) (lf 3293443)))) (node (node (node (node (lf 9518673074317735018500) (lf 3326229) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 188431) (lf 1116976278525345816) (lf 188431) (lf 188431)) (node (lf 516143) (lf 891794096455729172) (lf 516143) (lf 516143)) (node (lf 16712081641) (lf 972892977628856332) (lf 16712081641) (lf 16712081641))) (node (node (lf 2885787659) (lf 3293509) (lf 2885787659) (lf 2885787659)) (node (lf 1368229) (lf 131953610063926) (lf 1368229) (lf 1368229)) (node (lf 892941) (lf 891813887665029176) (lf 892941) (lf 892941)) (node (lf 17248952557) (lf 8707709969688055742500) (lf 17248952557) (lf 17248952557))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 11289920815357025861650) (lf 9150593962542034059310) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136903762043033) (lf 134153237332060) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775554777) (lf 8560235107285029503032) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84122774184073) (lf 102264245534736) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405189058732695576) (lf 630578720997998600) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 13060808272824844976162) (lf 8707754990291166740488) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 1007727) (lf 9003074085033454960744) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 2214830105) (lf 783712102706954268) (lf 2214830105) (lf 2214830105)) (node (lf 1630403) (lf 801730900001177636) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 8707601874500905631764) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944059559947) (lf 3195219) (lf 15944059559947) (lf 15944059559947)) (node (lf 1908873) (lf 119859653066816) (lf 1908873) (lf 1908873)) (node (lf 16175079569) (lf 909830485197799484) (lf 16175079569) (lf 16175079569)) (node (lf 16577880275) (lf 8707908128071660404772) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 16443138197) (lf 927847081589669952) (lf 16443138197) (lf 16443138197)) (node (lf 999919527894007962) (lf 8707493781512778776584) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9187586568371679461560) (lf 8560199080687033729084) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7969822190145161576596) (lf 9298023783451228373008) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953526425) (lf 118760074706952) (lf 12953526425) (lf 12953526425)) (node (lf 7315726437) (lf 8707908112678497615880) (lf 7315726437) (lf 7315726437)) (lf 2105473))) (node (node (node (lf 738671712145571973) (lf 3408175) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 15100813465) (lf 85767544700956) (lf 15100813465) (lf 15100813465)) (node (lf 127008023044231) (lf 1062954526426628132) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584211047) (lf 8560181044298291658772) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154255887) (lf 3440993) (lf 3154255887) (lf 3154255887)) (node (lf 1053944578863022218) (lf 131955220676686) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 1098987173548294214) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114419) (lf 6936804527508742930474) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876933) (lf 13825761358) (lf 10268876933) (lf 10268876933)) (node (lf 1098981675520786580) (lf 9298239982621621616704) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 53332555767837) (lf 6936723444023752441864) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 1062968272603676742) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 102264782405656) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109995) (lf 860285394758287372) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 8560027917512914272268) (lf 1892455) (lf 1892455)) (lf 17249018081))) (node (node (node (lf 1122313) (lf 3473723) (lf 1122313) (lf 1122313)) (node (lf 1315106069256880132) (lf 105564793733166) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12175328519692063694858) (lf 105014769713194) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129856946281) (lf 9003056024455457079316) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035172900632860393480) (lf 3285391) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8781505959233624260750) (lf 131956428636256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 1044950569250971730) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 8707908135768241799218) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 10939433032) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 1008923970718318676) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 7748461248061741924360) (lf 1843297) (lf 1843297)) (node (lf 139105067245757) (lf 1098997070428012626) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186389) (lf 6863008534118911098904) (lf 103914386186389) (lf 103914386186389)) (node (lf 1423205656265465884) (lf 1044912086343999500) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15503777959) (lf 8560117989505461846028) (lf 15503777959) (lf 15503777959)) (lf 3211529)))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 1335429) (lf 1335429)) (node (lf 1319063) (lf 105563585773596) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 945837291984273428) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 1044953870201847820) (lf 7315742763) (lf 7315742763))) (node (node (lf 80396297311661228071944203) (lf 3293511) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1368201) (lf 12482838586) (lf 1368201) (lf 1368201)) (node (lf 12322920488879339945998) (lf 118760075100216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974505) (lf 909817290856939556) (lf 1974505) (lf 1974505))) (node (node (lf 5570207763) (lf 3539321) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 864791189650931766) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454570648) (lf 1099005865245966440) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 141303956283625) (lf 1098997068683182136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 119309428007063) (lf 9664364560) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622839) (lf 738665112055087112) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 8560199052099731406856) (lf 1876163) (lf 1876163)) (lf 2105595))) (node (node (node (lf 73733) (lf 3162407) (lf 73733) (lf 73733)) (node (lf 2214797329) (lf 819740898920677404) (lf 2214797329) (lf 2214797329)) (node (lf 6778691657) (lf 891802892548751396) (lf 6778691657) (lf 6778691657)) (node (lf 68727060930661) (lf 8707610881700160389140) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887580933094851559428) (lf 3359063) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 58827831894059) (lf 138551351017536) (lf 58827831894059) (lf 58827831894059)) (node (lf 131956429406352) (lf 1044940129527726140) (lf 131956429406352) (lf 131956429406352)) (node (lf 16309182643) (lf 972878685722312742) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190542357) (lf 837759150552727568) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416491669) (lf 1080969471201968192) (lf 12416491669) (lf 12416491669)) (node (lf 53332555817045) (lf 7748299118475156291592) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615731) (lf 118759873019964) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269787) (lf 85772107743256) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 1044940126038065160) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852630117) (lf 6789068428839538032652) (lf 7852630117) (lf 7852630117)) (lf 8658067521))) (node (node (node (lf 4764803079) (lf 3162419) (lf 4764803079) (lf 4764803079)) (node (lf 303139) (lf 981870486714220572) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 105014501277734) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449731119) (lf 972892978165727252) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 3539297) (lf 9731956875) (lf 9731956875)) (node (lf 61026049810471) (lf 14630469716) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241820755) (lf 111063492952138) (lf 6241820755) (lf 6241820755)) (node (lf 16712114405) (lf 1062968270724628522) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910035) (lf 14631067738) (lf 1677910035) (lf 1677910035)) (node (lf 65424767508531) (lf 117653516222536) (lf 65424767508531) (lf 65424767508531)) (node (lf 8389369941) (lf 8560054936911655288840) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084845) (lf 8707908146763358076998) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537051025429) (lf 10201235480) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029098) (lf 860290892316508172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274535) (lf 747674510131773452) (lf 7047274535) (lf 7047274535)) (lf 17248821441))) (node (node (node (lf 40133852274697) (lf 3326269) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369281669) (lf 117659421818926) (lf 15369281669) (lf 15369281669)) (node (lf 1053962173398212802) (lf 860290894866645042) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723052) (lf 6936777502612443775012) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971768328) (lf 3457393) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16174669969) (lf 138554572243056) (lf 16174669969) (lf 16174669969)) (node (lf 119311441649815) (lf 14497079388) (lf 119311441649815) (lf 119311441649815)) (node (lf 9150697582724241866934) (lf 8560136028093227171896) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7896026202252887867526) (lf 6715299469142098378768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 1135030259721961556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695200) (lf 8707691939896383438856) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653501) (lf 8707908153360427843666) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638221) (lf 7084387477402337886232) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107357) (lf 1098983321835044876) (lf 12685107357) (lf 12685107357)) (node (lf 62129454243913) (lf 846753701934104588) (lf 62129454243913) (lf 62129454243913)) (lf 3457291)))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1335431) (lf 1335431)) (node (lf 1269903) (lf 117658213859356) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601592) (lf 81370236551188) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846266603) (lf 1062926485121892364) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624254603) (lf 3342667) (lf 13624254603) (lf 13624254603)) (node (lf 1515685) (lf 123157785346106) (lf 1515685) (lf 1515685)) (node (lf 13893197967) (lf 101161445851192) (lf 13893197967) (lf 13893197967)) (node (lf 7852679219) (lf 9002956954059747770404) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 12416606373) (lf 1080963973643829302) (lf 12416606373) (lf 12416606373)) (node (lf 1794139) (lf 6051162634893771505672) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 8707908139066776682552) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715094446217) (lf 138548129792016) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622839) (lf 860288693024784392) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 9002956938666584981512) (lf 1892547) (lf 1892547)) (lf 2056439))) (node (node (node (lf 2483200005) (lf 3326247) (lf 2483200005) (lf 2483200005)) (node (lf 6509830161) (lf 9150404801462079504412) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504854519879) (lf 945846088077295652) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 139104396091621) (lf 972878684514353172) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 702640716170477700) (lf 3490135) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 10994736881380117200906) (lf 14630469704) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618231379) (lf 945864786217418822) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329415253) (lf 972886382303821862) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981044251920580612) (lf 10940022812) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443220133) (lf 1080969471202066496) (lf 16443220133) (lf 16443220133)) (node (lf 6241869909) (lf 8707529810309797806088) (lf 6241869909) (lf 6241869909)) (node (lf 8255135803) (lf 1044938474623041596) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 702645109585575960) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 1098983321566609416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 972858892767887372) (lf 7852564517) (lf 7852564517)) (lf 8657969249))) (node (node (node (lf 11208302727) (lf 3359031) (lf 11208302727) (lf 11208302727)) (node (lf 1351843) (lf 1134992876326518812) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 1062940778773078054) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 9002956945263654748180) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 3309923) (lf 13892706443) (lf 13892706443)) (node (lf 11142328850567594852366) (lf 16912449620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 1062960575552520266) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 846774592655032370) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691175955) (lf 16644333688) (lf 3691175955) (lf 3691175955)) (node (lf 65424633258023) (lf 138546787287112) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 7453286321284087955464) (lf 794719) (lf 794719)) (node (lf 68727329235005) (lf 118760812544074) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 131951596797976) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 909804096918732812) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 801717705660317708) (lf 16040927463) (lf 16040927463)) (lf 3195139))) (node (node (node (lf 9740205143287027277830) (lf 3440961) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 138550143057966) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478159274122) (lf 118759201955890) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 7305739405685070168100) (lf 16175194349) (lf 16175194349))) (node (node (lf 88520417976457) (lf 3178869) (lf 88520417976457) (lf 88520417976457)) (node (lf 16174817425) (lf 837765193840148526) (lf 16174817425) (lf 16174817425)) (node (lf 135804116066455) (lf 129756868476991) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 891813887463702584) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 18143619751945) (lf 9297843639466133225488) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515577) (lf 105012756471820) (lf 1515577) (lf 1515577)) (node (lf 141302345441441) (lf 972880882732335112) (lf 141302345441441) (lf 141302345441441)) (node (lf 1153060609606975676) (lf 129756868477020) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 846764701413228692) (lf 8265006119719660945432) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 16980123837) (lf 860280997248581652) (lf 16980123837) (lf 16980123837)) (node (lf 13282160193960349040712) (lf 891789698207891468) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408145))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 155653) (lf 155653)) (node (lf 270351) (lf 1080947480969412632) (lf 270351) (lf 270351)) (node (lf 532543) (lf 828743701672427540) (lf 532543) (lf 532543)) (node (lf 16712016103) (lf 909804096717406220) (lf 16712016103) (lf 16712016103))) (node (node (lf 10268844169) (lf 3178821) (lf 10268844169) (lf 10268844169)) (node (lf 12282290311) (lf 12214501430) (lf 12282290311) (lf 12282290311)) (node (lf 7315480589) (lf 1062954527366152242) (lf 7315480589) (lf 7315480589)) (node (lf 16175177961) (lf 9002839860469435924516) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187981) (lf 3342709) (lf 1187981) (lf 1187981)) (node (lf 11289668611578869858322) (lf 1008901980485648430) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9076798001593970114710) (lf 127550328922204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 8707773031077955321912) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330320810210796666888) (lf 9297861653864642740240) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1405158271937331224) (lf 127556167467103) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 876647) (lf 7453376393276635529224) (lf 876647) (lf 876647)) (node (lf 1056887) (lf 1062977062656868444) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335443) (lf 3522847) (lf 1335443) (lf 1335443)) (node (lf 1564815) (lf 138548935098396) (lf 1564815) (lf 1564815)) (node (lf 12953559201) (lf 1098983322371915796) (lf 12953559201) (lf 12953559201)) (node (lf 16846250187) (lf 972867689397911572) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624500363) (lf 3490127) (lf 13624500363) (lf 13624500363)) (node (lf 15637717129) (lf 113262583201856) (lf 15637717129) (lf 15637717129)) (node (lf 8781650092016033906830) (lf 1098983324787834936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 1044925280483508260) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 16443220147) (lf 864793388674187322) (lf 16443220147) (lf 16443220147)) (node (lf 138003407855771) (lf 972854494452875272) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360920) (lf 8707755018878469062716) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 119309428007049) (lf 9297996761853464100880) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515673) (lf 909801897895477256) (lf 1515673) (lf 1515673)) (node (lf 1990819) (lf 1044909887320719368) (lf 1990819) (lf 1990819)) (lf 1958111))) (node (node (node (lf 10000375941) (lf 3309867) (lf 10000375941) (lf 10000375941)) (node (lf 15100813469) (lf 8265006121918684200988) (lf 15100813469) (lf 15100813469)) (node (lf 127008023109831) (lf 1044940127917113380) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554371817700) (lf 8707709960891962720276) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 837765199679471754) (lf 13825114190) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12470512453668972421138) (lf 1044943972181205062) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 13724918087124272316500) (lf 1062968270456193062) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537312403) (lf 12886237248) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675520901268) (lf 8855446067257749012544) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 68725718605853) (lf 972867688592605192) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 945864779573641286) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 9297861658262689251352) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 860278797688422412) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906676901) (lf 6936714439023520940044) (lf 15906676901) (lf 15906676901)) (lf 17249050849))) (node (node (node (lf 13355901063) (lf 3277113) (lf 13355901063) (lf 13355901063)) (node (lf 160531180961796) (lf 9150666010240467468316) (lf 160531180961796) (lf 160531180961796)) (node (lf 5302214667) (lf 945860936517435434) (lf 5302214667) (lf 5302214667)) (node (lf 16040714415) (lf 1062930883168403476) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (node (lf 11745419407) (lf 131956025983066) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 115461539463250) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 118759201931314) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282175639) (lf 102265520816186) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 1117024657037197384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 9002812823478508863496) (lf 1827035) (lf 1827035)) (node (lf 114852565098911132447113276) (lf 8707908148962381332554) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736280084) (lf 783709902878392344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1423172670715281436) (lf 105012756447244) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16040911015) (lf 7453313345080875483148) (lf 16040911015) (lf 16040911015)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 1106053) (lf 1106053)) (node (lf 778255) (lf 9150593950447406153752) (lf 778255) (lf 778255)) (node (lf 1581247) (lf 909832138022010900) (lf 1581247) (lf 1581247)) (node (lf 1117024664621465828) (lf 945832893736435724) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033287691) (lf 3342661) (lf 5033287691) (lf 5033287691)) (node (lf 11208532105) (lf 136351656640566) (lf 11208532105) (lf 11208532105)) (node (lf 7315628045) (lf 909832140437930040) (lf 7315628045) (lf 7315628045)) (node (lf 1974509) (lf 972886382169604132) (lf 1974509) (lf 1974509))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 837769591886659638) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930329) (lf 134148203995228) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775554745) (lf 118759604584504) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101715094462613) (lf 105562780467216) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 860268901815189512) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 9002902895471056437256) (lf 1892581) (lf 1892581)) (lf 974959))) (node (node (node (lf 872488965) (lf 3260709) (lf 872488965) (lf 872488965)) (node (lf 2214830097) (lf 9297942725255005323292) (lf 2214830097) (lf 2214830097)) (node (lf 1663171) (lf 860288694903832612) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 7305658332095684329492) (lf 1941613) (lf 1941613))) (node (node (lf 1140957195) (lf 3277139) (lf 1140957195) (lf 1140957195)) (node (lf 1044936279761125512) (lf 123158187999296) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16107962574) (lf 945860937725395004) (lf 16107962574) (lf 16107962574)) (node (lf 16577880243) (lf 9003056033251550101540) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496403) (lf 3506559) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685090981) (lf 105558754000960) (lf 12685090981) (lf 12685090981)) (node (lf 1126021967331868826) (lf 6051198663690790535176) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445854497302006923448) (lf 8707773033276978577468) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7969822186296669536392) (lf 1008885487811330064) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711688377) (lf 118756383383560) (lf 16711688377) (lf 16711688377)) (node (lf 7852597349) (lf 9003056017858387312648) (lf 7852597349) (lf 7852597349)) (lf 8658067577))) (node (node (node (lf 1105927) (lf 3457327) (lf 1105927) (lf 1105927)) (node (lf 15100813457) (lf 981870486714122268) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575865442498) (lf 1062939679261450276) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 8707754996888236507156) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3473761) (lf 5301739535) (lf 5301739535)) (node (lf 8633913991695749628042) (lf 136353267253326) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 945866978798223434) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980549875) (lf 828755796099006506) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312389) (lf 1335380) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 113255335444552) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 7305676339897124077576) (lf 8389402717) (lf 8389402717)) (node (lf 16846119099) (lf 1044943972181180486) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 105563317338136) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109979) (lf 801717705861644300) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449944167) (lf 8707601870102859120652) (lf 7449944167) (lf 7449944167)) (lf 17249018049))) (node (node (node (lf 13745036271623) (lf 3506491) (lf 13745036271623) (lf 13745036271623)) (node (lf 1315106069256880132) (lf 11677532206) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129207314800843) (lf 1044940128319766570) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186217) (lf 9003074038853966594068) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224988445433233416) (lf 3375473) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1581231) (lf 136354475212896) (lf 1581231) (lf 1581231)) (node (lf 135804250415315) (lf 1062964973599031378) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 9003074055346641010738) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 123156241842248) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418983) (lf 1008926169741606996) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922204) (lf 972878683709046792) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139105067180221) (lf 1044950569250947154) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186381) (lf 819738699897421848) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559227) (lf 1062926485121654796) (lf 12953559227) (lf 12953559227)) (node (lf 9076870068535266164902) (lf 8707691942095406694412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227913)))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 1319055) (lf 10469572636) (lf 1319055) (lf 1319055)) (node (lf 1581121) (lf 118760074805268) (lf 1581121) (lf 1581121)) (node (lf 8255266859) (lf 1062968268711362572) (lf 8255266859) (lf 8255266859))) (node (node (lf 9597722763) (lf 3342663) (lf 9597722763) (lf 9597722763)) (node (lf 1908903) (lf 113262180548666) (lf 1908903) (lf 1908903)) (node (lf 12322920488879339913230) (lf 118759604609080) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2105585) (lf 8707773020082839044132) (lf 2105585) (lf 2105585))) (node (node (lf 5570453523) (lf 3187075) (lf 5570453523) (lf 5570453523)) (node (lf 16308986035) (lf 9298023804341949300790) (lf 16308986035) (lf 16308986035)) (node (lf 136354006220952) (lf 1099008064269221996) (lf 136354006220952) (lf 136354006220952)) (node (lf 141303956283609) (lf 1044936275599786040) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 88520954912905) (lf 117657408552976) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526455) (lf 747672311309844488) (lf 12953526455) (lf 12953526455)) (node (lf 1876131) (lf 8707773004689676255240) (lf 1876131) (lf 1876131)) (lf 2105591))) (node (node (node (lf 1409392645) (lf 3211559) (lf 1409392645) (lf 1409392645)) (node (lf 4362346521) (lf 819740899725983772) (lf 4362346521) (lf 4362346521)) (node (lf 1459221260487163908) (lf 909832139095752740) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 8389533805) (lf 9002758786880050085908) (lf 8389533805) (lf 8389533805))) (node (node (lf 86321394720907) (lf 3408215) (lf 86321394720907) (lf 86321394720907)) (node (lf 10994520702000933650442) (lf 13825065032) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131956429406352) (lf 1062954528037240892) (lf 131956429406352) (lf 131956429406352)) (node (lf 9224480056519836713138) (lf 7305757421183091310630) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182728842672787832836) (lf 10939990040) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16443187365) (lf 1116998268757803072) (lf 16443187365) (lf 16443187365)) (node (lf 6510321755) (lf 972858892499451912) (lf 6510321755) (lf 6510321755)) (node (lf 8389615723) (lf 1044953873423073340) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959660571) (lf 6715317487938654404632) (lf 3959660571) (lf 3959660571)) (node (lf 67624059232299) (lf 1044909887320743944) (lf 67624059232299) (lf 67624059232299)) (node (lf 893029) (lf 6936642381429482881036) (lf 893029) (lf 893029)) (lf 8658034801))) (node (node (node (lf 4765048839) (lf 3227955) (lf 4765048839) (lf 4765048839)) (node (lf 319523) (lf 1008892084881096732) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 91265841201190) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 945837291782946836) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 3162467) (lf 9731956871) (lf 9731956871)) (node (lf 61026049810447) (lf 15033172052) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132995624981) (lf 111057050501194) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549861) (lf 6936804531906789441586) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910023) (lf 15033720928) (lf 1677910023) (lf 1677910023)) (node (lf 31339772698647) (lf 119852807913544) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820701) (lf 8707628889501600137224) (lf 6241820701) (lf 6241820701)) (node (lf 70926889492541) (lf 9003056051943247773766) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537051025421) (lf 117657945423896) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 891817738975625228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449927751) (lf 8707610877302113878028) (lf 7449927751) (lf 7449927751)) (lf 9482761497348356702400))) (node (node (node (lf 9739988966106397196292) (lf 3350935) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 123156980039726) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 891817741525762098) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723048) (lf 801730899799851044) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956877) (lf 3482023) (lf 9731956877) (lf 9731956877)) (node (lf 1581201) (lf 138555109113976) (lf 1581201) (lf 1581201)) (node (lf 135804250415255) (lf 14496292956) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 8707709980683172020280) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 7084234350616960499728) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 8855446081551400173658) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337444088922144) (lf 9002839845076273135624) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139104664527037) (lf 9003056058540317540434) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386137229) (lf 9150422813661565763608) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091067) (lf 1098955282677751820) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642341) (lf 8560136003903971360780) (lf 66528037642341) (lf 66528037642341)) (lf 3244301)))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 1564827) (lf 119857237147676) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 1044940126843371540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726091) (lf 1098955282677727244) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3359055) (lf 11476787339) (lf 11476787339)) (node (lf 1351817) (lf 131953878499386) (lf 1351817) (lf 1351817)) (node (lf 16040714439) (lf 1044940129259290680) (lf 16040714439) (lf 16040714439)) (node (lf 7986896947) (lf 118758262407204) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 12416606357) (lf 1116992771199664182) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357961242) (lf 6789032397843495747592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641107641) (lf 9003074058645175894072) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 119307280490633) (lf 7084369458605781860368) (lf 119307280490633) (lf 119307280490633)) (node (lf 136901614297241) (lf 860290892048072712) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892515) (lf 118756383358984) (lf 1892515) (lf 1892515)) (lf 2056431))) (node (node (node (lf 172037) (lf 3162411) (lf 172037) (lf 172037)) (node (lf 6510092321) (lf 837755298235498524) (lf 6510092321) (lf 6510092321)) (node (lf 12027664488512367419398) (lf 118760074936356) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1135039063399416036) (lf 828743701471100948) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79174300680324) (lf 3539287) (lf 79174300680324) (lf 79174300680324)) (node (lf 102816082649227) (lf 15033172040) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972429395) (lf 945864779774967878) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727597867109) (lf 891803991859052582) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981046450943836164) (lf 11677319203) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443220117) (lf 1116998268757901376) (lf 16443220117) (lf 16443220117)) (node (lf 68725718605909) (lf 9002677715489687502856) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 1062952873400959036) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 702645110390882328) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 860268902083624972) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827429) (lf 8707529812508821061644) (lf 827429) (lf 827429)) (lf 8657969217))) (node (node (node (lf 13355786375) (lf 3424567) (lf 13355786375) (lf 13355786375)) (node (lf 1368227) (lf 8265123215508996046876) (lf 1368227) (lf 1368227)) (node (lf 7047028745) (lf 860285396771553322) (lf 7047028745) (lf 7047028745)) (node (lf 16040943823) (lf 118757188665364) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 3342691) (lf 11745222791) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 123159664394326) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852499029) (lf 1062960569982378058) (lf 7852499029) (lf 7852499029)) (node (lf 8121147447) (lf 8560136024794692288562) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838659603) (lf 16912769148) (lf 5838659603) (lf 5838659603)) (node (lf 65424633258007) (lf 1008923970718318664) (lf 65424633258007) (lf 65424633258007)) (node (lf 778331) (lf 7748434226463977652232) (lf 778331) (lf 778331)) (node (lf 68726792364093) (lf 1044953874362597450) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 136349643374616) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 945860934504169484) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 8707664920497642422284) (lf 16577798375) (lf 16577798375)) (lf 3219847))) (node (node (node (lf 9740205143287027277828) (lf 3473729) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 10847144912192639614982) (lf 102266795671606) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 761931) (lf 105015306584114) (lf 761931) (lf 761931)) (node (lf 16175194349) (lf 972878685588095012) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 3195253) (lf 9731940489) (lf 9731940489)) (node (lf 131954281660560) (lf 864786790799114286) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571270) (lf 129756869156972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621024313) (lf 8560181064089500958776) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 31338296188949) (lf 6715317483540607893520) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953558553) (lf 105013293342740) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564909216) (lf 846751502910849032) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1153060609606910140) (lf 134154915053660) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 846764701413228684) (lf 9150449835259330035736) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139101174472861) (lf 765693306889125908) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282196222757368004680) (lf 8560181039900245147660) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3440913))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 155655) (lf 155655)) (node (lf 778273) (lf 1116976278525247512) (lf 778273) (lf 778273)) (node (lf 516155) (lf 860290892853379092) (lf 516155) (lf 516155)) (node (lf 16175145189) (lf 8560199054298754662412) (lf 16175145189) (lf 16175145189))) (node (node (lf 684626317392527492) (lf 3195205) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15503646887) (lf 117659958689846) (lf 15503646887) (lf 15503646887)) (node (lf 893021) (lf 860290895269298232) (lf 893021) (lf 893021)) (node (lf 16175177961) (lf 846766896073637924) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (node (lf 11289920815357227327522) (lf 1080959575597318190) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 136904298930391) (lf 129755190755420) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872528070710125199416) (lf 972892980581646392) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428900450345598996) (lf 95667175669776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1405189058732695606) (lf 134153237332063) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 942183) (lf 972886380290555912) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 1099005860212703324) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 8191210140627507527822) (lf 6715398554930970476572) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 17248559293) (lf 860280998322323492) (lf 17248559293) (lf 17248559293)) (node (lf 16846250155) (lf 738671708923527188) (lf 16846250155) (lf 16846250155))) (node (node (lf 7453250302387237781643) (lf 3539279) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515657) (lf 12885590080) (lf 1515657) (lf 1515657)) (node (lf 16175079631) (lf 891817742196850748) (lf 16175079631) (lf 16175079631)) (node (lf 16443662547) (lf 1062939679261425700) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 3408255) (lf 14161436819) (lf 14161436819)) (node (lf 12013838485) (lf 1116994970223018042) (lf 12013838485) (lf 12013838485)) (node (lf 138003407790235) (lf 630578720796672008) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 9002902924058358759484) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6789122479188201341064) (lf 8265006115321614434320) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2039993) (lf 945860934235734024) (lf 2039993) (lf 2039993)) (node (lf 8929278100447367282850) (lf 1062924286098636808) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1958079))) (node (node (node (lf 11074117765) (lf 3326251) (lf 11074117765) (lf 11074117765)) (node (lf 10805780625) (lf 9150449837458353291292) (lf 10805780625) (lf 10805780625)) (node (lf 118211393151111) (lf 1044925280483532836) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554573168868) (lf 9002857866071852417044) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1140973579) (lf 3375457) (lf 1140973579) (lf 1140973579)) (node (lf 1053944579064422562) (lf 117661569302606) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410953375891) (lf 1062958376529264710) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936101522781798484) (lf 1062940778773053478) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86321931657349) (lf 1335368) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098979476094877844) (lf 9150593972437638709312) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 6510321749) (lf 8560027915313891016712) (lf 6510321749) (lf 6510321749)) (node (lf 16846315707) (lf 118760544108614) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 95667712540696) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 747674510333100044) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443547813) (lf 7453223273088327909388) (lf 16443547813) (lf 16443547813)) (lf 17249050817))) (node (node (node (lf 13356032135) (lf 3359035) (lf 13356032135) (lf 13356032135)) (node (lf 160535408844834) (lf 100067235512366) (lf 160535408844834) (lf 160535408844834)) (node (lf 7181393995) (lf 118760074985514) (lf 7181393995) (lf 7181393995)) (node (lf 8855513644349823500462) (lf 1098959680724238356) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9346855575561) (lf 3244397) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672278) (lf 115455097012306) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 1062968271261499442) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429659287) (lf 963872585778118714) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730988573316399126) (lf 1008919572671791182) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827031) (lf 6936804508817045258248) (lf 1827031) (lf 1827031)) (node (lf 114852675792886373586534460) (lf 118761349414994) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 8264925054926368129048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1423205656265465914) (lf 76972190040076) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16577781959) (lf 972878683977482252) (lf 16577781959) (lf 16577781959)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 1138821) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 100066027552796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 909808494965243924) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 9002956940865608237068) (lf 1925227) (lf 1925227))) (node (node (lf 2885902347) (lf 3162439) (lf 2885902347) (lf 2885902347)) (node (lf 15637733541) (lf 138550679928886) (lf 15637733541) (lf 15637733541)) (node (lf 1695823) (lf 909828286174543928) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 8560181053094384680996) (lf 17248952553) (lf 17248952553))) (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 9150422830154240180278) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007638) (lf 1062977068226936936) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775456473) (lf 1044953873154637880) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119307280507029) (lf 9664266256) (lf 119307280507029) (lf 119307280507029)) (node (lf 1515703) (lf 666607518017028104) (lf 1515703) (lf 1515703)) (node (lf 1925349) (lf 972888579313844232) (lf 1925349) (lf 1925349)) (lf 909407))) (node (node (node (lf 1409359877) (lf 3309861) (lf 1409359877) (lf 1409359877)) (node (lf 4362346525) (lf 6863008536317934354460) (lf 4362346525) (lf 4362346525)) (node (lf 1728707) (lf 860290893927120932) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 7453232284685629177876) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 15944059559941) (lf 3293523) (lf 15944059559941) (lf 15944059559941)) (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (node (lf 15034073232) (lf 118760075132988) (lf 15034073232) (lf 15034073232)) (node (lf 16846315731) (lf 9003074047650059616292) (lf 16846315731) (lf 16846315731))) (node (node (lf 46730922074131) (lf 3539327) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685090965) (lf 981890277923422272) (lf 12685090965) (lf 12685090965)) (node (lf 1126021967331803290) (lf 6936642379230459625480) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445854496202495295672) (lf 972892980850081852) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7969822190145161576584) (lf 8265123208911926280208) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136902151184537) (lf 105012488011784) (lf 136902151184537) (lf 136902151184537)) (node (lf 860261) (lf 9003074032256896827400) (lf 860261) (lf 860261)) (lf 8658067569))) (node (node (node (lf 1006706695) (lf 3506479) (lf 1006706695) (lf 1006706695)) (node (lf 15101075617) (lf 1008892084880998428) (lf 15101075617) (lf 15101075617)) (node (lf 963883583311200390) (lf 1098983323445657636) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 909808494763917332) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239499) (lf 3490145) (lf 3154239499) (lf 3154239499)) (node (lf 1433647) (lf 138552290541646) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 118760813355082) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028069) (lf 8560181056392919564330) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 702645114753925252) (lf 1597524) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772796967) (lf 963883575726948424) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 7453250292487068925960) (lf 6510321693) (lf 6510321693)) (node (lf 9298289549712696230074) (lf 1062958370959097926) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 10201137176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260044443) (lf 860288693293219852) (lf 138001260044443) (lf 138001260044443)) (node (lf 7986815079) (lf 6936723446222775697420) (lf 7986815079) (lf 7986815079)) (lf 17248952545))) (node (node (node (lf 40133315338247) (lf 3522875) (lf 40133315338247) (lf 40133315338247)) (node (lf 1351813) (lf 113261375242286) (lf 1351813) (lf 1351813)) (node (lf 120410416439435) (lf 1062942977796333610) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 6936723459416915230756) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784716) (lf 3408241) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1433745) (lf 138553498501216) (lf 1433745) (lf 1433745)) (node (lf 119311441748119) (lf 1062964968028889170) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 972880885953560632) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 5756068777307456864272) (lf 14429642887) (lf 14429642887)) (node (lf 135801968320663) (lf 1135026961187029076) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348640) (lf 828737104401334280) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 141304224719085) (lf 1062964968028864594) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223348365) (lf 8264961083723387158552) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187741) (lf 1062954524816015372) (lf 106115557187741) (lf 106115557187741)) (node (lf 1908841) (lf 7453331359479384997900) (lf 1908841) (lf 1908841)) (lf 3293449)))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1138823) (lf 1138823)) (node (lf 1564833) (lf 113260167282716) (lf 1564833) (lf 1564833)) (node (lf 35738222010401) (lf 118757188689940) (lf 35738222010401) (lf 35738222010401)) (node (lf 7181262891) (lf 1098997065730392076) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 3162443) (lf 10403029131) (lf 10403029131)) (node (lf 12416508041) (lf 12482936890) (lf 12416508041) (lf 12416508041)) (node (lf 13893198023) (lf 122610043519032) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 972892979239469092) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 100061195862070) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1117015867454570648) (lf 1099008059235991647) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 141303956283577) (lf 1062950674377703480) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101715631349909) (lf 123154966773776) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288719513) (lf 860280996443275272) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925351) (lf 9002920909869565952008) (lf 1925351) (lf 1925351)) (lf 2105583))) (node (node (node (lf 2483134469) (lf 3260711) (lf 2483134469) (lf 2483134469)) (node (lf 6509830169) (lf 8264961085922410414108) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 909817291058266148) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 8707664924895688933396) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321394720901) (lf 3424599) (lf 86321394720901) (lf 86321394720901)) (node (lf 10994736881380318601250) (lf 688200) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16107962512) (lf 1062952873400983612) (lf 16107962512) (lf 16107962512)) (node (lf 2007157) (lf 846767995585265702) (lf 2007157) (lf 2007157))) (node (node (lf 83418980732527781374738436) (lf 13087473688) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16443187349) (lf 1135012667535720512) (lf 16443187349) (lf 16443187349)) (node (lf 68725987057755) (lf 666607517815701512) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 1062968271932588092) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 6862891440528599253016) (lf 6107144219) (lf 6107144219)) (node (lf 32439015923739) (lf 1062954524547579912) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693605) (lf 7453151215494289850380) (lf 7315693605) (lf 7315693605)) (lf 8658034785))) (node (node (node (lf 9597689991) (lf 3277107) (lf 9597689991) (lf 9597689991)) (node (lf 352291) (lf 1080949679992766492) (lf 352291) (lf 352291)) (node (lf 7047028807) (lf 1044926379995160614) (lf 7047028807) (lf 7047028807)) (node (lf 16175194343) (lf 8560235087493820203028) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 3195235) (lf 13892722831) (lf 13892722831)) (node (lf 11142112669538808283150) (lf 16107044948) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852433491) (lf 1044946177043005514) (lf 7852433491) (lf 7852433491)) (node (lf 1135043461982863588) (lf 972878686527619122) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691192343) (lf 15033983072) (lf 3691192343) (lf 3691192343)) (node (lf 65424767508503) (lf 123151745450056) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725718556701) (lf 6936777487219280986120) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 9003074066341757288518) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18143888187405) (lf 119856968712216) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150619963546) (lf 891789698409218060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986798631) (lf 7305676342096147333132) (lf 7986798631) (lf 7986798631)) (lf 3162371))) (node (node (node (lf 9740205138888510980100) (lf 3375425) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239724199943) (lf 131953073193006) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053955576127045770) (lf 909832140035276850) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200706664) (lf 8707664933691781955620) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956873) (lf 3506545) (lf 9731956873) (lf 9731956873)) (node (lf 1974465) (lf 7084369475098456277038) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 127557845901416) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393785) (lf 9002857885863061717048) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13745439023113) (lf 8264825971336519286800) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 9150666047623862812768) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821465) (lf 7305757404690416893960) (lf 17248821465) (lf 17248821465)) (node (lf 1153060609606975724) (lf 9003074072938827055186) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6936696433977169445004) (lf 9297996766251510611992) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021021) (lf 860277698713649172) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642313) (lf 8707709956493916209164) (lf 66528037642313) (lf 66528037642313)) (lf 3293453)))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 1204363) (lf 1204363)) (node (lf 1826971) (lf 123155772080156) (lf 1826971) (lf 1826971)) (node (lf 11806492703664705601568) (lf 1044916484390510612) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726059) (lf 8707908114877520871436) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3408207) (lf 13624270987) (lf 13624270987)) (node (lf 1908901) (lf 136351925076026) (lf 1908901) (lf 1908901)) (node (lf 13893165199) (lf 1044936275599810616) (lf 13893165199) (lf 13893165199)) (node (lf 8255332403) (lf 1044953871812460580) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 16443187379) (lf 963870381587464246) (lf 16443187379) (lf 16443187379)) (node (lf 104576584825608357357895706) (lf 6936606350433440595976) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185305) (lf 972886383780216892) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 119309428007061) (lf 9150404794865009737744) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581241) (lf 891817738707189768) (lf 1581241) (lf 1581241)) (node (lf 1990891) (lf 1044953869933412360) (lf 1990891) (lf 1990891)) (lf 2056383))) (node (node (node (lf 303109) (lf 3195179) (lf 303109) (lf 303109)) (node (lf 10805813401) (lf 864776895194464284) (lf 10805813401) (lf 10805813401)) (node (lf 12027736546106405347334) (lf 118758262431780) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1135039063399416036) (lf 8707691946493453205524) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771571798154) (lf 3391835) (lf 85771571798154) (lf 85771571798154)) (node (lf 129205167055019) (lf 16107044936) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470404365078758055954) (lf 118760544133190) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 68727597867093) (lf 8707755006783841157158) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046451145187332) (lf 11678277678) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16443023509) (lf 1135012667535818816) (lf 16443023509) (lf 16443023509)) (node (lf 51133398294557) (lf 6789140484234552836104) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 1098981670956793916) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 8264843990133075312664) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648939) (lf 666609717040283660) (lf 103916399648939) (lf 103916399648939)) (node (lf 15906709733) (lf 9002677717688710758412) (lf 15906709733) (lf 15906709733)) (lf 8657838145))) (node (node (node (lf 11208351879) (lf 3506487) (lf 11208351879) (lf 11208351879)) (node (lf 1400995) (lf 9298140883638609985564) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 860288695306485802) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1062968269248233492) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 3178857) (lf 13892706439) (lf 13892706439)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (node (lf 6241820693) (lf 1098989372571549770) (lf 6241820693) (lf 6241820693)) (node (lf 7986667575) (lf 8560181060790966075442) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 837769597188259894) (lf 5838921751) (lf 5838921751)) (node (lf 65424633159703) (lf 1008926169741606984) (lf 65424633159703) (lf 65424633159703)) (node (lf 778327) (lf 801715506637062152) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419804) (lf 1062968272872112202) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 138548666662936) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 945832893937762316) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 9002812825677532119052) (lf 15638257863) (lf 15638257863)) (lf 3260675))) (node (node (node (lf 84122371432583) (lf 3506497) (lf 84122371432583) (lf 84122371432583)) (node (lf 12282355879) (lf 105565330604086) (lf 12282355879) (lf 12282355879)) (node (lf 893003) (lf 97862910967858) (lf 893003) (lf 893003)) (node (lf 16175194345) (lf 828752497564123172) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 3228021) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 864786791604420654) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 129756868477023) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259515496) (lf 8707755016679445807160) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 31337759285257) (lf 6862891436130552741904) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023607) (lf 105014367084580) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 8560136001704948105224) (lf 843877) (lf 843877)) (node (lf 1139548161054703804) (lf 1062977069904658536) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 846763051944411276) (lf 9298023787849274884120) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091037) (lf 860285395295158292) (lf 16980091037) (lf 16980091037)) (node (lf 13282196226605860044872) (lf 8707754992490189996044) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3457297))))))
set_option maxRecDepth 524288 in
private def p32917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c2848c4d709c6394a847c7410ef5133621784cc9c63135c2718e30a11b06d40f2508b8396034c11350898f6e152c69790878462234c0f2881b9106206a842c23d20e114760dd873b09761472841c247034d42063a183d28aeb156c2ba507f8cae19542d3507d882205941b8507b8ab61edc2b886ff20f3232c485c90d121534be2ad82310a9615c268ccd2f20f2077c0f08d18a0f334dc0ed8d269a5f34bc68f81dd1af93dc673384d91ee141de3ca879b0eed41d601e813b20e740f421a44cd8d661332761d06d144538d671a84d91d85133609384cca0e3156c3df85711ff6107a837c42d0c52169a836cab107ba2a7a835c0451f910f5620783d4a0d3084410c81a6908f184c045858b0572237443a8846a0cf417411f821903f5419608e84cea0c70c5c01482bd03920f5a830c5650ace132282fc5e90bca1ea2184c2590611417611f81a694b3296459383dd1679416e217811d0999389e3a183d49c47416c71184d31c4d416e26f84d91d3108063e18200a0b31f1c2145057885e133282ac8e30fdf23143f75053848e06ba828c42b0bbe11427dcc40d04920fec21448499f7221223f3c0cb05b9175e2eb869d06b6162c13e87e711b90f5e20783d6a09f103c3a183d6a09b07040fe504b8c52029416550498b5e17f2823c6630cbe169a7a4c45d08b23d22704ce09208e11fc70d504788fa3822822c45d0b5e10d2704ce09090e3812821c79b0f261cb2820c7af0ec140fe12b80910575222e462888a9013084410c81ae8d23231440446818d221a043d4503d911a202e43a880aa077366426b8da8a073121c2448d2a8e9f165c2cc874ea06f163c2c8874ea06b10343e9824f085140ce3e3877ca063193c20580cb05b540be3d9841c8ae7156c3dd8572a05b18d42fd502b80623e52814d0110f821ea2813c0910571214e48a8852836318d457741ad835a084c0d8436388120d8a3f5c7eb110d3fe62028ff888ab10ac03080e108a9409604d8474a047070c0df8474a043159c3238029037a089a80fc925109140762ad857303c6406e4648815923a205280cc249202f059c0d750158f76156c32684950cea404e7dc889ca0231cfc39e85a68187188433340bf817e003c061500f813611da806c62508ee11cc01087450b4d402e10480eea01306dc28f50078c9e19d2802c09b08f1400e2df861d0c813fee43f88cf91a2233a7fcc23d08413fde0228fbf00513fc639d81bb07753f86207874b040319543d441ff83fe08441004f0f89c6044409e426b8b6209aa786c5d900aa1102780cf951df301dc759c8290fd7245c3f547d98fb23c3c2df8ff29cfb01046b6c0ff01751f8608280bc8fb31f846b680330fb239f2397c68d09611cae39787950e55223e3e187768fb33fdc7898eb30fc235b422e8ef9110a1f6444785930b1e3fc277cc5a91fc210d276bcfb711091f863f08eb38fca026c73ecf0108fa3c32403c5930b1a1142270c75709c21b1a133c25304cd09b6129803704d91f863f080410fcb379c2448f0c8fc33fec41787e5111620b43f08807053a39f401f8eb31fee3c4c2d485950b261634014810b1dae38ec27184350276115c0ba8ef9010e114407f84971bce12047804ed7821620bc3f2888b104e1f644548ff71e2616a408d811d1dae3c1c34d84d7098210d42728ff89ff70a747fd4fff808240027fcc5930b1a115c2298ef89d673acc02c8057001a324c64b8039007a379c71d80fd1fcb02e40f481ef044d239e48388e69d673ffc7598fe481f707cc07d80b89d67016c75982551ff13ffe00c804d00ba3ffc77c500181fa02f27ffc82f0fca222c41387d9111e17447fb8f130b52164c2c88457088210d427284d7099a3c1a7fec7590d8d3fee73e803f04a63fe62d4826a9fef170c7f9cff31e213fd644587e5105e3e527f9c4871e193fc623b848f092e3be42e88fef80a610fa7f6c47f1e013fae3f089010d8d3fa6378817106e93f8e04b8fe29fcf209c7ca4fe5853a39f2134c03904ae16f41344fe3802e003c04a80ff1fbe021a7f0c4dd1e193f7e0ca818b044d3f7626d811302793f6e2dd826c9fb308c41078571103a24944634fd7905a3f5647588069fa71c2438987a89fa3056436d81891f9f1c147e6c81111a224427e5c7410a593f2604c80b89f8f18347e2c70f0e3e1ea27e1c42d0c52029423b4fc18e960f4a7dfc119022e089a7dec853122a23ea3c0c5690cca12923bfc77f0f261e0241dc1650722069a3f3c7e71075224e46288929f771e4433a89231f7324944764897922a225a7dbc7d9111d3ed6447891511bd20f648a883c9133224444c4fb382ce089a456c7e111593ec600088e18ba210fa3eec7dd11c1215e3f0885691231f744484835922e20d241fc835122e20fa42ac7b50e0120ce48a88329083215448388409f5f23343ffc8f50ffd191e0b5816f0051190e323858f0c853eb60b6816900513eae0b1816100513ea63a081c30a593e9e06580f09f4b219c4928918883f101420f42e984ba0ba41624fa3842608640fe4fa1891212047814f9f837e070c23c4f9d8902122c7824f9b84ba00742cd82889f33085410d81fc9f2f3e5c6fb84891e793e5e24584871be5361e22b845d1b0d3e5612982689f271e643c981c107a93e4602f8063044d3e3e7c78e1509123dea7c7c48b090e38427c6c23d0839) (ReplayFast.packedGroup 6 0xc2442b87de877b06d41de515b837a06fc01443bd87c20ef28acc1570311455e0e181fca2ab1a9c82d51538ffe207a8a8d0130925227e45f889ea29f23b4339514d875640d2827c1c1209d452e11d8574a2931e543cd877ca28f1f143a1877ca28b1ba43d4514388c245063298492a27f1d1c1ea86ad8d5a1ea216dc65305b544f62fe913b8fba20a289cc74b07ad44de3a0877c9fcf1f5c7f351358196193c81650eb87c643aa899d0b701dd44c606580eea0e30f8c83843bd8e720ef2897c61f058d3ece2b38fb2a25b1ecc20f87632257240443c5129828e05040145127916e13a2892c509202d448e03980f0a17f42fc3395121847601cc88fc575214e062288ec64f21eb1ef487a511b901e1ff288cc20921ed445e418888ca22b01cc07991139f5e15d2888d01f0ff1443e11081a6a21b1cec230851ea217092c2be51099f5a0dda883c0d1092941c6117855120e144163a68530a20710e4880c6df02be13a287fc16506e943f6066849508b619d287dc0cb21ed43e602280baa1ef107c86c80eea1eb437c879d0c10ce5438e31a87af0ab206dc39b84610ec6438c28f49218ec6206e40d8920a1e306ec39d83bca1df05941bb500ba016079a876c159031143ae3d9841ea1d3070c29750e78c9a124a872c5eb08a5438e43a891ea1c3407c16d48c38266079233bc813118519c633b87870ce1437e11790dd8f7a107a86dc7630f1619ca86cc80110fd435e11e87bf21ab107c869c87f21a3233c2ba50cf8f7e107a866c0170595432e3ff80f0a19323cc33a50c781360302862c1e7203615c2861c7410a5d430644088f8a17f42ec2ba4811902221fa85ec5712177233c47b50b9a04e03c285bc89d0ff142d632982dca16703c48138674915b22b444450b1844206ba857c5710ec6428e48088c8a11715cc831cfaf01e1411602b8059044d40be10788daa05b03bc3399027900623e280ec5b92145403639b890ca01303340784fe58f6215442b84fdb91e619ca7ecc86f11a53e363b085b30ec53c3e2d5902c9e030984831492f8b723f9a496c0451fc9211e12b88469257156c7ec45d784aa175a494c2312039249e0188f0089c316cc27049258b763ff248ec565211514762ae851c923700cc82242018e7e08023f3c40b0fcd245e202902e922b185c813490d8aba4022483c03b1fb523d62dd8f9484d7094c13540fb808203ea468c42d2019231601e8f0e860b0964182426584a60992210c40508410b6e20582da856f095c15b42bb84ae0aea15cc2570571230611c8fa686cb10241b2427d84aa09f213dc25504f50b7620582dc85af102c16b436788120d9a1b0c40906c10b6620582d8856b095c15a430b84b20c2a183c259060d220e2028f8c883b101420e441b880a106a20cc4050831147e2ae851e89271584249481d91062072440c883110121be441886e90c3220c430485191062142409c8831025200e4418802841f2344107481991a22062452c8d1114921d646888c090032344400481191a22042439c87510e520c643a88308fe321d43f8400b918a002a3fbc8c50fed22be46288ae812723d404948f391ea23ca451c8f51145213647a884c916f243445b4901923a246a45fc91d117d21a648e886891af249446b47e3924a1f8a459c92511652276492889c90cf2494433485b924a216a475c8eb120121c6475887090cb23ac43247f5920e1fd2431c91710c5209648a88248faf24543eb48a9922a22a23c8c92b0f21248e497879091bb249c3c848db925a1e4246cc9290f21235e49187908b1723642c548d591ae162a412c8d50b15208e46e858a9043236c2c5420f9046083a40fc821041d2076412820e8fe7207c10747e3903a083a049c7f30125002e3f1800a8fbf1f7c00547db8fb6002a3ebc7d7001542b624b847a8777101c1dd43bd880e0ef2273c55f09cd13a62af84e88923158424844958ac212522b8c55b0ae115b62ad856c8adf156c2b750a184be428284cc565213142ae11e9092a103103c8404fcb8aca3f2a82cc40d20b141be12f906e9c4f103c7135065885e41927dcc3a11f7115ce11d85729ff31efc7fc503f8c2e40fa811c42d204540962169024a00b10b4802480780ba201a7f8c4071fe1403e216900e9f83103c7e042eb88260baa252c56909490b1612f82c48593097c16442c784be0b1a294c5650a5111ee216847a88eb10b423a4473885a11ca1b9c41106e50dde208837686f310441bc44c9885e13221ecc40f07b10f4e20783d287a3103c1e8428984ba0a22165c25f05950ba604e82e889a310bc26844cb885e132a229c42b08a514162b385048a07159c28145018ace14021b8c41106e10dd62088374862f098418b42cd84be0b32228c42b08a11136215844c889f10ac2274477885a11da23cc42d08f1133e21784ce89fb159c27e44ff8ace13fa214c40d085115f62b1857c8a631594298452d8aca14b2295c5650a5514be2b2852e9f3f10b47cf5095873a4252830c42f20c1412e12f904a9fd310447f450a9830e429e465880f921a203a852c03d086922ee46888ba90bb243442e50a38d8a10d444589029c6b044483a4e319c6238d2850c2e1013a0b2284fc691120542762f485e10e4d426e31c863b0b4d42660e58fcaa12f09843a1873d062d037606e80d90051425620886e702ca0dd2849c55b0f7e)) (q (ReplayFast.packedGroup 6 0xf421a84df188149de0858111062e30a271ac4e31c69499601f92651f2949be0298078a4d32eec37d8b9a910f00ec0bf91e88d7344ec2fc469d8d3a496493492730d72312c01f8887176e0a5c6508f950df6499641487dd2419221e01f8457110e10d4497c4dd1a0d1ae69399265007e094c22b85d11f2a24bc417882911161f7421a920d0bf61ae4899c63110491a7692c840f08221a7493b926b24f249bc00c805b062e1aa46658bbb189e34540199132a4df49bc93c527b80a605fc03c526f881e104420982890b320c5c08d923124b249f49378c31197649ec604527d989633b4610927b807e09ac26c9116a4df103c20884130512166418b811b021648c49378c4f18722fdc18f84d920ea30b40bf8ff4a4df00fc13588e124dd49e692c8c751852321401f826b11c20a4c5cc526ba4b2115c22e926aa4ef103c2088c451a26343c640803f24621aa418b832b19d20c7c008810b003e307464e84d91f2a20bc348813d0276122c0e8817f17d202ec07f8bb28d3b1a74939d2731a1d49d604c82cca4e7121c68152718b2e172c807848f087d1a7634e926f05262eda937c293090e2eba936d2590822104c2e585d10512016c5cf526b85262e7a7fac29317211a7692c869d1fea49a66639259090e33027facff524cf312c932c48718812386019848b08fe2382443c0310ba2116c0298413081a223444387f10fba01dc2fd80e50cd20bf27fac03124ca3fd448d526580624994899c48b08fe09ac470c5d108b6014c413882f10523edc3f787dd11c201e403b85fb046603343359132a4cb174422d805324ca3edc22084e51a0e137c2698c2122aa33b2932c031104e09aa90cc40f08262e1e31480a505991a7620784030826332c5c38c4f1a2a00fc22e869d18e2122c23f8bf319be026c90c48db911a20c4135469d8ba2014c12c86131f2a209c41788291f6e20943f787dd11c21104350869f0d3a01e42fd85fd0c9a474c3da88bb11b5498e018826aa4c344ec2fd525f8c26209292ec59708ed217e868885e9fcb216c7f2513d8b6244f4135497392e60dfc4ba52158222485292dc00b105d4966208841324af17ac0338288a4ab324c68086fb19ed494e01d817f242949462cb80170511493e30e900498b3021c629c01701752f166298487091231645e2924d88261034346924b820a0bf2924c8311f29491e4188266a48b45840f252438ba210ea920c4eb247f01742294b2987ba0f8c594523d8d0e190a91dc0ff010d48ae0e8922aa4730e944f9523787c22a4257bc82d11d61b0a4f1c4110826103457b838113c548d61ff8a12a4671a9c36b5231881e1044917c1270d660c5a916c61d0c7948ae3a88400a453239c31b40038006001415d88410615489e34982fca44b21444915223881e104c90b522195620df4546521f881e104c897521d86fe0df409d909f0d89486e3fa882aa43318a4166521781320b1290ac13b1fae09aa909c45b0ba2014c2205211807604ec907cfd71f29483622b85d12091482e209840d05f948262ef8452a40f0aac3965205820e021a901cf950d8a23ac41652018d4e41928ffcfaf229547f63278672a3f7101c39c88d6a3f3216c43b50f78f7a08e487b51f79102248a356c6b10d5947d639c8762a3e700ec13251f18496059c2be87950a0547be36d86fea3db1f5c402813aa28303448a041a982ce06a28f5c0cd117222cc45188c7092a1e1c8a551e980f2479e7598f94a3cb08dc0c3880f119615d28f1c1cd0e9a14b2851c7b1214547863e58728a3bf034c06a8028a3bb1f2c8ec50d9a1b210828edc1b50e720eea8ecc2450af9475e3df914aa3ab1b7c0af8364a3a7056436d84e6a3a3156449051cf85fe1adc1a451cd8b7a10d2490c3e11241472e7d68029061e0dd28e4c64d0ce53fde04c825f1fed471e0d88aeaa38b0e040ab86dd06c9470e0ef81e11b75287629b8551143947060b88504a37f08dc0c451bd8db61c02543c15702b22a1a7b1ce090902122c7b151bb824a048411351b99ebe120470a51b78c6a2bd28dac9df0c6a276a8d9c4a5095946c60fe904d037e0b2a8d7c54d0a9e151c52d511f8f6e08dc88f51ad8742069a8d5c1c107e607da8d4c40f0382089a8d3c1c107ad46960399158a347090c1cf9058a34309fc175512782be449a8cfc60d055946760f88fbe90d321a443c519b8132466630f82c8a09f0fdc82750cf847a433a8cbc1c11c4d453e122904c9fcb21dc2104fdb8ab218d43d782311fca3f6c8575021845a1ebc0589020a017235c8a74819845a200440c900aa32b3ebc0775153a2a603ba8c9c23b222603c28c8c0410171463e028827ca31b01cc0c4518b8c4e0b2a8c4c2311fc9461e0218086a30b05a41b851838a9208dc851518182e2140a8bfc1670a05428e2b890a30ec14576119915ca15f1ec4857517d838207ea893c6df06c5228689388a0a2f720744535179838e089a425c869109524860da87391242079a8bbc80f0fe53f6e466878b1fb545d620388670fc60eec0a882ff06e945ce0058844a27f103c89f517180864114014516f901e21ec210516d8bce114a8b5c165035545a617c8642a2cf22dc4655133a266124a0f1c13303c5459614d8428a2c7107c0f39161903221fa8afc0cd01dd445e88b8434a2bb1934066902ca04318d489a47df816e40820aac15502a6) (ReplayFast.packedGroup 6 0x2fcc26b86c50dea3192361c32325020cac91886c31996400449282ab1965249634b86c70ea2249492882ab1a1d49462c8927ca0030aac6894d15881e104c93a4ccba002135c26e8ce48d870c8c94085910b3e1a5c19592311996345492884d70d8632b43a887590c8a33b2928cd15200333c42698d0a9a2b1b149268d15090e342a6b6c00b19bf09d41564ccb863a4a042c885990dea098c0058275055a3196349860c8c5f135c6484467a4620bfc00582550ba600fc233832b25021a5c2cf8591063a0c8c1358827105e20b44148833104a222c47587dd18ca18bc665805108ba09f494a827a925f08cc3da91348c5f002c2e9879f0f3218bc21a85fb0c6219a43bd863d125d332e5d38bbb24d2135c3624c6597ba2fcc6328bce8c5f115c2f7924d199618bc37d92551ada3222317c00b0ba617e466f86c309ae18bc6764ccb999634046b6c05d24ed337e36286311a29319626b86778df61b12233c2632462103c208846718222ef433b84d7184a1aa418b8011003e0c7c48690011719243600585ef11b709d403582ac8cef00fc33b8b8d11b6246a33bc40f0822010433b8c250d520c5c00f90008cef48c46088699008200fc135882f105a222c47584350d8a115c37d8c09182a300c07f805d034a021a233c03f0016174c9188255081e10441358827105e20b4348888b11d63194271891b086a115c66f8467174e32ec670804101fe01740438175034a04ec648810b0df60c5c34b86c488cf22a408986991fba04ec41284c109861b14363822b02b2119c39b8543121a1bec33b818899bf22a4005825517ba2e245ea81130d32017441284c109861394233844f092e2f62632c03f04d620bc44586912462103c2088c6517ba2fcc08984d90d52246c09d8317171205d4638c01100324812632c03f04d620bc445869119be488c918840f08223194638811309b21aa409e891b062e07445cb8011003e35b266fc03f001609ac9188cdf24a233c4008801f063e32448008ba700a21174443529f83a24a7266fc82f0d22002c2e9840f0822044c26c813d03a2337c18b929d8022007c08280ba99bf1a5c3548cdea537493468a4cdf8016095441388a9104a130c30986170a3634549278cdea533103c209861f24e94a5e082920aa52b20a43ee882f0fde01dc03c85fd019608cc0ab83810dba03bc1b1885d0ff94a4e072920a99af01dc82a85fa8c23184c3088c6d2432335a948c3b300054a3e019803917114a365e4921917b14a2e2e885faa513016c90652878d4e415a942c37d13112f161be8a6680172f1414a800aa50700fc0198b90966b2c441c08b34a4db167c166526b8e32183292cc11324a3103c2089231062e1aa467852478222044c614923118711fae01984350fd601da8dec6850c19002e5e2828b001533061c0838314fd2e7e22b845d173d24be4978d1498c7165c32249e3881e104420989e1858e4944162400b80161a762d785bd1889002e5e2869d001627823f9c85d0fe527866818489249a2fa2471c5970c790a5e22e904880172f14471800b007e3e54417882911161f7414b891b09ba0a444f048a3914622e24f0d25913c2174466049e188ba412437d8c98852f1a74471803f1f2a20a43ee92590822104c93689e100b60a5c144858d0b2e278c334864093c717e42fd86fb08ae32224f0c6b724b22e7c932829124d122ee1a592810685002e5e2926b178a238c005924711c9119608a87d682bb170c36b859f0c79002e5e288e30d3a496401f8f95105e20b44458871086a002c665921f18c60574604832b067a31d46538cc1076615542a983e882bb137c660400b978a238c01f8f95105e222c21a88271f6e094c2e892650bf6278c09584d909be27841bd82970016014c5d7400b8f6a10fc220864d0db646f448888bb114a139c105815d0926119400549e18f6a19a45e2869d0c5a088c10b841108263e6c144804d00b610fc22081a70c9a1b6c33988f111da22dc80f84e723a6082c0af82dd13c13e6e2c685970c81278e5e2869d11c649942e8803f1f2a20bc3f788271f6e18b44f182931f354a06207841124f3046c18b527781fe4836021819d010d3e6e5d78489249a2e224f1c7b500a649bc03b843f088205d4119864d1f363fd41c189e29feb05648de8fb19f9a061a7cdd1fd10921f9a471c69d24b210442068c451862115c4718f9b112a3edc3f8888524f22fdc7d88c4f066e30b41498b9100664834937838107062c427d8d2591f6230c27cdc69d188a238c92c8c3108ae17447cd8bf7007a49e4446880b0fe2310426f85fb24ee313c7d8cfb11fe949de3348c4117ee103c20884130b864a0414485970b3218f43ba8c2f03be49dc09e528197ee4964618805b172249bc0bf8ff5852230b27cdc69d188a238c62092591862115c7fa8f9b189e137421a888911d63ec4616831d065e30a4617869b24ff1d6c3634fb18df648327cdcff524b230c422b85d10c5a0cdc7cd8c2d111a1fc41498b9100a610fc90685fb24de01dc37e864d03020334244902c91c749646188c4508ae237c4718fb7111649e45fb8c411f36313c26e843500723ec423e8bc1091e30d4938c61d201d3e6e92c8c310822104c7cd825d0b863fd421a84d308fa122461c8c3517821a9c08e861d013601142d38029009a49c27fac0331fe949f62cf8644a4f3))) (q (q (ReplayFast.packedGroup 6 0x17f257dc40f081a04d41f1923892230fa409983a513ed23f631684698f3e1e643be41d988d20e9c0ec86d688d3170c68341d986f61d441f4813303b22e0c47e41d3a446033e26f8c6a812716f401f8c31186a3e54088800b04aa100c2088413081a209c4178691027a07640e981df12220f745898aff06b20c0c13c8277104a1f5c3078469019e34540498b81103d24461bd800b04aa103c2018411082610345868afb164a0d641ad82770fae033c1d38b270f721c044888b83041d30d6088837b0b7a00fc005840f082210341d98f95161a2c94417835b0d2204f41d381d912062c9a618c40f24462fec1d98a9695f3117403c4aa1a4462fea4fac8811225240e3dc88ff8e02244c440842091fb002c2078403081a0d64107887f074a27cc4fa88e98f721082457c3e3154120861d98a7c900b039405f46318b1e167c36b458b9782493493344c18b0e0c22233c0ff18b102362078411011a13045e08467189e1aa418b84e18022007c3f044c387c22c92233c08d09822f042339223184d119e0469231098230e434c84671782135c318928117ee103c20883170022042c00f803d004e09842c584e11896493c28d84c31162202c40244e1811a48c42608c390d32119c5e0863125022fdc2078411062e0044085801f10421384620458b9872135c34c88210d8a1bd4157800b04aa1e7c3d38c350c2e23a42c588af0b96174c3158fd1188923a601e8fd5100922be00582550b16172c2e9847f0b4e31142df8c4a904300f426b89030d22201609e81d1018118c63188c4b2462167c2c88c3909ae1a6440286c70ea24942402c8fb1a2a309c3cf821d100a185c61a852d249d20160058255104a174c62286c38d0e1902318c59f1a2a309c9188c3909ae1a6400582550c2618c49238bf7064630bc3ac86c711f623fc41288e70bb218dc23f8c310cd230d408286c1892e12c2318c59f1a2a309c30985910b3248c461c84d70d321b0c5fb8323185e1d6431886c08d87167c9188c3909ae1a643618903100a1b1a361c6990d8520163ab8c408d83002c12a88e91206208431b86c10ba619a437a860d18891b0e26c8631915e130c28d847f200a30d2260c6c3064e119c918800b04aa0c8418d88050c62300c6488bcf190e138c34c811324463ff462f88fb0c2622a441284c10b9617642728c8908fe113424b8c8c8c63201418d83210d860ca419384672462002c12a863118222ef4603869909ae488c3ac8bfb0d8e184c47d8825053e174c60e46318f3218b43cf877908221e8c01e84e30c6223f434c811319d2488c14f872718da32cc3ac8ffd15f223ec57a8ccb06fe2a3a674c03d17a63ff448186911fba2e9e0ef8be495f31044209840d1602487457c48fd853e33a2318c7990c5a1e7c3bc800b04aa1e8c2f785d30df61c9c3188699195a1d6457a463189c61b1447d88fd104a1f7431885f8900b0c6c194832708ce48c46128cf1194a496426c829f1a26201414e8bba900b05fc40246c386521b0c94d8bf28d870c9c2339231081e1e643d1840d0d6e2e9c6108ced007a138c0898699053632841908cb5053e1c9c3618d0e974f0c9c9268ba705362f3a800c83304f52e9e1908217043a2f4c0fb837b0d6e103c3cc87a3081a0a7c5f4872716f71bec761480588ba41d2361c6fb20da1b1484f813c88cf16e40469231081e10442d786c30d520c5c194832b021630e42338bf68d87313c14f8d1288cf136401e85af0b6a160c0058255081e1044354831700320c941948c2f188a2f046259299184e119c40288a90982130c272851b249e30d404887d700aa48246184467827a077c620408d8b7a48c4207841108ce1b0c01f91bd174e2f745de811309b202345f986a9063e0c5c5e7801100323e544178691027605d40bf8087171102363618467237a2e9c5de923117ba13640898b7b007e1a647ca808d105e20b434888eb25292e9e9189001174e33a495084d902262e1401f8f95011a20bc348813b027a05d40bf81d118b22eca950d23119d21364089803f081e104468986a9063e0c5c64e801100323e544178691027605d40bf808717652e9e9188ba709b2137c6724ba7807e48c415492a11f2a20bc34880bf03a23f7409f8c9102ea05fc5d38041254b021c951c01701794a8601f92591f2a20bc348813d03a202fa62cc04118b14a7e008801f017540068008c1ca4eb007c00880bca00340046108487183146f636191bd020a2ef28dec00b237a039401f846724623e54417882d0d221fbc475926924ea4a8494f84d901fa2e9a94fc00b007e03947ca882f0fde49a4348929ea4b3042c92c529f807e03f4918840f08222e9c5dd81130d5204f494f8316a54348c427180fd174e044c34c929582761b14208840d24fb0e041c18b12a4eb002c01f80e51f2a20bc3f7926917d20aac5c451bd807e1b0c2339231020a2dec5ee8bbd179e023418f8bf29fa316fc8de408d9f2a1a6426d8113001609542018827105e20b4454869111d613042618fdd02761b1436386db02b21cdc2a281b704561eb43828fd11222014443a820f0fae023428f526980a205fc03a50018826103434382fc9ffb136c34c8ffc8d87119c3614ccb801609542078411081a29fc548827905662092492c6130c6d1b0e01f86c3120b492448246c3a502164434b8599065648c43618be917ba) (ReplayFast.packedGroup 6 0x7d48355253805e49ea925c5b124a6001c443523ba4c23e5291cc03b1f2948ae41987e8a43b026416452198fe2225290ac03100a247a2179c2f30179483e12b85ab24bd47061778fc8a37b1a34321517b80a2249a8b1c2fd05220baa8b0c853060d453e2e985faa157187c1654ffb847a1efc2108ffb215544ae8bd8492a23345dc0c250e5819a464a864c61f0c7d427e3dd90bea0f30b7c1445075876640fa21fc0550bb210fa836c4af05f212b27f5d0790e0922267f5888898c71634631506188461002268c59f09a13ff61ba837706223fbe14385a685b7034416d4fe7846215a67ea8570826f40f409b45639fce0be42b48563095d3f9e2b1856909593f7667884209fab42ec33a4d158f7a106a678d0c910f933a6895876099971a9c830480b823a132a1dbc69b022210d4442888d1112214c40583b6996318742394ca98f8a4762653c559016208b43d783e32232458a648c6db02b21ee41c1842110f6203c45b890b031213a422d8704990f1d340e683d693e70f8c1f089f298fb019c8724c7787ea389a635c7c90e59317e1cc837698bb46ec82b4c3980aa09ea61ac3bf209530c630f8640984b1a343204c1983b6208a608c61d08ed3036314847897ff44ec7ca4bfb874e14625eac83710ae0c2a5dec519174e1f243d441a38346064c1134ba78a321b942884b838ba6014413d4b818ba2116c7f74b7d8ba6463a593c5d108b617f2589c4a908a11f6e41a87da961b139437a851495ff1b543bc49118de24702486c58f0b1a125c2288817802e11da182c3f7229d033e08a830b019e3e52001c0030b06099c413883d10a60c12001c3070006215c4168264885f2f2c217833d17a510be19b803f0b7a3e54413883d10a6205c5e49219251a20cc005879f043a2f3c1a7842f06121a5c3508bdd0a5e4192217c25f0016001c08a827d17ba172c2e9842f0d4e2fa42e085a708fe187c5f7481780160ecc182834f066e2f3a182c307060a162400482ba876f23ac18588c507c21b1a166c7b9083a27d438042798b761a6c7ca8309019f214c413408f811e162c046800b007e16f40678bcb177a044413c8bc9076e2f3c1a78f95104e20cc42983090b0e1a5c350827d17ba013402a8bd517c2103c20984eb08a6415c2cb801f05990ede1db84e3102d0ede1db881786622fca1dbc08d179604442de803f0d362c9c7ca4279822216f401f83db00160954209840d04f20edc5e7833117e61a6c40b85d3242a3e54413882f105a214c412869111d60c2c09e86c7056608ac2ac8b0d15fd0ede00582b7869e24420e9d0eb0fc621da067c2b7019e074c5ff40cf856e243406784df09ba134c60e8c25182230542e086a70e321b5c3ba84871841033e15b80cf121a0f6c005840f0822103460c84d909c6342c6818ce519e6170435387190dae0cc41ff8c99069e29f453f8a0f151a0edc11787b922c524364868c190016104426e8c250662300c1a78431150124362de803f0222137c2718f95104e20bc419869108ce074409a8d0b02ea0cc400585d3193224341a78baf04fa0104026923a8d3f08bc8b14467820a02fa067d223019e2fea15bd2230b7a00fc15b8c5d17f6044434f92151f2a05d44178691111604f448d81d108ce2e5a34fd22318ba31b434f8b1318bd2c9e207840d105e20b434888eb027a48ac3634b13a4460aa4636469f822216f401f8f95105e1a44155813b02fe2e5a15bc69f056e2c4c6408b2588261034349924a962716f401f8f95105e222c21a891b08ae2e6463c8c75008203fc02e8087034a0d1a586c30906160d3c1db81e722c2245a40bc5bd007e002c7ca869b0222209c417882d10a61a4447583090616231409d86c70d8a0d3c1ad83b7045615643d681e70e0a242c40b4aa18d0e400a34fc9110016103c2098a9714e20c041588aa0856f0adc005869f12220d3c1988afb88fa3262550c5bd007e095413b8fe692231044542469f88fa31f215bc2b70b7a00fc63b8c0d02223e544178691066204f409d8c8d03a205d40bf846717450ade04d82b70d3e308464285bd007e24447ca8111105e1a4419883ff027632840bf8e7d176d244608885bd007e103c206840103a2208e907813c8d3f1dd447e43e98b7a099a15bc331090e002c2088c7d19320d3c542408f8b1602340478bd3056e32d42438cb0856f301c01f85bd18e604447ca8827105e222c15b8b9d054e0d0215bd29918c2002c12a80510fae02240488ca90c3a11dc15b843508b2125c65342b789be32c2047c58b011a023c5e58bbd007e16f47ca882f0d2204445d3813d04f3137c5f2408f8b1602340474093869e0e22047c3410692023c5ff809303a7137c63e409397fe085c10e8c7d03f6077c50c408f807e16f47ca882b11ce20b4438882710a620f441886b70126074c55083b3011e0adc15a858903b30024185408f876649346108613011e0aec0048304811f002c13c835b06b20b4416983b316fa095420186130576208c047869f03b218dc1f383e90f7a08bc81748fd8b860f9630e864483b31d7460c41d3807e16f47ca88290fba20b4438882f0d22209c429883d0d6e0dec005840f0806044426f81d307660c14185835906b616242c38697056e0aec168808f03b20e9c47e86d70b8224443aa8afb02660f9411a842110f621fc407890b041e06243808b8508ba)) (q (ReplayFast.packedGroup 6 0x2d0a9d9ce8d1a8a116c74f4b1982b2055c58c4a4593f608ac5224b658f721ef45b253b18f4e1e743d2879725824dac2d0c58f0ccd166e2cd85a0a7431e9c3ce87a50f2e4e829d7c62108ed3d3622c8f4ca75b025c04a8226a757003400780e2a75301842284f498db610e47a484e8a74f188c16453a58142089a9d1d0bb26514e8682f8288a6f73eac9bd8028a73f0c841ec539d847e05241d2906703f6020c04081bd037e00a412d826106814e6e0f480c0a7330c3463b939784320dd29cac00d002e03029c9c045272303049c7c01f029d3e967d291f4a71b005c228538b82a20de29c4c539036e24aa9c3d2dd0e054e1631182c6a707011c7e452df87e60c5496f5143a2864e06452887ea6ff006c228537d874a06b29bdc143034d3a3e1c88e8e922f08bc1f1891713ea4d929bcc0cb14dd4dde1ff877ca21b16642cf866691bb1584886873b11b94dd6552846115553ec60ab86dd1f61332e1e98ccb07a94dce0e482c8877721b41dd481b8aae206a8c0c507230116862d08666a6e3186431f536f83820fcc18683d4a6db09741308372923347ec39c83e112321d8246ec8bf11b94dae2ed860ca6d318643204ef980623be493152ad8cc24ab29b3c31507a94d963d686bf0e014d8e2a581330ade429e8538184a5ab4b547965361802a008c060535f86fa2a3a9aec3a70d9647827e6cfcd25614bd697a92cb1f71379e788848b1bcd4d5e1c7827f26ad4d6e2fb90a8a6b301140a7535786220dca9aac7970f420e9c3658726a6a72a8c1be8a80a44333049104937926a24dc2d3495792aa255c2d352e386220dd2854c37f25c53a3e18890fe9a5f08dc09990a91a5d36ee22c8e8e8f0b397c383c48b1b751c0e38387850e054d363d8934ca6a3070c0fc534f81c6089a9a6c54d0ad94cc6281933109f94d2e04e82c8a693443444fc89f22854cf611b815726792286068815f1141206e3b081e590360792441c3831105228621c86df11414d1e1f18a1ea63f1eb435f931e8cdf0e9c337533b871e4cea7d8cfb10e014d163db8574a68702c450a5341803e0064071533fa2862aea99ed0a90add4cee1868fe8a67305c41bc533782be139a99acaed07022a22843d0870ae148660299213243201da999c3ed062e0d1a1b2c5f706c922864508494a66305ac267532f861a31da1b1c15706c54cb62978529038e415a42fc7b7046e217a995c7bb0ae94ca63dd856ca5b717dc96d5327941e0f8c5474f498416125242fc85f2389361e7a48d86a64b174489e53239f7e05ca990c6dd07021c1296dc7bb25b615d298fc5530ecd4c762a68adaa2ef45dc0c3531b8246089a7cecf9d1bda11fc6f24f198eba1d6478c47538ea6235a98cca6b0706271a98bc5d908854c56018926308b6014c77c531382e20dda988c5070e5940068008826a61f0064043530d806200dc695530b9b5611647a95229a45220aa075cfaf01d530e62ec8c38a6133d942408e1ea60f3dfc2458e12a60b368422c8f4aa6070efc1a34aff8f3a1e5c57f4b1b877e1002502cb3316360df450253019d5611746a452f99e3611746b952e1812e4be274acdcd09023a527f5c7b71fd53f3e0e683d89b5b4b8474a847d1d4d367e36e8fcf234910763dc82350839361e6c38d9e9b1b363422b8daca5ff01942798452a5fb1edc97dc2370ae9314e0068c52a5df4bbc69f52f983da02e241fc83f04f54bde284844ca5a3003c96852f58a1245fa979cd4508b23a32978cac107062a8a20ed1c523f21072977c4591cf5242656c8383154d216e1bf89c88cdf1e5c3d086d30c121c9a220cfb708810d963da866e84072424489885b11020d94101841ca5db0f141654883846a220a975c43909d14ba611e88838f7e434c4415055a0aa01da7f5cfeb0ae94b9e13f8376a5cb09fc62f52e38dba1c12970c47f090e3a4a828c05d20a14b7e0e083d48cdf1b74337870525bb242c47852db919a4b66479866e9bdf11fc6f752d7891611fc6e352d5890237da969c09901794b4600b8086a59f222c48d522b806611740288b83245601da966c499201d4b2e02e8450a5931a6c088830aa56b044493d4ccb81420b2203ac03100e9033e35080ce98bb332c62e51158466445233bc5ad0ced10be046842e983300dc60c48e18b6a2382932c5af24c9460e3d89182a34b08cc8d250fb847243ea957c231255d4aae11d92aaa4cf16bc933523587f648d28d6c2492359450e0689142a21b06ec8865131847244c28f8c16d2569317e0b28c5ea3b714248f851a387c2476a8abc3f9234543ae11790eaa24b09148ab4fb98496449248ac2571229241e129890691071efc4414fa98f8e3ee22b2c5651f514b1e04592c58c260ae2961c5af04cd46063789180a583176c2ee87a886c71b741b152bf838614b295ec065089d4aee10c821303f14ae62f18450a56f018411352b5850a0dda959c24101aa089a8f3c111104501d68f38074a56308d40c3442b84ba10ac2f59010a55f14e42b8496f845e08e411a896e9e53121c23f8f28a1fb1934066887f10fa200445288f321fa03c2956c65d0b4d4aae06591950ae54aa6066864d09294a9e12787d30af94a8635486d6a537026416552998f2e1e743bb47258f821c928bcc56522f14a561218428941b0dfc1be8a0ca4f71a6c184526788ae4292930c1132421208e01d8822a4bf) (q (ReplayFast.packedGroup 6 0x1ec45a54a438a9614cc52153f389c6445a934c02f24d135762de8d5c948b1d0c52253cf84664f3a5a2c7b516894d5e375935686c70e041b151078ca6441a747c6eb1d1d4b7e3a392dea7e31d0487453138de24c4a966c6212599465e1fb9196a2571584895415582ae05529f7cdeb08ae378a5a1cb4326554ae624e92b8a7db38442408f5aa14f08dc85353eb81420f2409181cea7d3017495c53e78a86153c5b64e6b9eea136473553e5845e4f5a85ec7bb217a19ca9ebd3d713dd4f8e1869080a7c32a8c7fd8abc94c7298c55653dfa7ae43722d0c5a126d134a636885189a43348422b8d289eab117422c8f54992308d464853d7a1824f5a9eec3b31421280e5018aaea7ab2a9c50c83dd152d4efe84c8c10a76313742698d9aa1073eac841511787d216f401f9116a75316e4756490f8696243c1a1436986960da41a44d5d8b6a16bc7554d3d8d321a6c6ae4d33a75234cc26b8d3ca753138c26c8d9aa6ef1a6c36353618d321b1a9adc5b122f54ca60288074a5e3146428781670a094b8e36a92e295ff1e743cb877915fe4b8e366907e8947014425152db8b6e16ac74f44a38b6e249a061c4a301854b667d581aea1ab3e0c26b8f68a1a7014c0288ebea03b00f4271901ca1a31acc9d450bf8b6e3e52678c2710daa172246ec40711b928de85f8aa28ec71d8c51b4593a44227322bac7970aea1e749bb85750f3a1e5c2c986d10eed2d0e3dd8fd48ad31eec2b4459b8f7a33c486f459385de0be45a1859b0b260e9404282470aea1e743cb93b10efa1ddc19d833d055a4c5c0d350bf942a0f745494b438aea1e743cb84a91686091c04283a50efa1ddc19e8e54a177143c4044fb184b609bc0144e55834e06b40b3850e968715d42c9842d26c227d242dd22110b62772522c3f507ad164e083859293870e047d845e58bca270a51bd3bf14891c0e3dc870308411e963d387a5144346ec2654a03a5c628822f2c3831369030600980210181164e08285e505f20bd42ba879d0f2e1e845a18aa314061df41ed83ff146e164c55e4dfda10a2af25a1c1050bca0be42ba879d0f2e1df43bb86d50d9a4dac198833b0a320ab46c3825d255a2d0a5b8d32b0bee3f525a4c5f70ce92d1e13885c88bcb15d417782f9253212a49d8879d0f2e1df4198833b055a1794532c0c313e9280e11e8235140528de3b1935b0f72107a514d2f1139d283626b8e5493fb09c432049ef8f7a10824e0d329217619c2487c11b029d15d6083857505f20bbc17a86190c5a192432082710b4219bc2df84a913820e9448782ad04ea2ab44f78b49148e1eec11890be93df2abc3db90bf0ce6081411888ed1452407c16e49c185de0be430c86410b4212a4337857505ea18b44878649138227bc55649f188b237f24f7d3bf0f6e42fc55749c193fa2d245a38237213d078e11581e28aeb15d417c86190c82243e1ff879d0f2e1b543bd459390fe1efc868457594ca041c08493d505f20bbc17a86190c5a1e9c3ce87970c921e8432085910b26165413885a10cde1b542df82ad093a15d498b81a7035e052c287850520ca24743bd91cb07b6243c86b8a0c921f1ee4487823d21a9243e3dc890f045e43d45b889f1083d15d631686490f421d8c51b87b90aea4e644f790d30f72108420f838325b627024f7c7b915d619cc47c88810842107c1c192db137d15d63168a370ec619244f7857494cb4f5417c82f506f60e9c1d2857494c3434c7fc45758ec618b43248a370f72108443f887d119e23cc339857515d528de3b186490f4229949ad490f8f7228dc5278a61121e17dc96c4a6394c6287a9edc6d10e4d4f663688728a6e7430486e52e387ba2a72531c3dd153528365858b77223a298a47fc7b90dea1b7450688fe9ffb0e3c9b68ffc9fdf0e3c9b6817126264b8c7f749ef87060dfc4f75093a1024dcc7134a6590fa23cc84993d90f7e19cc2a78a64a6b71d8c9ad837b27b64e6476190cf21ba2dda9edd22113b9424e43f887d119e23cc84993d996ee4f5e3de8672a6b710843de8af0a5b70f744e549c1937627044df49f190fe233c43d890b0f7215c49eb49c1a5b627024f7c9ed13de4b6c4f84b718aaa2dc251bc7b9146e293c9ad8a60a7af1ee45448abd26b62baa9eac2f905de186432084a90b4143164e78133156d1d8e9df8235045e26fa0f2c739036a07943b149c394760df44e14fd9a3123f641de49ab930226aa7b1c2190442029c7d549a38476268a704c6bf0a92428a4face0909123d8a4d1c0b10a9e4312381c9f50e05015602a827c9187155c461498192fe26041f089a29f4b3e941de53d3842615f25b7c5590a8615545b7497f87be0f8c4bf53d18a1206aa9e7c235045626029e6c53714854f0611e857481d703ac2b853a9824e133a9cbd3a90a094c5e0b293c09353052482e499f861a4e5c1ea499d80aa4c5a4bcc041010d25ce4bc897307060e044ce4979935225e41be899ea797111c03453c988ae4a2a4dac9b906fe26d2703c47d0912381a9e3c11d029d0d860ab8360a78b18d48574b458f6e1ee45a240d581aa01a29e1c053124d4f0603193a09d77014c0288ebaa77f08f411882371371472e8f891caa77b367422c8f46a7773cd422e8d7aa6d717049b553b98bc611329dbc24d0af916862c685a0a76b006c00b800d050a3eb40344b4380ce4ae229cca490a72) (ReplayFast.packedGroup 6 0x487c63382b7195e0ecc68083450d36138c15182a1061633dc5d592cf10b10ade0468c790006002c1118225042e087419d8339065a340460a8c9309c60ada001c56700060f9419e808e87cb52f467e80030ace12043ba85c307ca333a001c8f5187a306463c8caf297a33f42b3803f0016088c1128217043a104c5f0808f2336319c1d98003066e324a2b3cd010ace23d62448cf28acf30f45f0808f0ace32bc8b38cf308fa333a2b3cc1918f21a6c01f85bd11ea20b4475856724fe33ca60cd23119c24964680869909ae00fca5e8cfd0f321e8c60c9281063a166439492031fa2495260cd23119c2496468084d7011a16f411182250f32085c10e84110f46103460a8113183232bc18c8c9303561ca42c95259a462338404685bd0d6e0cac60a925909b20c9460c8caea98316d413354bf94fa0d3c64954bd890e33ca8a2c29d1755159e26e8cf28783159c8a242058d5a0c5a079c3c1062d03b6076820501e550b63da887b10fa242c479942d0e0952ee35e86330ebd52e610c83d4a6cf1d1c9b350e1840a438447654b783864fc40fd946703f94e96162809d274952d61c69312a9671b4439554b18dce1cb27eac64f0f763f54a1954afa1a224428b7c23522dd52b63938514a0a7045482954ab9c3e1bec71054a98c3a11e29d4c6050c12169a217c42f17814c8e9918226a43716742ca860c90b7434490083428b27216c2c94f078b5e4ea201bc0371f2a486c0594e3b9e0e136471d54a7a36e2bc2a52c5a30b2a18f2a51c5970b1e1832a0ec25f2839528630587c907361cb298dc41102d24c6ca1dc6e706e90c3e18783709f9b1ee40ac8fcd28751f6e8ad81f684f71f6c13d549f8f661eb41c351ed84aa01440bf91eca0a3125c828549d86fa276a42dc41510b5526e07e89789ed3397c26c8f6892ef08d411c89769143194c450549981363ffa3ebc5d3069e17f446f883310a609f4003830884af095c04587d6a00302647ff46c38b7e187c36149058b7624149b04df38b7e1a1c31f483f8eea37ca0e3c1c70251160680085810afe20fc15c50019f2a40044138585107a0ae289dc5b124c644ec5935001a0023e52851c5510462428aa4bc1c3048a07eaa4ac53d0a39524e1f88e26917f1b9427e48b5917e22d2a3ac3a328e9524620986630f51523e2ef844ca8fb072ca3e545f8082517aa46c32907a9522e2e0860ca913170c31e54878e8a169c236852e922f0dfc48b5485839a1d341ea5483875e092421454818bbe48faa3fc5950b4a1b5aa35c5c10dad10b621685c328d551f60e38028a8f70ea40d64d9f8702367aa14d4290b4d51e610d8530a8ef177c2825105839a4412a3ac3fb08511d163a287490b4d51ce0098025029d4e3e007938e8dd3177437485a6a8e30be405f546f89ba33d2a36c61b0c3a14a2a35c61d0b4d185e33e87a8812315842ae80910c2e11aaa34c019029d459e0229166a8cf026ca32c0450179518e04d80bca8c315742af86990979517e04d8028a48715842af9242915b22b4a2ec55d0abe044c25f545b9f6e484aa2cc0530879459e0fa90c6a0a71a84184407f80fe414a016c02d00ed458644a883124c501ee285807a8c0f4cac8b384e88b1303443034003869e099400188270b124582a2bc4110dce1ea2606c0a51819513e033944ea8ab0ffc3bf54538dca1c9aa28c013004202f27c8cf91051136ee6fc84571c25350e6a1845d1b75513e2f584509a87351c22b8d42a3170f1c8c552038b76480aa26ce6508fa3942a25c6af0d561ea274cc4d71d31512635286a30f5142d60a2814d01b9325e06890b49927325c649822694c31efc53054478f1a1c12a22c5bf0c19510e37186e10b4d5106210820b10f6203c8c6543f8f9a0e8ca1a509b8f92426c37086c90e4d436611c90d89e273c1c26b8f12a87b059412586e7212a0e740d5832b23c142ce11c80cd0f7a1934859543b8db61c12a1cc39d21dd436686c80f0a86f1b9c97251d382b21b6c3dc842110f6203c45b890b2562474c26d8700a86b0fe494a518d84664632408c81113dd50ce3dd914aa8630aac395542f8f821dda37fc7b52296232c466890b11e61bfca16c78d0ce93fe61c18ff8a85709040fc5429804211e2a13c1f90152023a03ec4f900ca114a03dc6e50a05000603e800100f5469e1f991a6a84b11349dc94238bce1ea2a10d2c10c19507e3e5850d0af93dd626984dd1ee9507612e82eaa837412c175541987fe07fa9fcc29127f14e1e2fb93871691505e030844ea82b193c5a454138472107a9ffc5f723df193c9ff91eea1fb08e43de90fd083d0b7632782dd10922d263da8b488c0f194c8a0860705b948962b0840b0ca6489416e4f498c9a1ed42fb867511e223dc45b8f48a823242c3fe540fa1b203baa06c1c107e607eaa05c165034d3f5e01d8f951fae04d2a04c2ab0552069a8cfc25d0b3a165412d919e9e9322947a454078b3218329bfc59d26fd501632693dea80719348794949819a43da4a3c947129200a2a00c6a9062d238e2c688e2a7ff4b7433a53fd8c4a11ca1d0c3f907424a529fdc39f20692dc63da8b70a7f30a4c0d350ff873243fa930c7b914c308f45304607914a213a301c6030c0e4042879c7bd21e6106a09fc5bd09b2498209cc13f000a04e29fbc25300a2496e92d82649fcf1eec7f34e0d89be136470653f58f76))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c12d826106860e8ca3f439584c209741ca94c386e60dc43ca85d7842610a2159c2b30bad25866708960874750fc130825b07460cb4a39834080f7059c03d541d91e61ffc12d825d0c9a402433a806b0bde0ab21acc3b906b20d6c817540587b64d129f2c0cd21b14bae1ef8942a4f724ec1ee8942927f08e44f748b5927e0bc445a51cf8c9a4f92895c239280922d617788b50b4616543209451004211dc4fa4f2d87be504a45ac0e10cca507228ec8b50a39251e36f8f2c8a8b1514a6a48d58a9e4212459c4f108a5224e0a483a506811e0e1218fa928e51d9e0e694fa8ecb098412f83f52101194632f82ea8bb31ee486c44958ece1e0c3b24463871a50d221fc79b0f2a0fb4a6183d4887310e444e88b3092a1e349754307928e475a0c3c6dd02ae203c42e890b030e0d8c380812b239d06e634d84590bb216e4019805104aa0d3c02a8839106e20d444987ef10ae235421f926f00ee49ec183865108c603340c08179037244aaa80c4eb18f953fe1ea83d124ef189c90e51bf8e161c543d44fe3813643e2496d27701fe3f8c02c805712593c268df90ee9b37137c26c8f089acb1b8c2f64137807a044c09b843499d31ecc674841a9a7b34f46b286a11b3553f6118822f045a269aa7dc26104be1d341ec40eb8462153c05880ea9fbb1ef47ee4eb58b7e18f26a5cd4b08b23ad26bfc45908ae35faa7cc23510224ac2a7bc5b9086953d61d782429ae3151c7fd4d699ad2115c6b84efd88b2117477e54f3865a092419193f8a87b1434a1e54e38dbe538aa78c68d096d12d625284b4a98b1f24a6254efa8a6144439554ed865253429edc7c127b5444646091110fcd218e4318828a32f1e743bd4ecf88ba3b3a7a2c7cd0f920bf24a7c69909ae480a4a3cfaf1181074e20281b703a51cd6373837687df0fbc94a473387e20bf2013c7430f8a0fdc8cb824503821dec19581fa80471cd439988d4803b135c7a24015929e009c00e8023002a10c44a354eb9f4237a2a74c79b0ef552561cf9294938708cc4e14f2da9c622d4a4a4f299e523cb423e8f3c9b3f1ed42fb8d9ea9cf08d44f754e589ea1bcaa71c4bb266d3ed67da8b26a9c3362422b8da4a7ff1ed49ff54df8fa250d2846c3e1211953763e5857c90831a8442040d781ae1292a6dc7b321b1536621c9106a9af1ef433a5245a48a504a955c0b125554036230900ca9ab1cdc3d9876090d321a48d1421f843e1ea2a69c83107d153463738372908304541d9830b108240faa67c1c107a1533678f84571e6913162af855d09894fb620484050709024e37a8092a37353348dc4e039c064fb29c4c7b12711533623f94cc9c2712047094e0388fa122470154cd8916380aa5cc30d06e60dc43cd94b8a9971a344fe54a18dce52826c7cd8f08fe36823f5c5b90fd54f663cd87930e5142463e093d880ab176402a4e61a122398426c8f6aa99305240d645358a6a4d22a63c23b01dd53163058726a32b08ec8ca8570a9870844214424384860ff482c50af8e7242baa5fc64d213d52f605881e6a3930c341a15013819a120424590e720264722a0fc24b283d520e11d80f10ffe2334a19543b87c247d28f5c43923d6440aa1cc219042607ea9eecf6d09b2398a9ebcf1508ba35ba9a8cf6709ae3df29a7c68d13e931de63b874306561dea3c0c0e10f014d1611f814903f54d0e1cd943aa67306f40a281fa8d5f1abc2645303a6060d2a96bc23f23513a5696b8e94a59f08fc9a8527f8b86190292cc7a90a4230627d2c3e11f494956369872aa3db125c60851bf8bce1bc491f4a538a6a153c2a38a52a15f154411890aea2cf179c372923e99a712242408cd2a2c3186430d87a8a2b3055c1c091bea28b4eb49a751358f261ad2839c6d30b91389674b84d91c493cfe04e809f0c55385e3d087970e591b3e36486cf0b4d05ae0b585009c17382c26b8e169a030cfc3954cfd8dca140267bd2a10681034e06b80d308ed07661d981d90575228e0b386e50a161402273c23b2689124e36d81590c9a033424988a309cd1f5e34d87d699e741cc09c4ce18de24ce2667c249281533062f582911fd20a22657d343131d324e24b92bc98f3005c007920498cf125ca274c3d814a18a41644c19a896133a60ac58f18c92f862cc85910c192eae2e08c64961f02c409c4a59a2c22e024dac4e31e7d23d637394388fe7055c3f9836290b308b405891348acf0e041b243e586fa4f5a0f3c1b507c2079a196c7cd29050c6e1be9158856f026c3f042a185360d12001c00b0446089410b821d297a33f4001921f18ce0a8401c808b056e305418d8c7902220f9419d832d1a02324c27191ed22890f9618d8c79056e305415080a9297a33f490f8c67081e085c10e8caf03ee076c9ee431b856e305415080a90006088c20782250f32085c10e84110f461034194923106360c846809091192606ac3948caf03ee29640ed8cc113690adea5e8cfd0006487c6338339195e0c9c63c83b30016088c2078225042e08742088333297d0a86a5e8cfd0006487c633800b0446103c1128799042e087420887a3011a31e415b8caf07660a8419f833319261ca41a78b0f053e4952150d4bd19fa000c90f8c67011a31e415b8caf0766002c111840f044a085c10e8411182a0a8419a8c9303560d3c4f5817f22890a860468c79182a0444a5e8cfd0006) (ReplayFast.packedGroup 6 0x4b8a57fc01515fd333e00a8f62998300547fe4c5d802a3fba4bbc0151f6125a600a93b492cf00548e54965802a4dea4b1c0152739258600a92ac92bf00548ef495b802a44a24a8c0151fed253600a9046927300548b84937802a41fa49ac0151e0124ce00a902891ff005480848d9802a3eb2461c0151f55191e00a86468053005401445a7802a169a449c3fb12b921e6130825d072241f2113c563044d087e10e821e90eb08e4210486d8f663cb240dc54120191fce32794d68fcf019c66047838f7e4f02079c12301e51cee2de8f06872f0e5c667469f8b6248e203fc16300fd17963e69474861f08f44bb416982d20c3a2b2c7bf27e914d61fa93e28a3f02648c540dd802a0b3c45a80dc83cb0f840f244ff8462421a255c22b26c5055612c815488c710542f2441d8456230a1dac45b24310e8e3538c5c86f315549f343598dc24d72180c37d083909de3dc90a8804b1e6c1bc401386b2009400984a712aa0bdc0c1c94507464212009c1830026168c010847727e20d6418088b51296254c29a8955048a12ac346945104ed0e8e2a3894c86b30e8c00982410b2a168c320810504ed0c06130825f030642044a14025804a04142d18595060219a43208013004a090413b430192b20be4012427783fa3e7c4fa41bb8b2a168c6124025860224c41da80250aba06ec11c88b50196102c130825d04ee0d6449a895b0f720e0c210887f041e055c0ac894119c22542012c3b5126208e40c183a30f86004c2d28261004a00842d1825d12a6423c9f8856503861adc23b9405126a0d644ad894d20ae0e0c6b884a711fe25821dac3b512890ee611c87f90ffe407c43e87e70f0e1082180c26104be060c840830106b225a2180c26104be060c840830104ee24e21dac2f707450c061d1826104be060c84083010f720bdc4b143018772098412f8183210224cc1d18301076a257a1dcc01304c2097c0c1908106f60e0c1218962876b098412f818321020974670896704661f0c009846312c6474c4b2430184c2097c0c19081126608cc1d1825b07020bdc4b1830108410e8e0c1801322ae15121cac38314c10d660c1826104b61b441aac3a706850b5697e8381030e232a13bc01304c2096c4494013927609dc49882d50026098412f81832102251493d822f04c2097c0c19081128606d445a85950b460be4320895905f61ef486e895310fe1cec2a188750a3e1a7c242911c85ab0bd4498827780264fec130825f030642044a182d506b2251413b8013036e157445a822d0196102c1ca87e3041e0d5443b884f10da2504a0984191fe21e1c1a787e6872b146c130825d02a20e544a08ce106e225440ac839112690e560a885a5004a055c0af893512a2142426784a726fe13fa1acc2d50026060c4a9868d05f50d5645a80cb0816098412e87e310ee504c20c87b906f653444ad42fb8f8a44da16ac8b501ca0d7a13bc27705aa0f744a242d584c2097c0c1908104ee49ec4b14277a7f6004a060c64f27bd004e40d89550026156c49d823104c2097c0c19081128606d445a840b04b649ec1d983b5128a3ea41d1893512b61edc060837b071a250436e81870fe60b5446c40c18306098412d87830681004e4aa855b127608c4130825f030642044a181b5103622d4205825b04ba004c7378e7305a60b4406089590f760d644a0839510f10306130825f030642044a1825b1ce60ee445a825d1cde0b4416980c112823b2c2ad88b50816098412e87bf219e21fc43b820f2716235a060c8b505a20b4c2ad840b2065004e4aa893b0462098412f81832102250c0da881b002609dc1aa82fb0b2a168c12e80c10c82373c2458eb886ab24ec46a894484ef03942ad826104be060c8408943116a102c2d285950b46167416982d11bb2250413b82f5128a1efc867835910fe083c0ab8355126e3b5404282a91aae3b742d880749bb322d416882f510f3098412e8ce112a2156c45a840b0b4a16542d1859d128a433c43f820f02a205641b88399126d004e4aa893b0462098412f81832102250c0da881b0042004c49880b910f239e475880b11bb13ac645a82d31262032c2ad840b07723ac44a0903386b21efc765c2f712893ac62ad88b50816098412e8ce112a20bdc4a287bf219e540c43b94fb12b539e60098021017224c449d825d0162373a43cc93112aa098412f81832102250c0da89590f76268a40dc81b030622d417a82f7126224ec4aa89592062193c3dd884f203e233c47692af0ce6254c31687412065206e4aa826104be060c8408945127649ec46a4545916a0d7e16782fc8603061c43d42b190ee407c43f840b019608e43f3835f041d060ea6a826104b625144ae87b325d6060c49d822f21d621e448082b106820d0c09586b70a8a254c3b389430e7206d440d894c856343ac43d822f0f660dec12d838f074a0e9c4a08935030e256a0c1d4d512ba4bac4a287b304b6060c1bd841b10f60e3c1d283a7128224d44ad8235030d060ea82894329aa257497589450f6622d4130825b04ba097c1a083430256052449a947f046a534420f894110f60df40ab880f1daa39e47588ecb03060c04158803127ed5416130825f299d4bae4a2826104be4bac1f183d1038224eaa81c26104ba0e6ca6852eba5d625129c5c6d9271553ee36d88d6a52321fc4529140819f1a8494880cea9ab)) (q (ReplayFast.packedGroup 6 0x1dcc3d447218e221c843d4542189e21ea2a0ed4451f7e186c9d2537fa6fe37d2301c6030ef9504e10a82212546069aa03c01311fe4e6aa02c65f129a4b7c16553718aea4dc227dc06509f54fde8b0863f0aea4e9279aceef1e6a1bec79c53f5847e07da9f3c49720454c2e5ce845d19653b3e79984df1c81362e0e093b49aa74c2c22e84571b1535366a98ecf1a99354e22b84591aa51916322873d0b4d4f8e73987269aff063c0cc82269aef35fc6bb47d78df616b43eb53d18bda23fa9ced39d1e214f069cd879b27b54ed604c94ff05894eb60518c10a7531b9c39350c98b8a43229d2d37b0c7d4e760bf8e5ea7371b443e087789347004c13889a2a72b086c10a81faa7171e6c3c987269e4705cc1134d779e4611746bb537f88ba347a9bdce7312654dde3b790b89d1313cc2274d419d1211746a04cd780a2174c66b4b098322068411349e595fa27941c18b08a6c7437405e535d8c161f2482194a1269f3f84144534998d61cac2e18e72a66f3ac41135323823600a207ac10101ea089a094c21b044204a298dc8ff0eed166e326859aa5d726344c4837f13312c6e58d8346a5c73ae429652d98aea24ca96bc0a700514b063cf852ea56f028c04f8fde88f7149c312847a8a4b149410f52b5879e0b2a959cae115862b3c53d88a1151d45b63a2852e9e3f07240e2802889f713ec8b64d7b9af6116478f5259808a062c0ca90dd24b202ec0f49018a55f028c23c509ba1364e52887c215221d4ab62088165044d4aae64390d0a547050c0a580dca4f711b43a49479094944662048157223110fe18683ed087d496e15e8c86a4b30ac486e804512b602ea920c7c50af9486635f85570929481e125816727a147f61f6914ca3bf25348e9c0dd05d5472e2d68926a37f018c02f8226a377117488b51a980a6116c0bf802f00f1429698984cca07b16e485248c589c6231481e94f69cb707a41134a0d941a134c26e8e5a941b2834733519d8142089a851c73907c2428a8b8cabf0c6a2b0a4b3c38f12cd1a8e23b84750c4a14b2340c6d720fe1a8c3528680a0ff501c36b45638ac641fa783c5631e0d185e2b18616925b158c496516b8ac646fa8a2c563228945862b19160a2b7158c92c4c198ac6306289fc56325ad44de2b193229f8b158c7e241a38ac6068a894c563274908162b18204a243158ca4851098ac64c6a510c563144143de2b19420a1bb158c9d650cf8ac6512a85cc563289142d62b194249f23158c7c850a98ac6515a7efc5631fbd426e2b192b2a117158c96046818ac61a025dec56317791ab62b186aca10f158c8ce50618ac646a24a8c56312a1417e2b191ba9273158c49c50458ac644fa80cc563208908062b182009fc3158c82f49338ac624ca7e9c5631fa53f1e2b18fe09f7f158c7e34fbd8ac63efa3d4c5630f513ed611f92bb035538d6739872899e7158c83f84509873177c9204bd583b600da569c8290fba4a2a4f9c5b91c6926de34d834f256a3ef433b49a3a6ce169a4aec01f059524160188904819f0ecc06744d189a211ea4acc03d19e5255e2dd937692a700ec89e453795b614dc56945338a9214cc574494b8b3e1644320494587fe07ea4a1c00d2545250626786a70e7a1dea274c6df224e175c27486a117aa30e249dc7a10f2e198432e87650e5124c63d891208d1727cc4db83df1371175e36f9336887f0e3421f899f06ea1e4c2eb46178d16185a449c33b29191d9636986cb0b4d16967da92128a8b0c5c18c8c86856324c4009894107fe24ec2a2894111261d944a181b500260fec45a82b1059e0bf400983db0b4a16542d1859d094e255c3df89a2928315144ae48938026224c4a24545856224c42a284a705ee251400983db128225522a2c9590026252c49d83f90a89252e81088b492831534842489f8f5e18d48fe486b8dca1ca21f7c3ef05f9207e2fb86fe8f23406437292068ecf1eec33a473388460bf21afc22d0ab252f21aec54f25550ac61ae82b100260fe449d435d916a421c334835e856324c439990870562252c4ae87af0ac2250c39c81b5045a22d406581d10c9e102c009826104ba4184a0e886b103e1e448d1815106ba0dc44a04733a10e1ccc4a283fb00251cce45a80cb00260f6c05890f6856322d484382b10cd2004c167873312b90ac6498875103a2004c1f682b08e6f0f6c86b42b1802610043b388b50196102c2ca85a312a624ec4ae894b128a157439b81b7045a43ac32987b303a621dc0a888d70db20ac466089409037227c40d50878b46008423b9451269e2562841c21d042e509a83fc065256d411e0588818a06707343a691e3099a0f52814ceb103f100969b7830d11b20092808d24f08f218943be500d847e41a40fb4ffd8a764d227fbc0df00513fc61c8916a9fdf0ffc0e193449f6308ec84542f38132466c1798c3084ef16742f085df00d200a2101c7b904ee0dfc36e82029f5b025c9cd4fab8f421e5c3934f6384a6496a796c23300e6180685c8b488bff18042bf85fe9e0f178ca1146cf852a0baa28ec51d29c5005600a86ce9e0300549d44edd802a517a76ac01528513b2e00a94868e8b00543a246e9802a1ba275cc01528f91f6e00a87da8fbf00543ef4eb1802a456a301c0150c0539e600a909a9ce70054a214e6f802a42d26ecc0152211373e00a92d89aaf00548414ce1802a) (q (ReplayFast.packedGroup 6 0x28365068f709f431f2ca584de58f461e643934b3b9f4253ac23e8de496432c842458b3aab87170c8b087690c7d306631084728a4b149460c55c18c4211e2a2bc7c10e4d4ebe88690b88c431884a2b49bda75e26f2adfc9332846004aa84cbcf09163282896c78b22594b5eac18aa294af125c92e92ca94831f043bd4a3588225422515ceb125ad26f646887a887cb28d452089bd14ae0f945154e119c22076c72e526d879249b418b55918eca54d2a9cc34b2a720d1a528c54b0a9229426d8c0391b613daeac889cc970f12b42528c0d290a2e1a52dc4d31ed528f651e8a5b07be29020f2c22b0266155c0f253718b861dbc8b086408dd70dcc37586d69d2715d4a114e139c263d726e3cdc708fa12046e44dc79b8e1224749413789b204da0e9c22f03a50f9611a83e48fb7004c3ed527b85f24dc2462c03d11891b3e33286ce9f9b0e0c7e64c5d8de231728e6c65d24f51ac601f91cc879b1ac41e6463b8c7618e417c82b10b4d3f8613a8fe0a48b08b4922427b84aa09ea0e9c55d03a50f9632783e498ef0fd463b54bb8f6a52eaadec54f1fcd2bfe0098afe92a7174c4a955bbab2a2ac250dca1b1551553634d8846a6db0be4158954c81e70d1c079834a9bb34db46ec4f0388fe3c0aadcd577044d56de09182269a0f341c243848917dd341e683848b17c956d63e48726ab67050c0d54f479ef23a747a393151b39553649b954c9a57364423f8da69a4756cc691847f1a5556ce24584811b29306682f8c18949315342a78a48ab63334c04755af95822a8c1bf8a80ab5b088c28255ab93b22bb41c18aacab53115c78a55a7ab363e8a1e0c3c10f515636ac689cca15f0f8485755a58f861df2ad1d3471559568655e8a611545567e1a383f5062d56760518474ab3702d405b8028ab33151c56a5585ab0a27323efc16f0fbd565e1869092ab2b288c1f18af4915f0f74457547b829251eaac9ca6115d9564653089d8ab1f1e743be46578cae4f02ac6c9df07be272a9a3d34715dd2b861ef8a9a9437286c1f18ae0ab1705140a68028ab131ee43d98af4ab0f0f7c549558593be0f8c4d9558395860f8c50a55318f3654c2ac0c14b028600a29c4c0d1271155b6758956ca45348a47ca557f954639e686b8abc8caf39e437193da8cab195432b87651f5555f68f184cd1f9d3f860058fe0914329d45448add11422b2298ecaa9263a29faabdcf072a25251e5618a9315762a0455c8947156d4c7653588a115492b8e11b89cc8a8f151c98e453d8a7a2b8aabcceb90a554b0610e92c091b3086405388d8a26f3ac489b4e61899a39821e6c3cd02460c5a217c42f011d55de75c92aea44b007c6084b4181a2489259cc55114952c5659b8b39162a2d044508b008d731ae41354f23a0323c8aabac30d21fd55ce85c86d69b6300f46d855718dda17b2ab7c431027154660fa83232a3155b678f8400aad716342cc86d6aa87550c6e7556988020c647e75567a6261452ab2c8c300523ef40d555638c4e1ea26f7c48b1bdd5586162944922513a262b18e89044d557e9c59453216955766c0845d1e81556e0b386f2a71b0f1c9c6840f1e0e4e341e28cf2aab3177437955578d1627129c6c2c7058a165c9c64a078f861de24f6cb1d140e27b41bf89f8aaab42e43568348aaa71ac41a14b358dca05ca58ecb3506fa0e0c58e555184b60e941378964aa9f0e941a3539fa73e1002976c0a125d9553631585a6aa97085c11181a6aa47548c200554981420b2aaa3c5bf2a3d55162df8640aa8701140d647058f6a1c12aa0c5b90b7a16d475747478b821dac87b43d987b21d1ca3f553f813612926fcc14b12c9349669284591bf13eb60228facaa7b05fc09f553b88fa3d7aa9cc30d080154de3729090aa6b1e843cb8728aa671bc44b354d58e8e1d2c7804fc7881e1ea47e394d4aa6318ac374552f8e8e0f62a96c09b2a570dcca8ec79b2a3954a66b984591dfd509ea139128aa4f1874667552596124b42a91c31907b1548630e80a6a79b15449e6550faa1e1ddaa8fd1610c7d427684e87270dce0a223efc0b50fbd0f1e31383c6aa3b18ac3774fcf8e9a3f3aa2fc1f328bd071619083d9039207144bb5449802e51228a2c1ed21ba451400680bc878f0f1c163551ba19e415aa8cc3d90801545e1ff80beaa2b0eb49f155138ac6114aa88c0f521ba073aa87c74127fb4ff44fa550d8d4627d248bc6dd122d542e99684c8aa131bbc3d44d2187261d9439349f19a4211744f855078b32415aa82cda108ba3dfa1dac4e5076953fe373839327b553ee3e090a8941b137c5064f71941a138c7b854e3874a504aa6bc61b29ab1d1c2d343c187821bb42d354bd8a32514c2885491808e4b4aa46c23712e9521e28a857909ea089aa3fc74b0b4d11562098f0708a939462cb87169c9739a422e8d3a9c1f13642718e0e9b73433c6dbd05f20ad34e66df84d71b712cee2408e50964336f423f8db694132cec504837d164134c66988d3908b2392a698c45d08ae34c2a3ece4908b234da377c6ef0dd6169aa3cc2cf116a104c15e83c51186089aa3ac2cb0b3e0c5aa2fd275017a05cc86e54578c4a1ea2853d0a725f51c5e2cf86f28e1b1c3438b87a89d1b3a7c22b8e8ca8a3351422e8e9ea897187c2d35449803e05caa21c4f50f5150a61e280a12155509e1e28226a84b13d40b954238eda) (ReplayFast.packedGroup 6 0x129c7445327895e11142874a118672552a4bfc33f2c3521b634694710d260094b0e886d1f724e0a436d61d2a5651c4349802505f20bdcb118a1f2bfe435c3c1897f264e234c058907d11022894436830d1421287e4cb80b1143d588e4f884af2c43125c4fa561f987a27d2b0ec2f905ee0bc465792d714da263c551958921f5565610c821b20d204640518069009200a2993d59506fe4c9a4bfc3db25d626344cd94b912fd3c6697c8f19268d586e19c877e9f5f3ebc2735619955a2bb41bf8a88ac2f092ca05561591fe1de2447c8ff111d33ce2b1822719e6036c0145613918601a2b08c6ef21dd583e5428ad906fe2a9aaf3c1492019554e04e919ca8bf504c175534ba08a579a988d34b284d456e0c79105a1ba43e27b8cfcf187a4412012c68d00492cf637293108adf13c4af24025804a1a4c2b7915b167a3dc42839383894e27d440b9216a69b534437383290e4d3dc67b884a72c212cf68ad8025167a1a4c2b787cf05ee0ab42538683269a141c4fa88171aca4d4c37390a90e4e171c468534d967a456c17b94a126a5456e0128b3d0d2615bc17b915b094e164c3e892179aa6122c4f84817889a113c2cb8816a2b70bdc5148b3c804b1a4c2b787cf05f20ab40239491017e02f412280970136456c2b7869305f20ab402380bd017e091459e82f705e21a0c2c9841121ba09c40128321064e50e28adc271242e1c9c19f833b03f53c4628a931313d92cf63468b3c9dfb2a8c54983df158535a677e8d68967b580434982ad05f2011caa9460385f20ac43014b2396460df459e4a3189da456a503c76b22d5195e9c58a068adf3c4451887c90ade534437386570e4d15be2b78f1114623794156833b067e1a3417c934d017e341a9a6c217043a07ea2b7c68d0ade584c5188f11271650bc2b7945f05ee0bc417c83db250a583c9c190d715664d34551545f8d1a3c4451887c90ade584ca2982f9055a09bcb0080bf017a005ca2f56139e22558e19d82aca69b27345358aad20c708cc03980cb20c64d32a77d06325f54d7e559935f13bd4a169428970a68f2acc5308aee8adf3c4451887c90ade53ba8c1cf191e3a1d6c78b4d8ba70627622b7c68d0add2f162a48aad07be4d1ca678a9a8caf0ca4156456f9e2228c417c82b10caa0bdc32b82f1055a09bc19f95631b16460cb099285270608cc2a3856f119a1ffc9a9807301e2032c5e28a6aac2707fcac25379a0124de407856118f9231ac8218d870dca42d28c1ca310d6e583c9c190d7154e2acc8c195fd0e6245aab07c9d92c1b435c4e64d8b9e2228c417c82b10cae0bdc17882ad04de0ca419f9563015258346c580bf299e563494282332706151c2b788cd0ffe03bc07680cb00e629b29c1caad06fa2a22942d28513194d4e9a989cea42f1b8c9b64d8ba42e362c9c1560d9e220be4156826f2bdf02f404d8f28aac754ac0ff82f92aa702f4a96c09b1e0954aea389600a797188480240df82de037a788c60b146139865ce8bbb0eb22eda648d55313ed2b4604a953e804b0ac4012952c81bf037c9e54a47a446558c94d4a318d1a1464568446388c628c44dc8381148d2b46b04829f05ee583c5688f111b0e164caf7849723712b46788960905f20ac414f960f05e20bdc2c99313004a09c428b8d872bde1a0c24b952b2c1a0c9c73089d315a22b646488aa6ac1f3c4417b8a28ac1b171c194952a804b011c15880992706009490b4b5996b228041c18b2c9e231a3478885191bcd582e4c68a61132d3c46b0480470a320be4a318f10ac131a4c15648d986e60dc437782210c3a2362b03c22111b158164c68999070625c2b01c09f044d5806b00848909163c5ab00cded090e37a20e2c1c5080157fe50980b1131957f679b848b1be13fb602392e127064e7a484c90913a53c167828f03890e3c0a782cf1708fa3c12788cfed1e21567eacf834a82d70c5c917816aaaaf437405d5279a19e1322797cf3909ae3cba4fbc34324f20d2a345c68b2aae27fc1ee89f6abf70064af148638eb22b6a1c5c38b10c63e523e8d44f2bdd10a612487d108514d6612f9358a6db1e6c370936cabf3109c1e387a8a163085485855f78f82238aafac5df2a250b0616082eaa83719943c080e1283557ce06590628a4b149411355f1a116169aaf7d313089a4af42f38376abdb30c49b482eaabd31994af455eb86e613ec1b84f5b88fe3d6aaf4c0e105d5579e89c85a6abcb1ea478386f2abc7005c0e791bea8d30034a34539b8dde0dca9acc7650c47188c3138fd2a14b42949174117a6b24e3c08c811701ea43e24f0d39b0f3642421b7c21b05d50ba62138425078e27849c282e90f520dbca1355e1823e0c5aaefd38f0595577608292d28fd7014c3f555db88561ea2aecc2e3274d3e9e3ff8fa69ca723fc3d44b778c9e427a59fc7cd25292ca64f78421168a2dda51ece5309a63972261cb29147a130c59f55cdab9a114a594cb29147948ee2d885d324754f464a682ea94ab4a649e8437986f22952aebceb92b3957562668a0caba72bbc5708aacaba3047c49a55cf95b62a9c1f18a1896e71eec3d78b729d5b3ab43ab8ea4ab9b1d3c78355cb8ede1da451a55c9802607d4a3955c783e607b411355b7a34e0c5a8c2c411023e4612a8ec7a12a39047e08f95b6ab8b4dc432154eb8eba3aa2a58c75b1f093dc63d187990e59)))) (q (q (ReplayFast.packedGroup 6 0x523611d948cac57151c2a98aee8d471a8c29555b5819603444c852e9812a038a2b7c61b0ade4582890caa725d22b524b7c96f13712da62ad855f0ac22da200ac0151ce64482a98cfe1051152260ab83668ebf1eb43af53a78f5217b43a253499ce656d27bacf751ed94a8e10a8221254606aa67bccf7069504a6175812923a53e663439348945707fc7cc814514553d460ae94890e2a1c2c8b0401d9d3235d47b6913b003a3d427b1c0ad00da3d8a690d5031a4149b612f93a6a137426c4a1502b814249b22ddc5bb205548963309224967b1f2c59e42c181b20b02367c0e10d9d11ee051847aa6470984991544b84be512a274c15f09d14fde17c93f6a90f521c5d341878702061aa88c1032a2154563d095308e8f1dc43a354058f9a5452690c6e71a414e9ea0293a68d031704340501181364042acbc3f52b2d545e17c9516ac532ddca5f8a6eac4f38e40f081df1b650c4e18a8312ac4b29ac5308a74ac473ac40fe561d85fa586e14182eaac274b9c11091a0ac1309fc8e95603852257a417e55b9abb21ea271cce391de207746f055958c9a2b32abac0b1132555c63c082fca127187c849912eaac729fc5308a88aabf0bf4148941aa25744ac4c9553fa4ea02fc8278316aa5b25743d4512b958a2a9c56b93d52255465617e8291215924a64948209232952a613f82fca11f1f148474e539ca6580ca5453b184fe4c4a735c7951cd529165228316a07712645184d75a76240ea6b5cd7509ae35aaa95c289055953a60b293618dde33024d5c37306e21e549e949a59bf638646e4913b1a4d261614a9312930326ac4c089a507ba26121b7c36f22714c3e125811ea5ef07c40f590188fab15dc3ea51379e42115c79d50f780224c3a292c4ef09da14927a1c24503ed3c9e06585d89dc316ec133882d11d64d844ab8ee308fa3b826c9c4a925ed36167b084571e85356622b8d589b07361422b8d928aff3c9c22c8d82888301141d2814e805b014c493802d0afe11043f44d2d8f8a49043a0821721152fee3b4876f21ed2936b09802885ab08dc16a4a4b829a44da380c7b50ce5150e3db87008a7714ec5aa8543149514ee29d855514990ad61d982b494bb00cc01e8d2c94a70e945fd437994a629741bc516da0b6202c2cc916ca8e313ac2664e4789be391a9dfc09f18214b762fb86710e0b4b7438252afa55e1ea27fbc0db1fed4e7e4b09224a32f1e5c8cb5383823e08126e2d1171b894db63ca94e8a6a31b74481532789624edc2564cb1a77e32c2912c4452ae13a8e2649057244a4cb274bce9709ae3a8a957cfe10ccd4aae6588c11224a4e3a57bc5bb15ee3e52674c3df19d13e1e04580e517a92f765ee84d717e53a6e9558f329aa323fc3bd46af8e821aba68ccd191aa2117473181db1c313a6674d8e989d530fa46e3403793e2350c6c68d4d011616ec01b4d99a19e416a6a8cd7d08ba3cea420cd991abe35f46a888411b21296e52d935094bf154c2aa853b14bd3a6674c8ea89edb3e1c26b8f6c94b7137452d4fb39f6627ba1bcca5306f14aae26e8f38a0df1e5483751dfa11e25024dac9b51c85430670c84811ec1297629d855514b942b6af484b286270c4c8ef506f8f361e841e04e9b89ba134c74d4fed816203b27d9d0c10ce13d5688695549cd71e6c3d087a30781394e30e92ae9af34aac9174a118c3a126cadc486d861a55d43cd83d28caf2b3c55283df15291956312900e8c1702fc0a681ef26c509ce73584e309ae395a012c68d004a21b43058a110a1a142c17c82b10f9223d417b96091af2379439386e304e60ce40cc818f0292441432b865505e209c4894936d128e3e5c69c95951aa636346bf875909364aca69ccde5092e557a4a3d2d72afd1956436860b1af25824139833905f200945088199031e05246f29105064e4e2c69c83d284e7182c43687c91af21c9c17b8273128e195483b84008cab58244a383db004a443c834886d0c161f246bc938b1bca0bdc17c82b10caa2844286850b047e55ec7298f2ba42e55fa729c047017a54fc257494784e60094834886d0c161f246bc87270dc64e2c6f282f705f20ac432a8a110a1623d432b8345099a081400c816108a641742968a0d128e130c6bb427385e25824012906910da182c6bc938b05ee09cc1fa83f3273e0be47f6961e9b1b3d546c64273804a443c834886d0c161f246bc87270dc61b849c5960905f20ac4508850b068a0f5c189949113ea18a483780a5206609cc4618029215a01a26bcd60905ee21b401286d1067635e44b194711c1f383c7cb843127a9383e96b8f969af30be40129609067e41a4194833b07a2524469cc2f12c3d340605092b492bb189c1e5895d0409284650882ac99e31d142984a119a0206b2305c60b10d925fe6bc845d1e5521b6346886d004a05244bf802510da417411f906920ce0584aa5910f1f66502c34983f9055a0cec34a86832a362834b07497f804a0be4158886d20ba08fc83481f92c12011ca9688c2911f383c69c486d8d1a223c253869310da4c9c3e194712ac6543a447c69310da25fc28782f9095e1964349886d12fe4c9c15887c3004a2844ab882ad19e20cec4474a1189e211141568cf11422394a4bfc025035a25fc156532790da1f0c349802505f20ac4156868322921dfc3be897f0b8e1e7c0d69069221e23fc2f693270496) (ReplayFast.packedGroup 6 0x9dc97884a508de48021e9c2ad24ae485a0e2c24707b607144a38345886210ca0e2c33d0da23952053c741265900761bf8aa480370bd407c83a505f2071400e80a70a160d1414f82950b7e1814387871f11ea050c00d801306864fdc10e8a44803716fc17c801b0802103ca8f401b85f216fc3a88e9307a60874a479209092e006c960916d06f233946208d0b175e135c48243d38b7e12b4801936909490d16053801d038a0e941a2833927160f4a219cad521ae2a9a20bca25149d0d160e2818f01f2091c1d280a71bca089c9c5850b003a0d141e9ca4122d10d160a5873b055a31f437a82ef05ea05d417c80e507b60c8c1a2804d2afe350c6c6803f00ea252c321905b0ea234f457b434584ba42743e0956c814f007417c80a704133e6ca2240a7848e007428782f9074a467c31681c5031e0bbc17a80f9014e1714145833924f64c4c544820901aa35dc6b48d8d2aa2583cb0c8345081e2e7c50184dd13810d1617c8227123a07240518ec31406129437d96291382105c521420982860ce4193850f031e13ac104840f08664c2a104c4f109d6171411383d30b8a4204104955101460d14219cec327aa280c2fb8f7487a71f54a8f43c3943a35d21a2d37f090225fa104c017089647b40e788ff0a51029e123801d0a1e0be41d2919f038a063c17782f501f20ab413a800b044e06cc0a5820906860d1405382f91af22c442824345855a091c28782f9233e05d407292572a02319c033834d2a663a741bc90c116763aa4417882d0fde222c43283890df636a40008a1d1235082609583db06463fa43f383c31ad22a22053c28512223ae442d401d838a063c17a80f9074a091c0ba80e5014e142c00e829f052a1824302834500260d0ca0384cd128e0f4c10480d51bf20f5c207800b27aa10cc74c93291ae90f5e1238539044d0f4e4a38013048e05d407283d301aa352c2bf8df907ae30bc5ce85b926510f5e1238227014637ba1e9d48f092e37ba1a2c14b0e3e1c3c285818f048e0f6c10480d5030616a411392d92ad9060e0c1895484135884a47401d814e071417a83a527160074193833907a64f04707401d8a161bd407282ad18fa08249e08343128e133401b89f11b1a354c6bb81e10eb2007456d420987b63caa053c1c5031e0bd407c83a5048e0be48cf850f068a0a7c14a8be12626052c05388bb13ee089c0e4896507ae0352053c50f2626063c095824707b6029c06a8df9041235fc3cc85a9881e1e7c3bb8400841306cc05183c31f39029e1ed814b05f22f84a5185ef0a1e04ac123817501ca10dc2ef84eb0b4e16a44508d7f121a029c4b28447160a58641e190d704122abc80a8aa4960b002c8908c2d265235aa450c3db025606cc1e1960087af111c25643458a1e0e940e2818f05de0bd407c83d7068a0a2c98988a1242e2a26ad795a0944b435c51f48a18a1e4c4c0c78345064e04ac2758a25114206cc6bf8bd3091632d2512c77f25ae568c78c960f1aea28745e2854b1449287622e8f6c91430f0c77a8de1091a22821e1d60f2c32435c1e18ab09143359c779845d27c10d160a5814305f2467c1238343055a09d40058227068a54cc29cc0a313e90d160d98275001604ac17c92571af20f3428287950f421de41028c87068a4b5cad18ed12c1e35d422e8b04868b0d1486b85650a7213fc50943d782560bd407c824705f20f6c19c8323055a3fa413a800b044e06cc1a290d715622a9c1e1d08914250d165448aad15da080c55e81d395d617dc57641c585de03e41d2824705f2502c0d390692a9639540b181c5162a074c14f85bf0e1e1c7ca8f8e930695074e7d595f7055a359412d85c52aa254849d241c5874a091c72a906928160bd40e28345069635e414f938b27820f5c50684c31f2d07161d282471caa069c0b381512a96502c17782f507b6071414f86090c0a1c3caa78261099a4b64200831507863f148f1896103a5071612381a702c639549c588a1285e0712450c2471caa0f6c0d3816702c60be4156954f213a13343e08a0d15ae286456d8fdb15a9074e0e992b311422874842931cabef4274afb8f90a8eb028408f83c928e914765498ab715022ae428e8abaaa7739ac282459d82c6324c229859d199d389e51b8e2725ad4e267c882ac96a3121ca9d4b2f843244e2595c5bf2a4d2c5617c8f9b25fd2c469b68642960b570c4f84afd893214ba0e9c1d321ae2c4458a8b2b15fa2cbc51f84092711074e5988b51160a293c5af81d316c558d697f84a4a5ab31f417595e9277137be6f792d4911316e44444e19ab86387c2438e18ab87122c2448f84aa571d646a9406980d255b2268c12509a14b8e3cd87932b851346051852309a144fe2cc85910c1a54aa7b3d5f51dcb31f41564ed1ac6a3b420e9c0d103a53b4678a8d6f08b63bea0ded13f063207ec0de8391062d16ae2d885ad0b563aba74ec91d0f3e4b8a067ced11e663b947bd8e9d1ece184c0674749a3c6412c16587490a5150b62fb942cac6f190c7cd8d50ac6b298429c55278c8230c4a934a458c86252c6188a44a91b2ac451188d515d94f36113811f20551d4e3358752861f0c3ca4649a7861e4f3411989a6ac6706fc7cf8e512b814f36187948d13f514e69e68538ac63148c23a4d5f9ac6121c6af4e4f890e11fc7274269906209a2b17cf9b0de64dc2b16c18710f5)) (q (ReplayFast.packedGroup 6 0x6c17a8247035e20240d682f900fe0cac0a5833d0b3a060c25483d100360bd417c84ad0bde0de20c1c01b074a06b40a5824700fe0cf417c81af04ba167419582f51012060c1e8c46f1c4d060e00d82f5095a55fa03fc25d074a006c17a85ef048e06bc0d682f90296167403f818309520f44237859b946e4b5c3a187c50ef10f4600d82f51af60f420c1c01b048e0bd40d781650306166c237c46f2609166e54489e125ad060e00d82f51af655fa03fc2f9048e0e9400d81af04ba06b40a5859d053e0bd417785ef00fe0f6c0c184a90b3516760dd8b2a8b37006c17a83d1095b4c1400d846f891634921e8c2f906f32ad450a8abf0b362a8a0c1c1ad07b6052c0d78165202e42c425681831b9e0de41ed8a5b08650de682d880b227e11bca9a84a484bb041400d83a5035a052c12381af02ca405c40490b105f20bd412e8f672a26324c2ce833f0b320f5c3958db714b6583c7ce425d874a006c17a824705de06bc0b2880905f209741bc82ad1f2217a47cd83d10f961cb21e8cd872b5e379a1bcc1ad10120c9c19c833f1b0e1cac7138f35158109761d283d1003606b40a58247055a09746e7807f05de06bc0b293a121620be407284ad094a11bc1bc8f4687a30e9400d82f5048e0bbc0d6814b035e405c40490b100fe0be412d955104e20c9c19c833f095a549c1e8859f26ce0b1c667846f06f2288448243d1895a36dc4b08b87094a0f442378379120b296c3bf84c31e652286b1595989117285455f8aa3239e2ad23ccc7c5276d18be78384528c1f004c2e496148b533a548bd8d228aff381c86045278932087e0518527043d15b626683468037021400d4565a95e3fa200dc105003514e66c08f41262a3c92294c7690ede57921e7c21f079e291a0e7cab715022a8c5608a15122e2b0a053d333069500de9aa866f12c1006e17c801b006e029c254850d1f86528caa289f4814f00dc00d80f9048e0be405381cf0a160bbc61e85290f4e103c1628017241246ca298c62f194914a60c78d7f225202841e795d91f89073e17c94a305de0b1c164840f014235fa053c0370036097c07c83a5048e0be40d390692a9639540b395f50e320a7c256804b1aae02943c084a526064e1201bc01b01f20e9412382f9006e3ee425485771f8614a490f83d71862190c4a585c3014e14c47de8d7f014250a40e783cf0ef514c6a0581a702c2567a294c01b006e12a47e189f4870b18c4164403780360be401b83d7070911ce7ba845d1ae90f5e2e28c30870b006c177961e84ef14c43ce93a682a32ccc86b8b6081ab2d8c86b8b36806f006c1778c3d01f20e9412382f9055a278c01b850b18fa12b42529317233a576201bc3a501f2006c17782ad05f2091c4f18e550a1e063c6bf9129284e0f240e487e72bb22e1a00dc0f9074a0be400d8fb9095214342bb803729462f8417a829f2a8a0354a3589f508e611dc00f9287213103562548fb9048e543c4fa847308ee55f40e58401255a27da01bc01b006e15dc28684a9074a3ee407c824702ea0be407282f505de467c0a8862d0b8605744a58f9b04ee0354320832b20b6364c216833f0286183ca368fc1055a09d4005962f1afe0d340e780891b8e2cec754803f104e20bc416883d0fee21941c283d7157e285455a8a370a510f5e4f88d4d1aee02cc1ee82ba82a30be4286919f09523ee41238151067e171c0d390692a964ebc1d186d71f9609bc19d8ccf229230620a8c15105590f0e051847686db09d4005940b20d23e420a8cfb904ea31f4254921700932ad453689f508be162201bc01b0aee14341d28fb9048e0be4177919f0092190c7cd8d9301aa00dc2e283391aa100de17c86430952252c7dc824705de035482d8cb10ea23e6c17a817501ca0ab439d82750016371c59d803f1f2a20bc3f783c31b1a00dc8b08151255e35dc3a18ec327aa1bec7ba40378de60db401b43c3956e00046ba40379b8e363401b8ee10aaa0f0a0a8c275001645841eb40d59f36252ca0590692a961bcc7c8916113fa0ab2024c2f9003614341d2919f05de0bd42bb84a91f7203e41238151031e14e414580490aca03544fa95d71a0e35fa2b2c4a91f72205c4fa453985f20ab463e950f242e2afc50a8aa314da4b5c8b8911c82a33ee4a0581a72a96058495e8151141a2adcb078d688a53193487a45278a4e11e21eccaa5142e0f7454a43d78ee61db4a1182e7255d0f4e98988f50a1d05466db910d2a35006e00d82ef05ea03e41d2824705f205442e1827707a60cfc93d8143065645a400986d10d9a1dbc3b490810a1e3fa41eb820905590f5e13a8fe1001610b414485250a52578a1e9c2f90b86091caa58e550e2a1c2c368951e84ef170c3ba833d0802238ca529069038b0c941ec415180360bbc17a80f9074a0be40e2801304ee05440c7833f065612b41e9850b0e2a1c2c36587190da62584156827518fa002c2528d7f07ae45ac29395c087a7143cab58fe929160f4c5444151874a006c17a81c504ee004c12382f92816069c72a815102c6059c38586cb0e321b4c25689611f2e4b5cad191af0aca15b468c88cb10ba14e4145826f2aa21674667846f08e217b476a453986820ab450d8a0f05fe09d436f836684ef004c17782f501f2091c17c86d10aea1b5472a850f0656063c0a1814b067e3fa454484ad07a6528c30686e90bbe) (q (ReplayFast.packedGroup 6 0x10c450c4a558196193c7964a45846601cc3dc83832882436221cc0cd201210e43fc4a43a28621d2515cfaf298d289630e927e91a323444fa40d18c9e401c06891509447462cadc4a1d8c260aea50bc03f1b6121a643490ea8fe74dcc3f94a13847a2b8a507caaf00360be4a4e8a8a8dd3486ca5185bf288a1ba4a3b49fda66a27624f1c3831565278620885932a1127065e78489193125fe2e0907e92cb1e5cac7495da4123b9248ec5bf26f6511248bc28f054a0092482c03123d12376145802491171c64340436589e60d920aec54502b91a262fb8ec28a8b1a34905415d8552057227bca6714fe0c1c4c4415d854e0572071c05701c50576a788545017e13dc2e1833706620ac41229497249e1a2438e8577074a07ec0ae821b0ed222cc44585149167250c2e184b10c863e6c9b8936911661292344c0bf10161a248ec488b8cf618e41e045458a8a13dc2e1839f0d1a30c48ca454589ee170c19b8335063e151438e8577074a0e7c0ae86cd0ed21454158868d05220bf4025894d0f520f04276861f02510576346815c8a8b13dc2e1868d254e0bf414885450f8a15f410a95ec8a8b1a341d3815c8a07111428144f789ee1514445838d817e0ac43468643096e252c3e283ff0af258dc8cb936d281a07ec2e28a4704360d24a9f838d22c5222e27b868d101702fc3b9c643195212da27bc68d09ee294c1cf82fd0ee619942584773873e13dc1d3838f0ee612c417e85792c060384321894b1f3650a4a1194e5044d1dce1cf829b09ee15142bb83a7071e55541a484b12c063e6c2bb85790c3e4284a3a952d12ba089c48286f289ef1a3427b470580e63daa27bc4b7073e190c65487c50e0a190c1fa876d0962252c17e838f074e580caaf86652bca412ca1184f70ee51c1614d8643211e32a43e284b1074e1c14b0145458a8a0114197860b28c61a3411080bf096212dc3218f9b1952465cb1a45458d1a12dc1cf868d0bc60e9c19783330a8a0e7c34686431952423c3e28705981a1c123b9c773195e382c55b47738862166c70947058ef61d0c2a08a37195e3a6c6e245418a824eea2a2ca530a8a1a341cf85e3ac0612c22d4cd9f151d15162bb8579033e0cbc30f91b1237a1dec3a195de88a351a422842d589e6145a0c1c3a7009901fe3ca9134809b0aa40c1810500fe151417c8643065e004c0a682ef063a424c4a583330036039416a84a9255644948328a2b009a15fc6e385a9156e3be46ba45a98afe0be4218859b95ae17dc56c454580fe0e7c0c18333063a0cbc082837b05aa0be47cd8643003651a431684a925562c4c17790932102222c6bb854194063b0c2fb857e80ff060c03f8109065e041419982d5095207f481189f480ff060c19781050666006c9c794690efe0e7c16a84a900fe27d492e8b1285ab0e7c16a44ad895a470c70844ad9c8237c40ee8f3283070aa40c1447b8f1a3faa061c5e301850d96032817283070a6c1b28183073e15021b2c38f05ea0bbc0c1837b074e0d920c1c2f908f612a414d818305de1684321908f0f8a0934316837b071e0e9c1a480f9023e425c3d490d10db2283417c8ab715ae4b7456c418385de11ec17c84a90c861dcc9db87511f36252c1ed862d05360e3c1d3839f06323a4c1ff81830de613c42768d431b1a32c45068ee088f712b423d82f5053615061d382d586f60e3c16a44ad88f61dfc14d82f501f20bbc08281090b5211ec25681ff2bfa166c21895ce895b12a417c8e89043215dc1c783491eaa047c9e685450e0911ee23d82ef05ea0e9c1ed837b071e12b223dc5a90212041417780f905ea12a41ed837b05f20e3c1d3831908f6202c8d583ff0a822ac45788acd294e500a2a0c4a905f24edca1587ab27ce070c2a089171239150653b8a8b15962a745798ae50dba194c2a088dc922f50b42fb8d1526ea3d72405c79907b610dc17c897f0802202c7e78f71284e13e495e480b85f2259448b8235083221fc452880b138250b431a8182938329dc8838aca88f712a42bb8e89271a27d49f3847b0eee55a4382d59d13e916a62d4829b05ea1c1216ac01b05f2558c4d98b451ed60b544e08235155927064d98b4505aa061c556887b16511c1608281ff0efe01fe90b807e8b530e3c14d810505de0bd41d385a906f60d922d4c4a90e760f6c1bd801b05f203943828d87156a0c0455f8a6d154616a468a845f25211c1625483db05f215dc90b8ab5157e2a8ca01950f22e112b6b129563095a2a2432789b30bee2d2436e87049367564c558436587b6006cb129563095a2a2432783650c6a4d1c1ff8763291a17dc5b88fdd15590d961b290f3156125fe53c8ab115e2288ca53911c92cb006c17c89b313ae277c4ed90e313a1255652f8b6f1431251e5528f491551247655a917128062a8a48bcab3155e2a9450990e3155524162bb944286032b045408aa30602273a441c4ef1b6d202e567910714f51de691b8ab28d571ddc83b8a548b3b1884069453989ee179c35586f2895b006c17c89db15d62bc44418aae88df41542fe425d874a4172042c95b0355006e04281050036052412e43d189a63c2a1bcc36d0559097600d83a520d250aa123c1612b6501fe17c80e522e24b5c29c8e8a803701fc00d800280ff041c082807e8307285455f8a6d223a2a8a03fc01b074a0974123901710120a7c7b3825d074a) (ReplayFast.packedGroup 6 0xec40d69043234e46ac00d8b9e8283143400d82b11b2605040e0840f1afe051c7fb84ae9b2708fca0647eb85be0ab21e7c71f0e1e551a1b5d1171a7e39ec3f58e84823f047caf083cf06d643726b5c5b90d8d359e0ea91769aaf3ae42674d4b845608bc4e64d3d8b4e253416047118e221452692c7bd080a0dfc36e91f7127d348e36883a728ad3456780938a822f1f9c08b46458b86186c8b544fda0de13f230dc61b0c89339610a822103553386a8b951880db001c0368fd69953007c00782bd23a53266b03951d06ed324e271903c80031a7c0bf800098ef17049354c7583b628525eec1df02710006759800089272c9c9458b812426124c9374bd385fa108c15643fd87fa3bb42438ee887fb1a345e98ddf020a119c32183fd096d2f4e2448ee8978b010c0ce93c6973f010496947e783321f9a569c5b124c6116c5694af18dce515a4b2c1f508cd1f9e00d915a80cf17ac03387e708a5258e14d8b2892831a341eb4917820e4832481c0a32a4922ce6d1845d1f011c0e7ad8f7a8c07004c3e086050c125852215c0ef298e269a1e7c029050a0c5a089c64f168501361518916804f01343688026809b22cca2a402791665154089804d079e259401384a707fe525c56c8acd15ce2a7c7fe8a788227044c1ff896282270f3c6548579009a0be458986b7004e0ac433488b30f8a1d440e88515173e250c215897907fe1b546709497287207ec3be90110c06250486e936304361cfc47f89770056317457885cb1aba4e0c012837b170e36b47948f95105e20b4414869110e21f7408983eb046a1c0c48185fb0dba29144c44b9f809a5062089c139026a044408984df1dc52dbe2db922896270ac4008801924ea40a24b2c2f1079f01341e7941888d34b543c0442b91662c4c23443cf91660ffc4b28b6f009a525c3e29011195215e40fd821b094a1df48a483cf07fa2e7caf486d508552e7e5b784a9009a0ffca4b87c511661df44b29011195215e40fd821b094a0ff415886d511fe11144f283a105f90ff65b784a911661f14654877f253241dc3bb83f707fa2c4c5238741279655c424f95c72c3a4bfa5c3ce4f28992dbe258804d07fe04140ff4b6185fa2cde17282ac962b15e402080ff203225e40c8936288971ddc22586e8962722cc02687c50f3e420c19d877691670ffc459494584b60bf414593d091671a3402681ff020a12c41c6c04d195215e41ff81fb043a086c0ff94390952129c4a288b326c6011c1c6834a95971e04af48665284231f24a2c04d195215e430e8f9f12890c161a78c74809b0134589861d1f3e32a42bc87c50d1a2c54a33830503fa0ff43b6904b0a8a0bf44a58b3709361264af48d7f210e089c3d491bf1596521a59bd3bf19622cd64418226962b0134589801b095204141ff92aa962732a40268579162612a4811810516292c4e02683ff195215e43e294b708d21df48a493cb0e7e3e7c0fe4af18a2a39ac28292b92bb524466698bdc900f0a446b242098d0a0822374d38b0eed112e39f873d1e010136654814907fe013422589e50efd112e0a4804d07fe32a422585150da229049c5873f15c5112e6548149074e1452026d3f107fe32a42bc933915e2004c0a687c50a0e2cdc2258337166a51543bd936d2c6e12a44af879f0dd21414403804c88972cdc654850727e20ffc2bc933915e2004c0a681491626090c5b084a912be24442258b6f0f4656b25b7c6e9044e3eb43efc59316751ba600987df1f45112e1ff8ca90af24ce4009895f0952141c3e284f30dd21dfc3be84690daa089c47f844b1d611ba6a2786e91f364b2c1564b6187fe2cdc5a28ca9002605342bc933909623fdc25284f3088e588c905860a968b1e843d3919726e2259259bcca927e20ffc2bc933915e20be42538b351222090c59b49118fa2244259bc2f9166a32a428381490d1a164c7824b35866e0574a2a4b1387fe2c4a594c29d11b92c4e19f87c50efe1dec39f94ca95e31f1490091de93cb1b4428a47d98e821f1c1fe877a82a305440ae868d0c861a340a887d9254e0bf42e285c30f8a12c42be82110496279414992d12bd242ac63b930293cb170c2df85c5055a09fc3958af08fb31a340a884b68e4b48fc7724541808606aa20bd1a10de5054608491bd248246f42e285bf020e2ca4156827500160bbc08481050b861cac17a87250d1a163c0a88b35121a495c63e95970de23a4c2a041518b8a16fc156827500160bbc2e1801b0b2216340a88b13051251a407941518b8616fc395801b0b1e18b4acb8a370ec61f640a8841713ca44745bb8b30966b16fc6c34b33a0ae296a595c1e114292ca608385c30006060a392c68d0e4a190a588c1f9065e07f23b9c10703051c9658894190ee617142e185bf0b2a1644594821d037e070408381eb26da1c94026814d12ce27da594cb110ee6090458ac3ff03f92c4e1779388962304143b9404b829a012a3b9c68d0ee52c16a0d82fc95e3164c3ec4a8f8516041417e927523a512b60ff84ad142919e61548a8e8c731f0c2e087690c7219e49bb95f095d70ab40c1873295cb006c28684b695c71a14aa24acba1522cd254ac57d0f9e12c2547c29500492a2e2b584b694ef535469049318f6229dc4984a89919a082c8654a5f94be53ea53bc20b2325297e39e873f1e0253fa50cc2350db60e0c4814a15942a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54f4604446b801616f4208840d242a2c744e0430980160604131827500d6009401f8309091222ec34b8be10dea480c68543058016172c2ef8305231d0c260c082630822002c13a806b004a16f401f8b25042e0874206834b11760d0c09592310a62000c5f0843115ca48548bd8a051ec6054c05881fd137506065928b0f053e2f0401f85bd05520aac0c08f95105a23ac2458323085e2fcc5e5869b0b662f920c0cb25161e2f0433c89110b7a00fc7ca8827112e214c419883d06460f6c2f7800b0446085c2088413081a0c242df8dbf1b46039472d8cd317122f2c5e48bcf17b24ca41a78a0f122a06043f98a7e8613002c6428bb7194211641a78003198e463c82985850b0e33b4184811d09d6132c004948f0a36123c24b846b19b5244688b8d07043a400c321894b0eea430c832891097830a7c5928bc109123102587cb0f053e023c610848b1895308600582ab053e2e4402882a9185a2fdc923808f164a4a3c1118217082636fc6d18c2701ca095c3f49268961f0a7c58785bf1cb656c2587c5bd053e023c136882f0fde1a4459282ab055216f4005950909162edc610805102fe221c9348431161d39be00d920d27ea02a414e808e9cdb0bacaf493e89cd713ac9434b278df62c9a733ce4d03ba37fa0edc1db1c8a36f40f08e64876f138c2dc83b6911311744444921892e403a444c03d09c62222027c1b523ea24847d2891f04ae013c1074df789d614520edcdf703be076c70d4df79bee077479e468b8d1604cc2614e6189c6137c7be4889911253da72dc61d1849076641e88530d3607622d9c5b309ba1d5c3634df1846e2d0a13ed3851be109e613c800704f9393e1d3872a9c83169c47f91610ef9389e23f8e2680eb4844003807484b3041419940ad815a096271cc683096d389e2438f609c27006c17c91b492cf540c4b34d3d804234f23f3c5ab0fcd269e2d793c890f321e4a74446981c211a22cec2250b39182e2d5860a92eb16ac92c492d8b5624b24a8c5ab12a11bb63e289748cf30aac33c45038dda140a187c9a70ad60c3a708c0a32c61048e091902a9c1f187c85042c18cbe0b020ddc2f9037502e602280b91c1707bc2d58e5a89d313a48ea4e07882657423d1c7a3290d0c4e1308312946328c4a8d4df980264d2a6f8c40d2bf1379e00996229bbf16ac8824dc7802658526e2c5c32b9518fe17c81bb1f82420431f49758e821dda4b3c6e712cd224e544911e8ee708ac116822f12e9199e3a183f511261dea0ddc1bb07ef054461841bb85de06ec90f86670ee506ee30f82c9037644bc86483f70cce006c9c793028377041c0dd912f0cce1d0c1fa8a4095d7589c71c8de903b638f20ddc01b0a323714333912f0e86187c1648017243e1f143bd934f03760f5c5754dc5a25e187c16480a1265d0fde120864305de466c89783f7209936fe30f921f2621199e2e18c308c3318643334db787b607fcae747058e0a582a54dc23b222610aa4ddca3f146626ec1be94f890d32ab45778869153536c68ff94c69b5356048c34cb5a086385c3154ad395a632d265cc8ff1f7d2b4e65c810515a506ee2df81bb1f364da4a0e438d8c8612c425b838d195d32e665c8d9315a72b4c6df4d9388ce35ae3218d13804e12da687c8312585338637e9012920b116c4824cb98d1a32d673684871ccd2ca617c894295a71224733490580a600c44828f95124e44ec5698233104e1ed47fa945a951f0d3c1fe49c38082518a179c047237a119c2e282f305362ca49b48243151d1f8604d80470fc10a5e2e98051006209ac413883304fa20a43ee882f0fde16c422e829700ee453c90a87b513852ef624b92708cb319645de4c7381624baa630c1ff1429220e3538882901731f4af4941725a91ad66d384591e9d119634d8d6b0eb252c212cc25908c90cce05f832706660ce419f82b10b5601140f481ef0292202c13886b5276a0a7c145829d004a0bf494a94c30f261e5c05e809501364374a24862b18c213e403f85a7273e12c2630c4a509611ad6178828b0d6a07bc63087970cca15f42594c61856239bca4882ea90171ad4199829d051600944054a4bab1a266c0398ac291bb05b41b846b5853a0ccc19c88dd0d6a249681a84b68d6b0ccc35a829d11ba0bf2412c7c921391ad602280bd056239bc04c86b50f3a209235ac099056239bc35a882585160baa35ac099002e07bc2d581e9056239bc1138149064e0ccc19f87a10f2e0b9c32d943506e6292c13884ef0d6a25123cfc7cf23b116ae94b800b04ea16ac1548611855600922d5c0a9011a16ac00582750c22488c6c9879f043a103467083428c230a7401245aba44619a46c980a905360c74153924d065e2094941858b07d216ac3088d0f1a262dba2d5c5ab0016174c415882911ce1f742fd845d176e2e5c7308924904b002c12a8cb9185e32cc6398cb518c22e7493185b10ba61a6c3098825104d344e68987591a1d364e19f81051b26368e15586792415364e0058275008a000c19b82ad033a03f495246118c22343a5fdc71912fd14f68c18ef71de21d5c77a45338a6614f45774a0f85f2283a471c7af0f7a0f9a38dc2872c2118e62e1863917f50f3e2df88e3079e1832257d36b0b821a9c49b41418e3612bc0a4814107e651ec1d482a506951c6e257814902821c6c5cfc2ab035912be11f81490282) (ReplayFast.packedGroup 6 0x118e12785e4873b08cc891436982ca23d484a94f30dce42541ce846b06d20ca4a62436988d6528447a82870006118c28586e708d623d423783690e321f2400d82b11d1e1b4c49b943d02ca348431084c708f5146e11f93f888f731f423d44c7842a4fe223dc4a520d911be373839d08d6425419594c488d723d400d94a888c7425419286e711ea0e7400d94c529510c6e11a831a885f321c17d912508272854457877888233634a958d76881f2dc42fb847a838f131c0e3440d8d9a1b542d344038006554cab24349800608fc99b4309800606b40419564860b092c41d42d3892e205a0e2c1c508010a86150834885a3137456942bb88b24f0a13cc2791c8a121c72142b582a2396a13cc2791b6a09b6346826c84f31224721426d820a364a0c1c003030509ae00986e7297247244cf82870da61b2ca3f42578036273a112c081034d088e119881123190876aba8a14842f000c98790f683c302040418f1e830f061c93e89d2830f2c8c50541818bfe534c472415ba2de4ac20a9c1870ffa03ba059c5b72429023e3b993cf12dd023636e8542801702040418028800706040a9800317660a74005808f0b562fa2005c003030202ca001c00b054e000c0a983088007002c0018153011e16ac1538b888017000c00582b5001602a4a84800b02a60aea005c0030302002c13a82ad043a000c0ad800b0ba602340f0858b011e00fc13585ab104e2fcc5e58833069e09e20adc0a91a0d000e0a98003053a0a6c5cd8339171a002c19d832117762e6427189b682a7000c0c0800b006601440a9829b12c6482c07282170166117421780770fd21fc4419888d16fa0c840ad42178006054c4b1920b0302023410b810517d1085e072829b00160144019845d085e01dc3f487f1106622345be815b80160cec19c815b151e32920adcc930df6300a0a9c0030302002c0a9808d03c2023c2d58be917e62f2c22e87d7065e2f3a0a9c1810d3a002c028803300d6000c13a80b308ba054c07280770fe22234156832f0662249c5fb8c93189d054e0c0869d000602cc0a9806b001609d42098bd282a7002c22e85d30cd217ec24588e51062498c3468c4a8167122468140038302002c13a8305000601ac156818104460c1490f800300160144019869d0f4e0894201840d06f6085c0ad8b85196631b4622808b04da1a342c08827105e0b4412b87f722c603945ea9329016608ac0a98d6682b7088c3168305243e085c0c0800300160144019869d0f4e0894201840d08ba103c5bf8c2f184e022c346916301ca006c03b922b085e335c3f487ed05a20b4c41982570fea1c045be815b016623dc6a581d5041d103e005845d00a23be4072815c842f060411183050006002c02881e10b16023c2d58be917e611748e5868d2525000e1118003042e0aee10e8b9a856b023c2d58bce843b041c2a242178302088c90f8003042e0c14316800b081e100c20882a725062e745c88b79172e09ac413882d107a21c410e85ab063a2e245cc808b07660ad453e82bb05a61a341ad8615153a238c805421d860a2e445ce8223243e2e5c0c0869d011e2e347c38544842f2ecc1538c9c8007000c07285450445000e182818106f6002c13a840f082211bc00182171bca1aa418b801100324814156421788221034235897280070604182846301520dec10b821d082210340ba801b0a62000c0ce81f725d648c4207840d1bca1b444c08c2f180e04fc656446f860a06041bd846f0a3614c4001819d068114c60c08d6c8a371044206928488df0dec0058275020e0ab2235c01b082210342c9446386f607840468342860b088c0c0829d0536258c90580e500360c12217c051006616bc2e9845d08dd0c1690f85c50016103c208840d060a10bc6598c6d193a164c6f2833f06523074640817f069e0ecc4f5442f801601440198411081a16bc2e9845d00ee1fc432088e50c3a17f437a859315f63232182c00b081e10442068b9d17362e5c2c98de506522e641a788208447060410b821d082210341118305053a0a6c4b1920b003610bc5ce8b9b0b26118c6f280a9067e07dc63a8b8c88c710bc0828b88885f006c072800b0ba616bc206803300a2117403b87f111ca17f437a810513c10c1600582230ba60c1404681e10b16023c01f826b0b56209c5f98bcb17de1a6c23f920f25190c1601c80a90446122c625826b10521f74217845d060a2eda217c2230b5e002c2e9803904d602a441487dd0bf619a4182920b061203949ad43058446002c20682a71942000c2e985af043a1044083920b0cd217e44d386f5198e164c02e819d1cde076c50a4223830249ca0a7d0f7029d078621785ab011d060614f846b0cf20c141548c2d0a3606045928be1185e002c111840f042e08742088413081a07f462081e108c6006ca04928118520d3c5198a39145e25f45138a3b076640c4424941488d70c1433c82a90302146c23588bb0916252c625451b860a0a7c2c5430583022c941318305085e0234154834288d71c64001430989122eba182c2ab060a122c2408bb715422e8a182c2a9060904d60888134860b002c03585bd04ea1044206802509160c242e083051942000c38c860d0bbe331c22c8b1d24290c161848003001609d40358025164a1c642de803f1f2a209c4198fd117c2177c235845919120c1491892811976)) (q (ReplayFast.packedGroup 6 0x1cc1ce911b030907ee31387ec837b0b1c13e87d70b2e167c0b2955a8357190c4a586d107fe27da042c1ab010904de802859707dd02160fd84a7003608fc04285090aee04dc0de81490a1a080c0fc84a1154255c2250c149040608fc0fc821b25762f541824203847e052410181650f4e3ffc41d420383f6129c00d80850a1a14240de8577026e080c17e43efa00a1c5c507420381c21e046069005141e198c38b41fb803612c417883a50292080c95d823f03f207ec12ecbd520d1080e10181ed037e05247ff83a520cd080e0fd8085026e052411f801b096215dc013882103464ab4113802502c650342a041fb8292021411f821b03f20884584825c83271ea451084a10962196c0fd4137810a15dc0a48509047e006c0e192cf07de04dc0c981a30f4e080c58989e0840714ac24d86a2826f052404292cf07de525c1ed823f038615dc0de85090a1a009c0e8801b02ea2c2493a940b13c214b429591e30caa518c10284a70056011c0d5834712fe0ab413a82030c8635747118f95105e1a4409b956f1a6104de3219171026e112673284d31cb104de26f81371edd0fbe3ce92cd21d107ee3d29341099507065e4844d0ee607043a741bd810a142411f81bd0436127c5e441bd810a142416985770292009c11f801b037a089c0fc88e30ac607ec0d188e502c2129c24e851f13c211a429583ef140906f604285770a12009c0e081c3037a11343a78772837b052410c823f010a15dc28480270382070c502805d034e0b4c28684a70892167c31880270c8608fc0a489f5037a27aa224c0850aee142401381c103862814224849d094e0864169850d00360ac438085a70c7a24cc30a89f513d705244c082a08e0312740a48219047e02142bb8509004e07040e18a0500ba069c2868591206e0e644f545418e021d3ca9843a1927e4e0495443498472503a0d5c7d30741051e65a8764810b2f2c0408bcb047e006c54a8bd9010a15f43cb879f254e0ac42a0814703563ed40b080411dba00a42528099172d051e00d82b1028e062c1a44085847e006c158822100ae036c0424bd9854e2f2a5eac01b0562020c0408348979f006c158849f00ba0d225e5c14926f92f262b1844e831301cc11988cb119a203c3ff818904160e7259fc3ad167d15060b3823f0692150480b4bc185de29c2542ca8506fa274a58bc37d162d2eee1e2874112dd2ede3d791d0830f0dec9d881868c731dd40098638976715e44714baf9cce3d3a5d1c2e705f92e7619c832f05592e6e83b8d229733198c17e4b9790160bf2331c6632c352e161498b8497230bf41c79612971b2ac44e68aaf1b3e29fa5c4ca15045e08b44c64203950a11bc56c8203154d2e1662f808696ff442c9684b798de60f12001c0031c812dc600195e09107000c44146598006196259ac0032a49047e001811e879f000c1e74b25800632e231cc0030c712c8e00192b6963b000c97b41178006045a481c00312052c560019552961f000c8a244fd800613f2322c0030c890ba600182e89613000c58a4acb80062b2a511c00314452476001891c9117000c445462f800618ba13bc00304ed2bee00194748a53000c294456f800615ba550c0032c652a760019560951f000c7a84a7d80064e9a523c0031ca528ee001952c8a4b000c2924a39800640ea519c0032aad28c60018d989423000c5084a2f80064e0a513c0031461281e0018a069443000c93c4a0f80064f2a505c00319e5281600195cc93d7000caf249e18006546a4e0c0032be926f600195fa9377000c9ac46238006188a4dbc0032b81268e001951e933f000c97149818006571a4bec00313791886001862092e7000cadf496f8006306249cc0032b8924de00194228783000c1e04933800655ca488c0031e4523d6001955491cb000cabd48e380063a2245dc0032ac91d1e0018746915f000ca89489780065442424c0031afd20860018b088e1b000c386472180061c8240bc00326ed2046001935c8fef000c84d40f5800603d2340c0030d01158e00185628c2f000c30b47f5800645aa3f9c00322c11fb60018fc48347000c0d147d7800644a2102c00304091ea60018a208f4f000c86e4779800642e23b9c00321691c060018f908d5b000c8bc469d80063f7a33cc00321150e8e00183a28c2b000c35645fd8006417a2fdc0031271179600190188403000c10045b3800624ca2d5c0031fa516160018fbc878b000c3d442278006089a1bcc0031b710b260018b348247000c0f4958b03de158a080c0030b0a0de404c82c90b161fac156921d058a165c1e2826b0512018c08081c12135040690e85972726040409183408b370034aee43c5a43a165c04c82c524ee57641e283f3020242a40828f448203000c1448f910202314a2c5c10529210b262c280992ad618c494d82c90fd609bc19d89a3038247022c2c00304be161431187131e0242e4171921c8b0b51ac318809925360b2496f82ef017d0de604c801b017e08fc12f80bd0082550c1bc81410e2a1c2c369926d148d0de600d8099017a01044a1825f017e256c11f956b2a861614a4883788b0b1c64a35859f25be4a6a1bcc7eb06f1160617f86b702560a82118c5510462462480d81e68a8b0ce48b24531956a162453642d189be0b42263d05700064434867447b93ba17dc4ed446f8b362ada235c221272d) (q (ReplayFast.packedGroup 6 0x221444a88730fe216bc00380d30212157c19d8335067e0ca402388e3051e10d40298299180a09e460085a50dea01dc937923301ca0e0c3a8949107ce0ecc5fe42998e0222543f891a909be326a147cb8f0546137c5d840478212011c12d87011f6e237c2e8800701a61a9c21b80ff051b269c82486690dea12dc2589233004e258456880ba8207034c611833f1899001e08187011132001a081c0d30b82170c026cd11090e3412003c0d30b8e170c2c786a702121c0444a8fb7106222140268c4d0d620a3466e809b200a403c00385230936137c1648c23020607bc87c428d82120244637809924c63ffc5dc404d8e02225441880d30b8e11fc243800707d230da003c701112a20c406985c70b86163c3538109259a40148078c430a42148c24d87f5059215e4003926311f5001e4108518800b00142698cf5000a134c26c8007098a22c4455883111220a32003cc1b01a60cac63f4005800a22144468fb7115220c4250889b0e02517414740058ac215742af804d28ba131425f84bd000a001c2c18587086a110c22b889510620a642da8c1f0d0a19da2dac0d3067e0cac1f48c2a8533034c60b832b18f5013645888ab10622244250889b009a1c04147c6c1051b1c0444d828d0556042460f8c5701fe4a22146c89b09422e541468bb508ae0692146c685051e2ee4a608b92809b22ac448889b094222c441880d305461b041468bb5172a170438c86850bc22ee4306804d0b6a48e45c9428d854622ac448889b116220c414c8c57051a47cc623429991360a643428c5b090e1e62342c68501a51b065d68c51053233e2084c1090b721b023ccc4a111362ec414c8c548d0b1c64342863917f51e3e22b8d108f131b544b04109821212043ec47178abe156c5ae855f0ab610c45b546c18212122c41d46a1892e4efc9d68bb320d917a617c87990c85140e0e1824503f113f676589610b2e140c252953b0a3214843fa44d189fa22fc31841a5a48606945da410997c6042448144c58d420454262410989a22efc06985c3021217a43b4876f17ce134c5ef915509da16fc1e245e981a616ee3468a8e8213034c2e184d1177e15842ad810922aa1a9c27685bb0ed21dd43b78be7078a004c23e896117b64efc5b38e110af20b222ddc4d1177e034c8aa84eb17ae156c445923317d61c7459e845716ad042606985c309a22efc2af810917b618742dd87690eea1dbc6588013093228d41e08817078a2c7c195842d0bd20cdc5e68bc7069e2f422ddc8fd01a516e6069852b8b86396a268c0d317ce2f8c2688beb11161c6431c848717e113465f384d117ae137c15144d197ce137c2958b8b17ce1174268452b97c62f9c26f85610ab611f45ed8a57092e027c0518bb316cd13462b08b4d08fa125c5ed42a388ae1e2493341a58ac2157ca2c40d3854606944ce84d101a614ac26e84d70e2e51bc6848be719ce0ccc62185bb104e3edc250847f0b72330a151c99d01a6245c15186c1090e519c50246c1922e2674151804501a6342423f946319a90a8e0d2852b0f1e0a8c4d788a91542518406986c1090e2c2467f46c181a6342467a8ce708fe16e63d28cd485470694019852b0b7201ac4ce80d3104e221448d843508b2241c4968aa116263424682847f052a0a8c3608cd496270694035899d01a6121c23e8d110546337414a86c1804a1b02550c0d31986283e2438cc8925b034c5078c428f1f034c33bcaa1183506964ce852b122e069426e84d70e2e51bc5d88ce7241a2f14152c05900ae382a0d2c917034a2ec40698d09133a11fc4e18cd4834b245c069892d090e2ee467f80d30a56121c4ce81a51a220a6462d80410b7219dc664889b112a20c491c82a5189919de4ce82b10aba156c8288c3900ba5204abc80870a122db20d2c0410a5600f424380d30f1e33fc664805d010e06946518677161333bc2278a049543121c6114a95889e303a496c92d122d283e2438c4c925b034c2438c23177224b467f4a0588fa33724f5cc1f0666311a4d7c45909423b5c649499d820a245e26880d312072fc42438be691f72ec42438bb891c700cc01e8b8e913715842af899c89a3122c44d444f89d6125c2278b6909a215e42b1489b81a620ee2448d088f530a6c61f467b8d1a0fda2dfc67b26d10ad602e8916841b16fc342923d1f364da459240d381a6083415a87a90fb3122466a47a9841a034c24082b48d331a3461842b597b6042623e8be681a718741068ae301a62fac2448d0481a714ac10682b51cb61714486859101a6042426e84d719cd04260848bd70d322f0a084c0390211034e0698bd717ce2f0c26e8699807e1e3a069c03901a604263c784891985034e346861d09ba1c5c661906508ae148c1c680d302120b2233bd4610d3222a447d86768f4b13ac169478f88ae53dc3c4ced724851d3e2bb8a268d47141c3e5886a841b041434686a3015218b423382078c861e3c2ae8207041a1e242ad802727e22dd481689ae8d471a343519271249e519ca318011008e190c4a580bf0fb20bf4af4827f0522567a38bc4dd09c6306a380c45724851a8e8cd82f10d45150601386428a5714ac68b854104da2fd2351c1bb1b25196e2e28e5a8a831224686426984d22252036c085017d0006443806d000114ae2438d0c894315842af805308b210f21f7c09f120509f6a69889a8407) (ReplayFast.packedGroup 6 0x18ee31d87768e07015c2524701801e005c59180868d83065420146b1878a1d144db400792ea001c62c46a7847e3952347c34707e6081207dd2d1008225e497080fb0bc911ae282849f08d51a1e24d80e283333a4422c8d4880bf063c0cc87a705621f9c05c805f12b51a1612592ac8cef57cc273461798ba21e428a460d813246422e3c6cf20961e0224ec49d277116fe56584b084a315e412845b98f421a0c5d190ee8b5f1b542d745b589be09e22d7c5b50b5d0f4e1e98ff08b6b344cad285b524ea425a2dacd13065650e48a48201198116be19581fe8b4b032c54d45838b061da43b785610b8649ec1e245838ed21dbc2b087750c2e160ca4a82fc8b071da43b78561078a170c366855e8ac31a34689826d0eea07fc00d868d0da2009c51285610de20cdc12187de8ac328942898e028abf0b3c45a894c809f0b8c9c24005800a013a2aec0051a49156e00287528a5f001488c4521800a40ba267c0051f7513160028918897f00148fd44bd800a454a257c00522e9083e002820e894300143f14453800a2072227c0051245112e00288d6888f1dc43b583c488872914556425d8d9a1e220fcc23f03f24aec10d825c886b1f0422543e780b2461a1d9c3a727810cce24f822685e7009c28c42a389ba391a146ce6105a2397213ec2f11049081e00d89d8834b06945b18a4f0aae2d5a0d2ca5116722d6a0b7cb510e05049617c809912863ffc83c80248213367426f8d348207260420040d38e4e4e2c37395b6812f17043bc85a681272b0c4cd807313bd013627882d2800b013467a800502060136026800501a602462e085df0e323192002c0051986001465f804d0d0a283a026c0050126034c04b804d066e302a026c04d000a024c6198cc50122330c26f91ba812f00140498cc3000a024c6458cc5012211740268c33012e302c26f924a812f00140498cbf01a6025c084915509de05bc3054097800a024c6628091009a30cc13e8cbc8127025c048806b009a024c682847d034a3362049c1250126025c048806b009a04240d2820719aa11fc1368d08840f081c13ec4d32375069663382ac824b024c048804d021215842ae855f188e30ec621845d051a134c5fc8045169a25ac5a98b55088e125cabc4093812e0244035804d0126049461f4093812633d4026809100d6025c0924093812e0244035804d0126049464a409381a6024c7358103821211f42438cd1177a33fa049c091023a049c1f481a5105a11744328cf9183e320ca80810302fe024c62b41a5a22e137c23e8a95182d0496a8082ac8207034c35384eb1cd6113c2648019024a430cab58452812f0244026809719f230fc0698103066e305a081c3b32375025e04b8d050212121c23e8d11177a336204bc0d3066e1c74048845d012e040c1468c1b09a60692081c09108ba01346098c3b19ce137c88b40978212034c2b0855f09d639ac5a7850f0a2a004400f84a9010a02ea048c091000a2e845d8810911f611f45de8ba48123013404b8c3f04fa04240028cbf06660244668404d8212034c19f82a305361f84179804d0206323c23f8ca28207034c19d8263086a11fc65b810307ce342221acc0f195633541f3c45d0b5e05fc26f81df12b10a8e084829d05e623ea07fc04701fd0a3626c88ad123503fe07f82b1051a010415143338136295a151c8c3232202145e7906c82df0474022801b278e57240f481ef2b36257c0b78226851b01744bc41a581a6246c44288a9098a0c7c60040f58b82177c3064007854a461a002c005000e338c07a828d0546001c21b8d87034a225441887f1175a33e460b91a924c61ea464a40f581a61a9c084804520b6480419995c9278e07a41f3864701ea51921f3c10903d20a341518007086e361c2ad809b0a5e1e4c8ec8abc8667001c21b80d30d4e416c8bf879b00364804151810902920cdc7f188090a5d0a8e1518109051a001c67c8c1701fe1c0419988951a1e30fa151c28d000e33e415183b389be33d2048c091200231a2146c0d3051a0cd634382998b8216fc7cd899f0b565112146c28d000e33fa146c48719ea001e003828d0d0a116404b88fa851b001c084828d04da1e3a146c007051a115c713428d851a001c14c83350c5a0ecc22b845917690ece08480d30e32222c1d982f900361d1ca518d2905f640121d9c0d311161a9c38c810924ea02fc26780271fde146219ac00708ae11645da868517710a66a4c8108851f20843d1428d800e0014084845708b233ac5d48685008203fc677847f28c63332003c005000e0a34103cccd08fe042408280a919de119c3468206851b0014003810901360a347ff8ba8851b001400381090fc230ec01f85bd0942492444a4097812a0422003c109000e025607f80779ffe011e04a80971669001e02380d3000e06945da88950fe220c414683e9193e0cd4623400781a6001c023828f246615742ad807712da146438b8b5f095e006c2768741096e1a3c1e2407781a6001c023828f24661a14084802711f600cc2508053112a1fc44028076851f034c38e8719193e06945da88950fe220c4146c0530066042403b925307d203944f54047808e1c047db88df0ba2001c06986a7086e042402080ff05620a32023c0470e022254418828f25862e4a147c701112a20c493180471886121c23e8c4d0b7230da023c7011f6e)))) (q (q (ReplayFast.packedGroup 6 0x5645664585802641ac04c81e903de4c8c01493b505c2161229cc7a10a721292214c01b206a10a425b45cd810222ea2d7c05d0e05169600d89748b2b177c97f458d8b4616543204561807e253a29bc0b114290ede3278a6a807b00f41db45338c861b9c49c8af08a0b4a9c17e41f18fca09b47f941eb83d607c411341f7a0460914a4b902503ed13f601f8a5c899f58048128f048983165c60a446ba04e0e7221cc9db12e2271c7ea89d8880b4aec82e43f78cf231921ebd31914f10f36205864f099d0f2e0428a14878334ec0ef8da6877302943a48c0c8727155453843898c3a48b475a925487070bf414a865086ef14cc29b8ad486eb53543f64373a53e3f248e943459066214c260918e8593032c07890b722810b1e1e582ca858738f416184891b650b0e1368e3d090e38fa15cc01b056216342cb871a851f1a4c63b427d8e12188404b4243807200cc01f8d1a83f71a6c80e41f395d628520d5c41303924d9c2d382c32271060656689d107062a9205bc23904662732001c11f0d260dec00186d1016d05b62e283d71289047e1ff80030da20dec08f80b7816e1caa08fc0030da21f041bd811f0c0a182414f86030e52252ca2586e7209e06aa08fc6d10f8202dc304870f0c061fcc32040b78da21f0401394bc80070ffc1bd8243030205b405b811f05fa1f0c0f983c50e7a1a340b682b128aa16bc36a8373050e000a0f9c67d15fd047e0b691f105e22d1408f416da29215849b6411fa5ce584c10982211f462544a1c40b783020dec05b858307fe004c120933926da47c4acd81ff029a379a05bc18106f60ffc0098241267251548a486cd273205b41bb8375065607fc9ca80b7023d05b6009816d2b4d06061bd82430b2505f6153818282b305641198073087105ce15782d681ff041c6b440a187da40d200ac0ff0d1a190c8cc80a103761a3417e861f058e1f1c00a949281ff1a3407f83f6824b1f1488540ff8d861fac1718e0f0376187c34686990b1a12dc2bb857901fe48fc97f84f1162a089c95a83c481ff0b7c34681bb0d3212dc2bc82ed096216447078781160a30348f181cd059100563a1868d1c1e06ec30f825f077e0f2407f82fd05c60f14822877b0ac2170c00a8dc508ce0f0419586672ab21fac14784ac81ff0efc34681bb124903560fd8f0081134e8c3b3405f80be126432e810515c627d202fc2ef020a176c17c861914c900ee96686b080130be405487c90d260bc409280bf24ea01dc004850d06d20bdc1d881411c72009413e820512c6017c368834107b60d1406a400985f203fc092896302e600ec09586830f9202fc349868d05e22ca403b81470f3623d41d3834b20e60ac49ca9439001241b41c98511038613f2004c2f7001203fc17c80bf024a1a0c3e486930d1a0bc4594807712c6051c3cd81730a0a0e9c01d812b0dea19a425385790caa50340c0403b801203fc17c81250d061f24349868d05e22ca403b8963028e1e6c0b9850505ee02a401d8279008a57ba01dc2f10d260be41d382ad04ea2b0c1d3898f14da2a8c89883df07722a4c1359352801303fc17c80bf024a1a0c3e486930d1a0bc4594807712c6051c3cd81730a0a49dc3988d5d05ee1bd415886691aee350c6a98d4d0c26002469880452b16518c1d3808915a2099ca6282ad104e20ac4148e27065609d441e88e70fba17e4a6782b90c6e173c32b87551681002617c80ff024a01dc349868d1aa60bc43e48b290d06258c0a392771a9a184c6a181731aee357417b80bf03a219a4054812b247200ec4138b6f107a1d7400484a7292e19546c2937507be40fa004c7550012273455691151319002691c8827107a0f7c50e80090862208a0b9c2f901fe049403b80bf0d2607d40b9817d1a6105ce17c82b10f921a3407f8693024a1a0c4b181f301520bc417b83db02e6035606a8405154507ce50386e90b920a4435541738d1a1a4c178812505f202fc3e4807712c62ca4341814703ea07cc93a86f50cd2129c2838655161e05cc1a6839b071105f61ed868d05e21f24349812516520be403b868301fe258c0a3927705ee19a40548d431aa6353401d861316de05f42028a6b155a0f344c64405a1ae1ecc53a90fb132d05f634682f901fe049434989631aba01dc6a182f10f922ca4341814724ee48e441487dd105a219441786910cd200ec6a98d4d0c262dbc05f83db03e61cc40e892750dea129c2838655161e389c0b985f9069a0e6c2e785cd1ad255bc1c3949f02fa101420f8881089d0e266ae8b871b5a3c1491c882d105221943ee83890bfe11aa282c9630d261a343e486d1298a201c30741819e522e1c6d68f052b1a0604235c17f1c4e36aa0a3d0a90e4254c4156412585e20be41d389431022009417c868d0d260e9ca508c6b0dc6049439582b11386051a13ec2f912861cac13e807700490f363d885a487530ea40a34393a8720d0486885050a220da41e69344869317446c443338f720d2207fc2f901fe001c3a2846b03de07a41c9802518fa513c279833287270be40cf92750c160e4c1b2446b81fe045c3a240ff8d260be43a280ff0f922ca438b875325721a3415883a7004a4f6c3938c7d0bd60bdca8086d3167a142c2798fc708d6040c7828f29170e5634450817f1a551d1634987c916521d123a9c62112411d1638b83a718d51c5e3cd86e50c5d) (ReplayFast.packedGroup 6 0x227a0a0c5e3079613a419683db0c360504a7a899315b62a5c56a873904760dda30dca150bc7178c7d48ada86bb0d744c945e389d20bb453890211325170e368874307ea1dea2c1c60924a9150e36e83810a8515be11d92fb1512429a29dc4f10e2113d6337855e82fb4294506402d8d1a00b20aed0c5142900b60ae853b08ce05f4198801b005a13d4321453ba2d2160c0be44f59a5219f2271cd8d09c634c2016c15d005a170c0be402d8536057435986430bc60c7c31f93690d3219040098f9b0c3630c43e293b7066e0c7c19a82f5003603941e2861d004e0e3c4f2856f09ca13d4276946d0cf20a9c361853b146e20fc7438841005a3c82361cd3113e231d46bb46b382fa05722f1c33102fa0e7c61885e28d6301743174699933e1c322a0c2f90a81168e57185a304191a1e1d386d105621a141ff8a408d0b1cfc39e8d148353052411f8163201a020c3ed40a5849614240d44097812e1c4c5d5409d813a02942524627a47e202445745fd8bfa35646b045fd88b2117476f45cf8df2173c89e4521aa2a5474aac43fd817e250c0428978869f2a14553401d95060074566410b96360d2a05cc6271a01016e943856c80b306d439c8520808f011c3424055844e17f46ab404781720154a4d80550082098caa08f8302ea006c0ce819103420ac40238ad30052042c7eb81d1146501561558f8b054e016c764805915a601747ab8f830d3e209c7db805508ae1a1c932405580b2016c764805d1eae015c7c1817510423c7456982632a8248e409f88271eee20cc02a834d069e0ff435980f28d0f2c3478640b981723e2202ccf8900b202e62448e2080b3015c02c801701fa02e2342c29d1d5d19f619b84ac8cf34a7444b466180263542323c3ff28e516be1f994b9061a4dbc1438f930e9629da2c2c73919d1158e2ac904681e323343ff80f1018a2f52277c2a9130913a655f843115ad045689385d7022a13a225ac26f0fd5109621282fc895717144d143c785da29c212dd2a70956142400d903505ee093c3e984b1053a41a488784b504b60cec506425b85da12ac127903505ee006c95384b1053a069c8348085017e142412d87d3043a13bc24b88e5078e09bc66744b5896a1492277c29f0956093c81a82f700364a9c258829d034e05848348085017e14243e989f1156e0cec44785af096b064c3ce8afc89570ce481a4195845a02c40ca41f985f60cc437641ef901242c434241978956082c7d840998132288a0c6c01b032e06346ef41e9829207e205ec085155902d681c8660803f0a440228105016a07bc0f492a70afa1e7c3cb82fd003e02f20f4c39f074e04140a480a906f607a4178842b861e582c4d99625019610ac3ff88cd10fa139c4748aac83d304140fa81e903de0bf4856804528c602642c282e12bb2158c25a40b5874e02d40a48514816b294c18e8337004e07d40f781490c8e02d4968809b01321e9ca6784f309de0574154867927f62adc6ba8f291496561c55146799aa635dc6c6847310c5191e0fa801303d2011432387f72b151986693848b1b4d183e3548b708b5f2784447434582220d3c1a245ad94d229ec1ef8a6a844b02a430740f781ee1a1a0b1c16304490ba62d68b26843f0b7c17441218c42087a03ec12100f9007e007801e823f0be408f4399843616ba15cc3990571197619c833b15a514a640b85288ab719b42ad456f8b3e15ba32cc7c10dd1149e31085268a4b14941bc460d8442220a2d7c21115f50dd61ba8c910fd916a6186837089f32c74a3444d389f2398c2698e5689f3137c9ee407d89f2541c03e4597a47e31f401244038a6e26621d4c6350aa60e2689693de86ef15349e2422380e6536c105822285b3017c25842c5aaee208215dc5032a710a9698182c483f7165c3108cf0803f007c04c91d2832b18d45db414f8082183492f82a50b09036e32782d881a71f2c9d440cf8b7a0aea043c99b13be2b0c57985a915e901fe3e586090b5638d201bc4990d6100ae08382b1054e285c0158087033a483487b82ab006e16bc03f859f0c4a18a43fa80cf0cb212da067d20d033a1f2c0a78b1d01a60d5203fc1fb0556285c0438107241a0ac401b907300ba4a246b282a7033a00ac3b294052692169c9f18b0525be0c549e3807e810f0a9ca1882ab0526021c1539043142e0cac36986cb067a041c158893b03f635942d380cf0436036c24d80e107aa0b1431540cf8da6041c15886cb010e0a9c49d8d650b4e07ec6ae8a1700561294238862908da480419586d1067a0ac46d48081029e47741bb80ce810f285c1538107056224ec0fd802b00ba125c24f9167010e1cb40ca818b08060ea4b0d8f4483f7041c15882a7142e00ac32e808725a2017402b83890cc207ec2524661810e187434684b70af2053c7cf85e487130ac449d85af0c3a11e47cc84b7071252cc696891c8cbb285c01582b102863fdc153819d1276062c0ca80810d1a2844252916705561cb43e584b687cf062c1f341fb874e1e5c32e86610cde1d9415593e283af289c95f4177878a410c4dd872880731b9c6ec40058d3600e424481111112324c46281fb13e622140eb87ad02ee214c00292c88ccf0bbc5354637955e0be44c641898312452a163c627058d180e88b8d4887671b4430183b28c331ee43da8aae8c1f04ac0ee8c608bf32b7c4ee89991582)) (q (ReplayFast.packedGroup 6 0xed42f4857701f216341068a290a820be42d08f9b0c86252c2c6824d0036141c299864506f21c9c9c58cb10b864db499683b7067228345008b1716590ede15689bd028d0ed612b8385820a03fa072c10501ca0bd412b801b14520082072c105020e02d41db82f501ca0ed42548105070a3a5407c87cb04ae0bbc12682f90fa21b9c884918112de18841e184c71f9611ac248cea709123732235c2f922e103961778105095227d422f85bd01ca45ec29844219f421b9c02791e0876f095c0829600870b0bd40828257070a1f2c010828b053e4d341dac01b26a50e161458f8f00363c440104257853600b41c282f505de0edc0828107030612a438e89f508be02d41548e1906f6090c12b801b05f2039428a83b5154608d45b28ab5084221fc45284912282193458343b7820a00b44fa83850aee12a417782f9020e060c38e82a9005a041400d92170a7624340618bbb12650e160838183020a0cdc19884ac86d7389c98440d781ae0bd4082810706d5035e02f80d7029e12a41208105029214645d3871f0a4e07f41ed82f526a60be432182f5020e13a445081b10d690dae17c814f0c86052490b9352866b07d400f903485c701cc2b7414f8292000a0a0c2f5028103f607e814e85b307d408b429984c60ab20ecc61303b1022e0459173258d09f6a678a1484d315641c441b1836218d486b8ab2845326ccad0840f155a27bca1689b2838b45c42fb94a682ef19fc24c82d881ff008459d96010d1a196c2588015091e125c801810901fe12246e18de31bd6296468e40ff9bd23bec78a8ecd1cfe35bc1348b8080430bbc01084a92c022cec0bb80ff05ea196c17c80e5021228945518abd1ae20daa010d601167605dc07f865b0212117c6088021038a083466f8530838b58042f4906c82ef0be430e86a1092e2434993906d0f8a18f207fc2f91676580480180fe8213041cb00872f1676125c155810927de1224ad48efa821358040848b3b0cb60e346b58a151b8637a42aa911682131a34b0040f5a2aa13341a140d985c628ea04bc6290ca1013e0e28091055207c40bb8693066a0a7c06c804f012e0aac07a8295068208a44f68b59262613347b48e25021228f42db8ebb110d08a60bb869301220cd415580f5260a121c9de41c581220aa40f881770b82130406c8013009e025c14a832b2736164a06cc1770d260362089c3f3283503663a3868080d3086410d8068813b164c0f8404f82260bd415881770d2603d404885c1053208a406c81c5009e0272114c33d02260bd415881770d2603d42e080910532044c14f81770b820aa467b81c504fa0bb417a80970d26109454e80d8838b044c17681770b820fb436b859f0d4a1aa4665409d85da0bd434982a9206a12cc089817701ea02741c24113812217bc154809702ee1a4c17a82ed04fa1adc1fd903503e2416411484e913fa044c0e240d9866a0a7c154809101b109f61db83fb04f9036606c81f084fb0aa417a81770d260a5498982ed012e1adc2f7903504f90ede2e08177052a0aa423542218f76193c33a90e1168503663498177012e0aa42e083b709a20b3c17786cf116a0bb42c9829526ae157c8d08b91044203642908371064a0cac23a82fb19ed13461db8693012214140488439820a3e3a1dbc69309d205dc04b86b70bde0edc13e82f507ae56ac3278a13168509f62748439038a09f45768add0f6a47ba1dbc69309d205dc04b86b70bde0bbc36782ed061e56acb028b430dfe56521c1c3d70c9e56f4ad5427d8c9e37c20e2c98714ea1bfc53c41778d2613a40e284b7012207140bb92a70bb505de0e282b10c460aa404886050e261c24ac88176838b071413e8ad508622af213ec71301224eda0e2c1c5046e181413e82ef05ea17bc1db801307062d0c324864f0b5653542d643b7838a08dc17782f50bde0f6c1c1cb4321ae0eda13ec7090b82017c22380130b65071604b81c504fa0bd42f782ef09d22734368823d0706044c4f44383847a15342b4864f138d09f654581c5812e0e0c4ec860505561c2415480910b82177413e8105254e0ac417e94dd09a204040e2427d84fa17820e2c211038917863898091264d09f630283350e2612a415889f5093209f22eec09123b90e0e1c18013055240d430283350e121c4c04887650c4618841ea85db85fa1b3c25843d5820a46e21c1c9d9012f0aa40488b9f012e1a4c048801b024a12da04bc2ab01220aa4858880900361a4c14a897f07aa0e0c04b43d58552176a1c1c79d0c0a0cac158833d07aa489c02786510ec9025e04882a905561a4c4bf86052162006c158809713760e0c04882a9035a176e19e842889a31b242af85b287ef1f3c8854299a4661342147cd9b0585024638c809105f20a3c14c85c1003604144458d290f8a12a417d93fd07ed0a3e38c828e81231c64048828f851e176c2ee84472ad5024614787192ad6024434984b081230aa414787190c72178404886110bc612da308c28f0bc218422f1d035228e506c913446ba5421baa100d14904010f1e2438d6e86bb2ccc52d811d051905062318ad509d205044e9835d05da29c40659433119a1ffc1ce8ab686bb0f1c235898308c626b41ae84e888d7264c2318ad509d2118c3438b730282274c11982ed14e22adc065807329dd118e2318adb132613a40a089d3156e0bb453880cb08d6) (q (ReplayFast.packedGroup 6 0x1aac14282bb08e90a16989868d0f9e0be415885c92a3a52b2135c2f925a2028c00682850072559a051c0a305f20ff434691b881470be434982f1014609ac1fb92d084d7528417c87cf04d6129c1fe81f105ee0ac407182c523b24d4c94285371b75028e17c87cf04d6129c22f83fd05e20a7434981f105ee0ac40368dbb0146038c8ec8b89058a0f5c0c082612c090b16041824b0b99028e04f80a325a2092c04292ad18e62852135cb7f14ad09a63dc85d927ca032c58142618592236c2c440fd81fa41ac00f82ac831b06349c9425f95622664576830714f10936009800f00da0bf2007c2cf049a22d4ad7837b145209fc0b4816525ca092c3d0825f001e2c54b04425fa5ca1e8413f81650b5241f40b4800b060a517c19382cb09820ab212bca6d0ad6093603682ef096d01b612b8aa3049a05c4ad78a2900da0decabf825f00d623043ff88cd0f062af212fc165135242ec96b932f146d05c6126817104af0bc4536424d85f2263a0b8c68d094e28a417c8aa3156a2b043dc8aa3010a08dc657915f21f61fe41ed92d7113a0bec99f406d945256bc1bd9313050e1bc40b8806d154505c625392f480db0decad7817100da1bc434a8683078a095c3e8824c84af1a0c3788695078a1a340369621049b15943a08241a5ae39e20b8c37b2b5e0be405f806da62605c40a4851a8037006c036423d8292101211bc22d047228fa110c0830589081e46c861f273507fea7081fd88ba3d320dfc08502921a9a0ddc0cb019a2c0a0c1c3c509e21ac20a6cf751d322ffc2ff41078b621ae2082c37d23a903e601682ac81b700b400a40d780261a341c640c384da37042448e7480bf1e5427689e08043149c1e140138186041415780130036008417a876305f213a406b805f15622a8c2fb82ef044229aa06bc2f909d2008400d95ab0451017e17c84e90186041415782f500be0084083801b0f06231c80f80d71a52145c0c180f90b260bbc98983d704ea036a07cc0210036030c17c84e900260bd43b1822881af04140dd82ef187a0f52061c10503760abc12f80130036008417a876300be15d417c820701f20e9c06b90910c1254dc0a683b30db239cc1ed81bf09d2362c9a980c3150e435c99588c710ce232c45b8a9114fe2aa487886072206175c5558437154a12e48e641bf874e017c10381f0829b1f042e141058026006c01082f50ec60be417781050c5a13a40a682292b562ddc1eb414d8036008402f802d0c5a0bbc00982f50ec615d410380f90da242440a8936d1cb60f6c130411fa6e619c2082c05f020a081c36883a720ee4242082c1050026006c01082f50ec60be427485930451041602f857501f214d417780130036008417a876305f213a450a8229145256ac1c185f71d86435c55840f9aa06297a06bc05f040e52ca060c3e304d1017e17a80210026035cad1805f00361d8c55682ef0181035e009805f04ae035c00d80210ec603e4082854f217a193c1778a7a820b004c00d80210ec6017c12b80d701f246bc85e864f05de28b207cca150aa20f8c1c440d7803600843b18a49217a193c333405f85f213a431a8e130026285402f801b15660e542a791b711aa3fec1d383db08264d7c135828b2971017e01082f9238d004e009810700be004c083810503060cdc0ff405f8662060a009c01b05f20e1408f8643070a004c120810500be07fc0a682f5049a005c6f3405f80260f6c17a801b070a047c02f4013870a08f400d811f048204141db801305ea0bbc0108aad01ae08d4060c02105f213a40608a7481af2b845774013848204141c2823707b6004c0fe81ff037e562c120810507b607f40df81c303fe03e408389f51f1e11d49f3896901ad08de86b801b070a047c11e823705de0bd417c837716022ddc5a54377847a0be42748237213e1e2c1bb423d820a0bd400d8385023e08f21dbc3f3209908f6120802100360be427489cd13b20bbc11e89c701820f6c826958c849b0be4274801b023e384c1268967236e18d44f1424d8c6a4d7a061c0210185017e01082f900bd081e126820684c30414010801b05f213a459d8d8b21ae2ddc535425785f213a2126c6d10f821c8c2ba87ed0e1e006c14f86050c121a144b98dc704c2191c1a342078f821b4401081070036060ca5e41b19d4e122c6e441218db60b32072c6d10cb1030e00d960d040d017e0d884e88043095c02f83b7167a0394177810505ea12a4083801b05f2030c32185a1004e1f140108121049a1bc42c9424d87ca190a090c2f90c86009c2f48f9b00361f4427884eb08a2583c49c8a0c81870edc02f80e505de0414126810705f210e42bb921713ea13cc27880c30b3a048411343b780be03940828107076e11ae90b82d385a627d21dbc01b0bd20edc28a43e592722eec1e289371b1a15fc3a18b7b1aed0ede08380e500be12a417c8f9b04ae190c01385e905de16844a5858d0c5a0edc17a801b0a661914a2b938b26da3a8c1ed847314122f041f2911d154d0ede12b810509520be41db82d3089a3e6c7ce43b781ca041c12b805f1ad10346a1694e680bf0be402f84c115c617bc12b82ef020a0bd4254801b01fe27d422f84e907ae060406883b58f7a1864558405f8c0a182402f810509520ed42d188d10fd90ed612694dc841b361c821877281cb0bd417782570952041c00d82f901ca) (ReplayFast.packedGroup 6 0x4d022a3c1bb1c690dce00983728a83004c913403b837600ea29dc0130e01001e009800681f7004c07d453580264ba20d5c1bb035514ce00985be84a3004c12840d583760352049c013012514c600985b882db004c0b643e780260f9a296c0131711149e0098ba28327004c0c9452183761aaa28dc013143d14660098b908a23004c5c2425d8376097221ac1bb08690876009821c842f004c10b430983760c22091c1bb024507860dd81e08a0b004ca5442078376081a27bc013230d13b60098bd287df004c1f744e780262d82268c1bb2b01133e0098b04898f004c4a244b98026580a25bc1bb263509de0dd8276861f004c18744b38026182a258c0132b6912b60dd9360895306ec53e4499802644aa23ac1bb1fed11c60098cae88a3004caff44438026581221cc1bb141510b60098942880b004c97543e580264a121eac0132c150f4e0dd956c879306eca6b43c383761bba1dbc1bb27c50ece0dd8764872b004ca7e438d83763c021c4c1bb1d710e160dd842c870706ec6e7437780264eaa1b8c1bb11fd0bf600982fc805306ec014436b8026264a1aac01313350c9e0098996860b004c4b842f98026263217ac01313310b2e00989888563004c4c542878376169a136c013130d09a600989908483004c4bd42378026263a108c0131329080600989a08387004c4d841bb80260ac20d2c2cb0d45041e009806b25d6041cb0c414d802612c20a3c1471a3e12246be414784da36042438d7c8243012427440bf85f20bc400482f7017e009c09082f901520dec1d2842a82430be43469517017e0804ad28741200a01dc1528f0481cb0c3c4d9960b1ed61c14221889325f901b60b280771351012e35f8120809303943a880490096105403682f9131e2b0411c88e910fe051c0a695830ac628520a6c0852b41051e0248ac10096105403682f9131e08e44748877203e21fc46787b3139e4bf455e84a705e22ad4536814d04d2290c64b80a90a6e01ac55d8275048a070c588802481cb0124025841500da0be407284a705e2051c657814d931e2b040dd8332828f009c56140e5957a012c024841500da2982031c23b046608dc598808513f1012e17b8aa280930bdc55183a705ee01243498063048200244b1906d00560ab40a383db2bce012c072814d26a64f820a6c0090d261f24346828712ce348423889f481cb151c07241478092018c6fe90d701cb2d5c2a98b6280c71b441d3806280931f2434983a700c60394396871d0012004401282750d1a129c178804881cb004401280630d262cf425382f10f921e6c3d086e70e160024a9880170032278434694dd04225432031c6690d1a0bc43e486f50d26514c395938b1f56258c00480630022051c00c8ab713c25504121814c80c71a4c39587c9297a00244b18fab2716514c17886f505f200ac012814718fa018c4d480e5195e2692072c6930d1a03940d242ef8a9229c2165c04f16790aee3e6850b0f210a961bd8003029e419a142c013096d09ae02782ac84c30f8c567425f82ae056a124c28b02d225da11fc031227a161c57b41d783ea4e4a0ded58b2725042600f8fe281e708e408f40f181e209b47a084871e7503c66fa84891e7503ae153807680830ac41f38040811f01ac008807705ee023c07882f905e22e2450a80f305f204244cc8ab114f21efc06580ea8213153c17c86690f6e15c446687ff1fda18dc975926081e7265cb0c8aad14ea3c9c57640f185263c2203bc08f0526537c00880f10176052411f807707a6586203bc2f903e201dc07f40f181760be404780f10cd2537c31b82930022052411f8a6107a64baa078c08f29be03c4079801105f201ac17881078476097c27b84e706fe23347d38a6a81e7023c00880bb047e052414993130a1e3fc2078c011011e02eca6f81f1032208ec03589b301e2139a071c249037902ee04782f905e20bdc008806b0176028c0f840bb811e004428c40a3861e56ac1eb96050cee097a047c6930055010602186c080570bdc02080110f92002417c8e3920da023c0ce850b034200ac24d88210a4a149c3cd870b0dc61b84506863b1b6e10ca015c0090dea1a34334836b053a00ac74a81070b96174c2e8859705263afc2458dd0811f0024047404180120104047c68d1f1d010600882f9053a0a4c96887c900120be4158868d20e652f4836870b0a22489401b89f48023010404180a30082129c0088191010a15e417c82b10d1a28cc4fa83ef0015004604282f905621a340088019253e0bc44fa93412bae2082020c0a3094e1f3c17c90f725a2023c34682f901fe3c14267804101764b3432a81d6811f023c17c92d1014643dc25382f70f9e1a34341829307fa27d47e1847708ea289c31086250a5a1c2c10c859306e20c942178f96811f0a7404782f907fa0422047c69305ee023c071938b0b25038e17c87cf011e1a0c13084a705e24b4407180a321ee15e417b83c50b261b8437280f31221098617c80a30d0648340038043011e43dc2bc82f70f9e09842c984f906a9098630a8323062e0edc487408f85f21a4c34685c905e24b4405190f70af2129c17b82b104d6010c90683e7000e4a242fd803911ba0a1464c845f20460f5c0c09605011e0982142c3c90fad09ae17c82f125a20a9417c826b12f24b440518293094e1f44349868d0b920bdc3e782f90562))))) (q (q (q (ReplayFast.packedGroup 6 0x51c1498eb6805f09e41d28ef1009e03c40ba829d05160ca40a38eb71db600bc02883450fd22be20c5c68d0a3e16b430f82fd00fe0b7ca6582ac82e3250406d4011829a004483640f9878e35cc8de80ff078e35cc0d1851e80fb05940d3805f874a0082021c9b71ca211e2010c07d00be168c03e805f0122143426085b3031e050c0a580430496008414a869320fa16a4877814d06461e8423a914d044e1504aa491a0804313047dc824b0d262f84aac80f9206a109c0a68475044e00844fa40f9852a0a7c2a094e3044e03e41a189f707320724405856481f34bb4405945f253201a202fc18b00fa143402f80f9229a093207cc07d0a1a062c02f81710086021407c91bd1f5209320b8c2f702e103e619e83390b66090c39d8175049a10541fd917108e23734a55838a80bf01f42d980431f72017c2d8846a80bf01f42d98043010a017c0f781af00863ee463e80f9168e081e19f826a81f3171407c405f80be01f42d980431f72021419c833d1dca086a0d7c05f00fa16cc0218085035e0ce419e8207043727c4239821c840f3ee477241af80be01f42d9818f0a1a050c0a580431f72092c042914d035e086c63e844d237a1f14330832b04ba081c294421b8d1a35dc0ff8577029a11d410d82d30b7611cc26142d38cc21b3412e83850949086e8f183c912aa291c3bd825d094906be03e85b3008602140d781ef9aee27c459581fe835f01f42d980431f720b4a02fc07d0b66063c28681430296010c7dc824b09964a1c82d85990b22319402f81af211e494490b84390a4627d20d7d05b0b321644632859f06723094772819b9aa6121c0ff405f80fa010c7dc905b0b3214342c88c650b3e13340a1805f21fe4a1c0c585b3010a56bc81a82f707f630948b8847129562b020c5c07d0b6603fa03ec04300ab3ee412581af101207bca0f83f7024a4a9c0f8960f2b5e01546c388af00fa55ac52d405597c21a041ae4043849606740cd80430022015434e824708ea053208cc22d0c0101560ce910b0232086c0cd879708460154252853b00150156021805d0496062c0cd8423092e1f143ca821b0b4a27d463192510c4e0154280442380220532128c6270bbe179c396420b8c0a1b8c39641558a12442a062c5f70f6a031447c8913288e2d22062c80310260e74105918c81570314a41408b8aa215cc4648901102a231c43388d30f62101ca1d91a3036a079c39c8fd901561d8434d81550846022c25041dd9a6227c450a81dd03fd060e36884351c9e16fc2868507086a53fc2bf83f50aea1b443e0853704a21704016868d0eda16347d5814d0b9a0bf4070878102da060a2e6c68d029a00b47d584671a72126c30e89f1145e532c2c08346886b1b442e687230b4610d22e6c3a70d260aac2bf85750b9a0fd436887c127b21ca4435953521521b842ed814d053e1a4cacf80190ba1176e15583390bb617440a645db801a005ca34824b070517464ae85c705f9173634982848117032404545cb8da210d22e1c4e921be21fc400821d01d917063688b9a8b7f147c36883a70869060e0c18ee48aff0e9c36887c10afe1dea2c3c4e70b0d12ae25594cd00ba4eea2b7c179125512ae31794cc861333941844441853a554203fc04f00fd00863108020876b19a41da439b873615ba1e7c68d09550ebe34683ce8577007c22040638472018a0fcc3af057503de01681f880bf1e8402f409f813e03da2dcc68d2b4916ce0a487e68187030c73b4047808e36ba109c2130c1916c63468f9a8b5f1a3486445ada54e147a0dec68d0379124e22d84928b571a3c1a545a7971a0be2101c233040510be1ed842e806f00dc4be403b813600ea0d5c3db03550c260b183088b430744345459d82fe4842103c02d040d163e039893083f7163c0fd437986f215344f04597a83e147a05dc2a701751266346862d051a12620a0c141154d0056346802d21920052151c2a3136901fe3468295254e0bf4104802d27b254d403f861f0ca20854a6e458d8d1a252a2c4c6cf0a8113e627c84f68b0351a427b45698d1a00b410a80e120b20bf229ac2fd0526194228fc68d050913ee8068002811b4bf4465890b10ba1edc1c0815706c602342c091e487230e4403644538d4a1d2c14344238816032c22943498692369216acf7f1d42397c4a98ec483db119c4fa41a3804e119a0b7c467017e009c1424113834615a42118467005a0a140a686650972038428f89810226125c27d83c50aee05ba089c467034615a40a682910225068e154842d054e0a6c23381ed003e00b41788d5d0b12068c253853500922ecc6a183311a62074427191e7063217f20d1c589001202fc15482a70846119c198804920da068c2c681fe834707b424f898103460b522c6c02d06f6354c6c68757268d162615482a708ce00b43cf804920da361c24b816e837b125c0a640e59d4e39949f98f888027004c07241bb837606f2084c013021101060098040844306ec110458780262e6207ec01301f9028e00980a2858b06ec1624069837601a2231c01308c5002e0dd800a87fb004c1fe457f83761a122bac0130d0d15be0dd85ae80ab06ec02a440d83761032212c013084915a6009873286eb06ec1ba456583762932215c013085507ee0dd81fa8aab004c2fc44038026100a03fc1bb00fd00de0dd8036810f004c043454d8026) (ReplayFast.packedGroup 6 0xafc0474239801a005c0408382843b0b3c047421b8a06044ca4b4009801214d2100c0090b0d0506004814083ef00242e141c5801207120f7c00908c50776004842483a7002427440878012021a0e6c0090a6505b6004816c838700242d341bf8012149a0d7c0090a3106a6004847a834f002423741a3801214120d0c00909d9060e0048ae482e700245a241598012139a0a7c009099d053600484c6827f002425c41078012074a07bc00917c103ae004913e817f00243ea40bd8012280a05dc0090e8d028e0049170811f002417e407b80120a12036c00902990146122917c809b032c06392c48093126c2a6403d808e13746d34005807a0012015d4790801009600c89e0803b0d5415883df05f1004e7419529222d002633481210026002415380108013004c17882f7009a1a4c015800904da09a400e802504ea325c42788cf114a441ca6c845b042203e43c183271f722cf4221401d874a0dec009800904d20bc4136802b009a0c1411a83a705ea23a443d887f101e2294883845b06360e3c16540098056004c17882f7003a29bc066800906f60e944e38a4500e629e4a6d818314f500260098693004a513c6b4801305e2007453780cd00561a4c0248009138e05641ce8a730ffe2cf4466878314e90026024800900260094a2782f1003a29bc349836900f6299c53991eb14ea008404281dc8093004c178801d14de00ac17b804d14f20f5c3dc837f14ce01f453a845d21c90076015823900260bc417b84b1009201449bc87fd0ff21ffc42e901f10fa01b41bd802504ea444416b87870f1a0abc20f808f003a060403e83071591023e1ed801305ee060c0048acf0cae43ac50a81a9299e0e6c4e882ff29122a0a036d4db0bb22b3c0c18acc80a30124009807313a20e94009804900a22b3c03989d1009a116c015823905ee009413a944f00da2a0c0478ac71f7201ec564801d14c1023e56787b30962440436f815f117222f4426886111020b5c1b3841f21d60abc17f83db04fa195a036c06d00fa28548388ac880a30124009807313a212c401582f7030602ec566805106f60074012827500fa2b248eb90d7118e0f6c1ec901f02e621b203ec24b00f9014629b8332809300ac11c82f7009a014422d8073220e229c42888811006325c8988275004a0dec43a88e90092023c01381830805023e3d995890762277a028c653002612c4015823905e20bdc3469379059244443fc87ff04ea407c43e802505b60dec15794db10ea176420c83db00920144ac48461001210bc574405183060bec2308ae680930bdc028402b85ee0be41788a6b00262a94346906d0ad600ac22880bd016e273403982c9090a120c6d3402b802641b42b582f705f20bc45358aa5009a00ac05e80b722be1fe444e8457220d00ae17b802b1566004c83682f905e229ac552804d0d1a119c2968a1522be206c3fc87fb1556407c44e8815192e0b6c883835f04ea0abc22d8a91004a10bc0a3874d039a548a015c01320da0bdc17c82f114d62a94013852d0a6e457c3fc901f113a325c8a0827526ea03dc012401385e20bdc25380490056023c5598a6b05f22ab40c180cb156228ac0098450811f00ac25380a315de023c50a80bf00920bdc0c184a7002703ac05d8003002502fe05184a7064d02ee05f83a50479028e05d808f0056298486b878311a6220405180bf0012119c0e18ff906fe09041c8820081470f6c0158a1506aa03ac05140bb8e6e023c50a80eb0f7e00ac02484a705e20bdc05d8a7b019629841bd8307012636c405495e6817702fc2ba80a300260e94af340a386f6053c27d408f8056129c17882f7072a023c3df854f11aa15c41ed83dd119a1ffc05d80b1226229ec0518a6881770d5405182b0811f129c193802b094e2bbc253804905ee060c04787b915d9023e17b84a703a2023c1ed8a6301471d0c2dc408f894e074428d82f7072a0bc420f90fb10fe0e4c40c402b80921a4c25382f105ee1a3405180bb054e03ac149802b011e119c0d18dbb27de068408389f509360fbc8c2800a8177028c349868d0cd2069c05d813f035a125c0a48467237102ee0248693094e0bdc34680bb08ce06ba05dc0a30176069c0df41af834658844f841a7874a028a05dc0490d261a34004850b08d5028e02486930d1a02ec0d380a31aa61d740ff40a3834e0bc43a88049094e0bdc3468497035e028c00489f48147004c28b80a30886164c039933b2b1906be05d8049009a1a3422e8d8e834f012425382f105ee0c3c0d38a6b05f22ab483189cc834f1ecc86b841f064e29d44ec887f019620041ce41a3942a146c83884508337119c2168113130213cc4ae407785363aaa026c693009a119c0cd405186f60e941d38012809b01441d282f105ee01341bd86931c4e068c0548113003e01dc004842a80ef129c0fb404d80a20a9c349868d0cd2048403b8d531efe125c0268e1920da1f3c3a940778d1a1a4c0d340518d261a343348077004a04840288d5318ce069e7b2847d1f0901460d38669024201dc01286931c4e319c02889f0834f1a4c34695c280ef01dc23381a38d26066e3468e18831f3c6c2458dea827f361c09040518cd2048423380770d261a340cd402f874a05d47788279005e0d04743804f01e21a7c41787ef104e3edc09f8f331e62049c73592871e4244dc27291a91e1a)) (q (ReplayFast.packedGroup 6 0x3aa088c1d3025a0444092813082770fec2bf41378ac623dc48f90da826327644e6802913b9049609283050262009c09b4131825a2762088c12d0222009c4ec4111826204440928305026f285465389de826304b431a89d9004e277a088c7b5060a0494096813b022226fc42c81308223009c3da8305024a04dc4e28859022104de4e98027237a0c14092853708ce04da09dc125060a04b44dc89fb004e27fcac28563123e48644e941378aa6386a098c2ed13cd0496096830513b2009c8de89df0c6a04944ee80290f96023c4e680b713a6154c1d483db2b1a0e9c96f81a509ea27548198a2113ae12ec7b74125826e1bd409689d9004e277c31a830527f6273405b813b2b1a04940988fb2824b0dec092859282770c1405b89cd0262047a09bc12d13b2009c4ef830507b60fe44e680b70752274a098c1a9139d04b62b5807a824b068ca5c401f803e09640fa834282230bb44f4408b811604b427f40afa086013c9ec40718ae623244808815118e219c11d87bb0e72079ca1d908d1fb2468c1f08f8d208202bc08892c706062114421869111d604ec362807110bd022e2b988c9102a08ec0458131211901c636e84090ae6232448088cb1216217440788c70f760e041b19159267a150c990869b022201c42fa8b83107220dc34888eb10ae04f4363830b0ab650ea05ec5f10c963f9a02cc2930a2e0a9c98940498e7206d4203804906ae0d4c10783ba80931ce4203844f006e21bc1a891a2806f08b402c4029804e46f43e9824f075a40d40d292a703de0bb401b80bd005209c419d872727163eac50683b70dc2542c1bc846d144100a601387d3049e0eb481a81a5254e507c0f782ed006e02f4a1f80d7068e00a41d1928700924a744fa402987da0d1c38586b720e650fc6ae86f5082a134c711828f02a204dc638829318f21794a688029024a24441bb8a15036e06d424f809f04ee2a6209bcd5d082a13f4156838b18fa04da0a8ce2309a60fb4a1f8d5d0dea10540d982192686049427e820b071604de0e98a15026634c45618a6d0b9e2a4c3d785570c9e1312092c3db0dea01ac07d8a1707d20e2c50a882d150e04cc1158865030a0e1c406852f102a10741aa80cb14f5035e19295d4817b024414f80bb8ada283201bc7d3075a4a9ca0f9035004e075c05d83af0e1e1814304943f271e00dc4fa40bb875a40d419c941f075a40d427c87d305da0ab4a1f833d28d24272017c51501020882013c0bb01ae1dfc36a87c50efa1cfc092914705f64fec2bf802708ce04dc125815522160e9402f8193012207cc126960f09a602f42da802e826f009c23380bb01ae15fc09b85151f1d04de03680bb01ae1dfc36a87c50efa0dc4366914905f64fec2229331012209a491240bd8d1202f2092c0bb0afe1f14256861727a5035e09280d7004e02ec9fd81370afe00b423381f3049a10c40b893d510da583a09bc0bb27f615fc013802d08ce049409b81f2824b02ec013846727f615fc02f8125026f09342188908824b00b407f40d7817605cc0138467005a4fec2bf80d700be51a4036820909ee03c40a381251bc2117423841258afe023c0b885692342164a06bc0bb004e4fec3e2802d08ce07cc0b9806d01ae0a8c3b4852b011e05c40e68ece81af15fcb0781a3011e05c42b482ea81770fec05d87c5011e035ca0f815500da16342d8866501c205c420b893681af02ec047802708ce04942bc876d0eea00b41ed87c50ea201b42c685a30cca03840b8852502da0bac8d081cd01fe0a4c0de81510dea04dc12184731aea3dd474c80d7264a08fc7004151ac1e11ccad74137804e285455389d3156e0dac03981f6824b02ec09283f50cf6009c3e2857d254e1dd403f81dd026e57a424c8581173904de05d802d00fe52cc0a88e5b0f8a15f410a81250cf64a9c0ee802708ce1dd40d181bf126e01b4234853914b6061c07f40bb81760a4405d83a505520e9c198832f05360dec062828d0f8a14542e48a0d09d61482062c1d313a62adc56c80c506d502ee05d827d026e41f4877832520ed04de013813704fa092c3e2910b032208f40368155283e27d424d83ef0087010c356800a826f09f403680bb026e097402f90690f8a442c1258155221e0e8c7e5876b11ca024403e806d283e1de422384a50de60cec6068663034104de13e805f0f8a055401386ed048207b403e87c502aa507c09b80ff07f6583a13ec27d0176009c1fd83f508ce172c2c99313050a0c9428a89aa850b41dc94c89f5209606ba13ec02708ce03fa05dc0bb07f60a5413482ae81770a1413e86d101760ac43e2876b1fc209d41ed828905da0b2420683010cbe0a4c16f8d6918ce18aa169c51503e10b263e2827d0ed63f84164828885631f143b58fe104fa0a1414482ed05610b260aa86d1081a1b3432f8b7885631b443b587c500da19943bc83c50de605542c9428585020a12157c7c5096e0a2c2e4428587f6023a13ec3fb034506c624381b084d30a0c04742418eee1abc506423d8f4e39f2105d257034103be937931504664c945c092132516033436d8855282203ba0d5c75d0eb6011a092c1250a3d00261d8800880ab06b40a583828013143402a824b0a1a08e400484d10611002628692a70a1a1f2c105808515860d642c1828703560aac28687cb010a410c59e85971c2e12ac79f84010012) (q (ReplayFast.packedGroup 6 0x3fc21880b513ea11640bf859d186a01b49f680750272043c0868497045a02c425e8baf009a375a021c12d0086445c4fa8a0d01ae01ec03681270aee28e2021ce19000e117405a4011861e027a005c49700d9001e005805f00f60a4c153800b09ee001c1f3805d00ae004427c903480230a4c1538011008603fa02bc4f700ba015c1f380290b020914830814f0021002e153800a813f08a40e940438b2616a40a7402f849a06040e984430aaa193406680b70c01002e13182ab00f600bc07083fd254e1f4c81a80a1004e46f4a0f920705da038c0058191049627d409e809f0085042e065811881c301ec017824b010a009c131808f01060a4c03680e12bd2042c01583410d52085c09d402f82220aac131807b004e057c017903505da0fe4019816503a62854043864f0c6a408411b82cb0ace0bd20b2c02f00f6098c155815f0526009c8de8d5d07fa285c7ca882d10ca0d3481a83f9082a0ff401391bd03a6559c0f89307070e07142fb84711c2900be13182ab00f6057c01391bd07fa00bc2c99600805f023c0af829307fa009c8de806d2bd200bc2818c0d13e900be03695e9237a00bca5c8413209637ba017ca1500da0384af49313022246f420083bf057e57ac3c0802f05a61e14099890882bf31c459e805b0052023c14983fd004e46f403695e9077227d2076c7cb00521b9c0768a23035d04f61f789f480173a3c041808105260ae4288907d02d21e6c3d0832500160fbc09e413b86820a4c0408083011e002c09d81f3126a1e74654413b811e05942988b1523a5041615f836e81db00a421086e7034206ba044c1d3034e022456a40ab83a61014b0c90d7103e2ac2045c2ed006501e61b58aa707422b12038d03110960ef2019c033011e07bc0384033811e04140458033087e023a019c13b006604ac53a80790f6229b44e382e304d900ce53a80790276023c5388033167e28540e9826d0f62271c533840902ae04cc0768d2f04f20754055413b94ea01e4019832d011d01e6045808f00f207b453d40ed8a9604cc494407994ea01e4076410587da01c2076c0ed1615030631a822f018102361be810523f224fa045c08f00e329a4045813b138e023401481f906d229cc5338a7503a6070453d826d00e250fc50a40718e721ec436f815f080e42bc2a891890c6601c446381f508961754303408d94d2022c4e3813b011a29d40e98a7b04da02140ca413b9f52271a045c08b14f604ec0138a74827703b4045813b14f5022e0b3808b14ea50fc019408b942a29a40b381d314ea0f8449e808b04d9059e0e9863514e21ebc53481e50fa60e7ca1a8a1481bf13440cf906d052a037a076ca7900f2023a05ec00b055a083c12b407980f202360198a7a80f33ea4088826d00f2455c1fd8fa90f6e28540e9808d087e29a420381b514e202aea1988c9102a152c0f1819701ce15ba03cc26d0f6e0624536403384da29e404780bd03d6074c1d58175047602ac31a9433297e232c46688b70ffe23cc33885f703d202a4a6380ed019201ac019807913521fa40b38fb714ce29cc5c09100815705240b2839700d602ac5ea41eb817a271c0e9823b03d6103c53641eb83a64bf446383f90f6207ac1038759011a1bfc21f866b0df212fc5344207a5fa233447988c912021ec433886730df61e2c177875e83d70fe411d808d087e29a439c8e0914e102f650a808f14f2154411d81d30ae602f446388c910ce24040f58a69087e299c36e8a7103a61afc83d85f714d907ae2a887b10e720f841188fd9215e468c3b094bb2a99023604689c6838309b411d8233045a29d41e589c6830b074c4e6830521fa2742032c29f052a0aac277873500ca2572046c08d14cd056e0e98aa326a653e44e741419f1624147ab405f80be01ea030c1d307aa3dacad093470446163c55640399546273c58c815a8033485c63389f4801b1434283800c802f2a140a0400d856a31f43e583a7001a081c10a400d8f960e9c0f582b518fa00a4013800d002e0064a34806500c200e41228123224a41840e0849d092e08141038343011e06144fa41eb867a0854a34806500c207aa10ad209271618ba0cfd451033e350c156821518f90296052807a842b3ee403d420f853e075c03d420b853e013c1a1811b20da03dc14a84ef01be0c5c2688a5b10b6496c04740f180be0a7c107824b010a009c10580f10536058c1458413011e19946548440841f075c14f820f01e3051c22e80f0841f082c042802703a62854add83a51f72286c4a38f4904c1075e02f80a5841e02940eb80272ad608541d287251aed08560528085004e55ac1d287251a6207fc0ef8a1483af0aa414f81d6841f0e941a5420b875610a2104c085004e47f454f81d305ea2bd40cac195142907ce0f9834a83ef068c2c941f59fb2428c11886bb108d04de3d786350ab204da0f9d4010681022e0da87af0aa2022a0f7c3ed27f507b61f8857e83cf08b4115830483bb4d5427a41d7809e0d2a0e6c3c30bd906f61d28110836f009c1d28085049612d401541a186820d2c16387f4833b009c03d4193853a02040418821033a0e249f58340830b147c01385af079e13c44054173804e16ea0b8cdcd1bfe4c34992416d811e0fb410f4155867a2e1a0a8c0271a5104f631585c9050d04c61fc8466825b147c01391bc824b0cd403d40eb85da) (ReplayFast.packedGroup 6 0x9c049400b800e002c243847f1b22098c00384fd217e209c41780a5001602cc0b782a9074e0e941988147090e1adc06a80bd073e010c3189005290a168404d8477091e248441487dd105a21c43488fb7005a357c6d28d89069204d4932843b1e1e28641f540d588fe001c6c880bf80da125c0ff40bd800e34da059c04302260a82005c043014a044c15082a9090e02cc0b783a5074e0e7c7bc80bf1c4e4b34005911709a618c41098a27200a4a740e3821b0a25002e00581fc816702f42438263000e13f485f8043014a044c1508291015220a43ee882710660e9c22e88e108fe02cc0b786311d82248475e40bd855202f4131800709fa42fc052811300860a8435b8291074e238414b847f1c5a38bc0b78631124102ce2db826316fa2e0c05984a3229e254c065817b0cda054a066ce051c1a1e946fd40a5814a0aa40168e18817b121c73140a5814a02de003802d016902961488263000e13f485f882710660e7c04782cf1706121c2458dd2803f007c9c9409f8086001c6b18d9520ea355204ec043000e365c6ad81d91a9d02667738ed320ea3d7a032c01f0319017601681db18c1010e02e82a90086017402782630696027c00382ed00ca02640a58149013a029405b800f03e102de04f82ed00ba0a5408d804f059e010c003826303ae03dc83689f703e21994b0c8ca90179029614a804f2a6a517c06683732096029204ec09f05da010c02e804f04c60d2c04c81490a5a28540a580072826019414a884907321624a2f8649013a02dc0a4906d004e073a05bc00704c6075c836409d83a617bc17f857f0c1214341898b4310d10266032809f05da026404e809900ca017414a809f05da013c021857f2a6a033405b93531dfa3bba066c315020a0e3205bc05d0132013ca9a80430afe1bd4032809f05da098c1a5811b025627dc91782050d2e0d643d580b72b1a007417195d2816f001c0a38f2f0062480c79c409980ca027c17680990b26010c02e804f0022009c1d7853d010d0266032809f03a60bb4021805d009e098c1a5812b0bde001c37a857f06ea0ebc06b84f50cca550418a8267105a219404c958d003a195c03980cd01f242cc1018157070d026606b81d3028e061404980730f5e0be416583e504bd019602e8295013e010c02782630696046c003830d00ca504c9729437029605243d083732c12412c04c80a5831627d204cc84909825522032c05d09de0c34188809f05da010c0278263069604ac2f7809900ca02945608aa3139e3f3455c40a5800e13040f88443014a171c6bd802f20da01cc013958c814b001c131895d219a202a032c30d00ca10842e3906c813313bc28a807989ea1b9c06a961280c7074c1da823715022a8c56089cf016e3f941b1405d800e010c04f82ed00c60a4418f831d074a0e3c1d38263005a357427e8f95104e20cc02e837b00eb074c1da823715022a8c56089cf016e58b449f405d805a0dec1678011004e021c208809900f201d402e8515170613ac7184099a77622cc3ac950480f30dec008807905c20e6428a84f309e2089c2bd80d880f310dc0e9837b027e01e2031c09f04c6001c156827f05ce0a043f582ed00860bfc04c8d7900c60cac05280e109a203cc727800f1e2503ce1318007055a052408d812b013e09fc0ac88490366072c0e482050f56285411b8aa3146e2aec29f924481c3098c00382ad04fe09d407040a580c60cac1318007013e1fac02182ad04fe02646bc847280c7098c003809f0fd6010c156827f013235e417682e705060bfc1a580a501e606b483486b7046e2a04551806301fe003c9a88ac081ff15fc38a86d307661c2c285850d158637e40fd8abd0a921472079c263000e0ab413f827505da03860e9823715022a8c4e79353127e47e41b040a58086098c003809f055a026417382ed01c206b40c180a481c3010c131834b0d52001c04f87eb055a09fc6bc8281050605640708d871c7625742c986e519fa05ac59783b281c3010c131834b1af20a3c2c986d30fea114c307857900f5026604c911681af2a040ad8157139d026604c832b013e098c00382ad03a609fc173828105da056402180d709a2052429680e11c9e075cb07822881c3052408d8849039208149ea85770865035e003834f13a603e4039836a8133027c0218ab704c6001c15683e9105e1a4413f828105da035c0ba8099000e06b4131950112ba228c05240d781c2035c4e940e387c6021a06bc0d703e103861318007055a0d2c4e980e102e6147a070c00701ae35a497c8c671e05035e00b9220813f010c04793fb00f502666bb8d3117ba07fa021c323064a0c640218099051a445a021c0430262026400381ad07b6074c04f85ef051a2a9c1b589d301e601cc2438d9c813f023c0968007035a098c39595051b0e0ab42438c7d27ae0a340c340998632010c04f8295008604c4021809f013205f41f984668133023c04c84c108ce01b41f9929b0d9d027e23383f904c6027c0df81a308ce01ec27085770b55026604781d301520f6c38f870f013257a45628aa712920daa04fc007053101d6a38827280bb51c46994043863204b40218f8e809b001c05a40438086168c0269117141a27d4093807b02ee1d3a026c007009a2c8405a845900da125ca3e84871c990136131800709fa55047ca882d10ca20bc3488827107a)))) (q (q (ReplayFast.packedGroup 6 0x3c009806705da09fc23381d32992000c9a9935f0c6a00f2009c263001600c402180130682011415b80310086098c005801306820114aee8001000e051c026804f001e361c6ae8267104e20f4029809e8027001c026804f001e361c018846707fe028c00c400f84c6002c003804d04d600c4021800f00ce0294172819b0681003e131800b000e01340278d5d04ce209c41e8031000203e4021800f0682051c02285b32bba4e4409282a5299e10b40dd808f1dfa026c167801e801f013402782630016001c1358031000203e4233800f09c210b400983f907e605640d18201011e040c03d806d0aee006c3c081f7284a41cc01d404d8062002c0218263068625941a34031825a001c00080b4803f353448a8d828033001c0008da08027002c1318007055a1fac0b6400f87f61b4412686b707f61b4400f4001825a006400780130002017c026805d00860cf40188265104e20f402295dd01323cda02ec0450136048c863404d801e3e3a00cc00b001e098c0218343000225947c740138026013c009805f001e002c02181f1052a3b9c67d8f831e9606e4762401380be003c7bf806d091e29647a5400f8002002c02182630026003c027834305b20172007c0130002002c0038263055a003c02285b3272204940a284b303460d92007c2630016001c156801300325804005804318fa019c7f482ed001e060c9a940138032000402f80310016010c13180130bde0a5402790d30686550449382d91f2a0274413882d016203a40738fb710ca12042449601222e0f6c0908f4f0ce2047c47888f711de48d445b88a512022b0c873931f092a10f42b085d7070d004e00c80010256002c0038263055a004c02285b3272204940d180d68027386402f803104c635747ca88270026019424486b7009a20a43ee8fb71e9e033c4d3926519c22e02032c05f0062098c6ae8f95104e004c00c86b7009a20a43ee882f0fde3edc0038e1f1bfe05c406789a724de2e0437e915c809b098c0058d5d00be0004095818f120a3bfa009c03104c635747ca88290fba006402f8013009a122470c8f8905d23d3a026c00704c6019470f40138062098c6ae8f9510521f7441787ef104e3edc005800700be0004095818f028237b477f80130902135c02640198002017c005804304c60064027834305b20174131800100be006402780070016010c1a182d9052a027424486b48033002c021800704c60ab46a98019014b17ac03392ff05ca382c08b409d9c4237546ee8bed1bda06e46ff4065a95605c202fc00103a618d402f80a480bb58840364053833a028a023c1d302ea01cc91081c301a20bd201fc7eb006500f6003804f2a0900060058007000206b401e939d022100f60058007000206b401e811102fe07c201ec00b0586001c00081ad04c6010c1a3826b068200f423381d307fe0fe431a81a326bd00f638380018062098c005800700860d1c1358265105e1fbc048803d008e00fc88b84d900023c6c7b992532a023d4a000c0470016098c0038043068e09ac048803d007e445c26f85bd00a6386c2338f1703a20002029c0470016098c0038043068e09ac048803d007e445c26c84df0062099441788290fba1fbc4138fb7090201347a7950118ce3d62026c5bd0062124c067403f800e4be422e803f1aa5011e0058263000e010c1a3826b00620994417803d012220a43ee87ef104e0d0473491bb008e119c22483ff07f20fcc10981590205011e0218e370b7a3edc0188dbd164212046338e4d019e014c0568492807f5404a9e8f72807b002c1318043068200f401f846707fe028a01fc0310016098c02183470122122c243803f007a11fc132882f0fde011c4709253031d011e0669116807f121c0058263000e010c1a38091006209ac132834102aa398c63388e11c9100f6243800b04c6001c02183470122117405f8e26803f0f6c01381a30155002e003802d00160fa441688eb003e00fc1978337028e011c02180071ac6369c01e81ab12ad00fe00f8007001600b469d8263007e180c26f8da6807f007c003803f0662051c005802d1a76010c6b185bd08620f048f3403f803e00b4059804c803f002c01680070552007ca829117007e0cdc86a811d057600b47c7403f800e0aa4016800b003e541414883e9104e20cc02e80a91efe00fc2de82631d8a0b545c180b72475007e1d2804300ca0cdc00f806505520cbc016800b07d220b44758337013a04ac1488e1913ea117c05e82971d9102f688b83e910521f7441787ef104e3edc01f85bd00160e941d3802d09ba135c76380d5092645ea04ec043000e10c422e955d1dd611947c540658552002c0168065013a445c05e8e6909be3e1205ec06500ba02a4154809d222e1adc14883e910521f7441787ef104e3edc01f85bd00160e941d3802d06f603bc05e84d909be03567b78df71e9d02f614b8e3280bb0194198800b00b902de8bd892f2429027619885bd001600b4021800708621174725955d1dd6479c0ef8f8480cb0aa4005802d04c6019488b82d101c9019602182a1022600b422e8e18801702dc005832f000e01940a394c1104e0cdc13182a9052203f423f8109013902de05b806580160cdc021806505520a4401890bf104e002c19b802d090e122c01885b70086094c70c8ddb1ba6387422e85d30d3644cc91d40a580f6) (ReplayFast.packedGroup 6 0x32004c00500060e94000807b0496091c11c8085004e0874056829301060b14004800b0d3a0f4c0f091db08265334006400b8496091c0568ff100160d2c1a081f30d5202743ce80be80170214125802700560042004cf09019e0104015805303e50016001807b010a092c0138001074a06943e58251001201e40e98a1501822a8a000c00500060e9410e829f05560a5404c807b004e1434284824b010a0034005801302962124000802b018601a2009c2ab053e0244001940901761654b07809a8017585c83e832303ad001600183a5043a0014005829d04e2026403d80270a12021400680f101b20c8419c8401029a41a4a97400b800a000c1d2807b004e000c2848085001a0874022829300160046052806c801b14b41268aa315822b0c55b8ab925ae012a005c00303220204041821d008620845ea83d3032500160c1800380060014005807b004e003414f80130b26021c0088a8115821b740e98aa3046e24fc43d890b26ca2ada008c59303e2164c07c80110a2a35a427580c507a24f5a009c00d04de09c4145807b004e001410e806302d2035405185af002657ac186904b0b1627d2009c26f051605a403a827100c6035414f89690492027c0e680cc801b01ec013800b000a003401d80930026013c2608df30039004e01d81d3055a013413a81a300222a8c4e78a81158208d44f791f92389004602381a8801b002c002821d049a07dc2c982ad01621304006851500bd003605895eb12ba030c18690cc801700440f881d3000a004407c800b0026009c04987af034a014410e800d1546273c5408ab900722adc11a89ef10f622dc42e85d7022a135426d8584801b03e40138093001a0dac03989d2802716fc030401180160a7c002821d00f6009c02887cb034a4d4c9af8017001a02bc6c3820d0c5e030c00a84970b3646e2006c29f034a1f2c06e826f04e20a2c006833f0d961fd4385833b0652004406180ab09521322008c027020202e47a18a150aae3462006c1a50f964e2c0068a3108e500362718a0d004a18ba005c005043a01ec01381a5001600ec049800d03e2013c01383af003900360e9803f01ba02f415680c3015209d40118aa3046e273c540808d1571002e03d81a50f96001410e800b009e0a54304800d00fe02bc210854726a6017c03b82150186025c2cd8066801b009c0e983af00224d4c9af80170176003431a80d08023018c019400b80f60694002821d007e037405e80a9018601949a94005852601ac0e98005154608dc4e78235011e093449f887b101e43b455c931306362a02002c2ab05260a74035821d001601340088593016200bc052800501b600f400c8095091a00c2008c29300ae0aac10e80dd053a002c0268c7918e201ec0d280ed00b60172005c1d3052617dc04782f503522ac4005802715ea088c2c98293011e002c01381d30bee0a7410e80b10aaa029428a80db038a004a005c1d30bee0bd455881a9076a17cc14e806b043a147c00881070b26520c171911521ae016406380c9006a0f6c009800b04f60894335812f0111023e149808f00af015c03d408f85560a740af807a80bb0a7402e801680f3023c14e8d8680a30a7c14594ed01a501161568c7d00c900060a58143009e0aac0eb906d08ea03dc4fb80450a1e21240e48000808b013c15581d703e2583c10580f5016d00b61258fb91381008e02680f908b6014200ec023003a1d5c0224003805a0aa4001403380f200ca06ec1dd006503660db80328003000406f40d780024eca015c02b0065025e04b803281ab157c01940d180020662067ce6d0065033669e80328187202c01940bf995200ca05ecb37006502de0008e9681670b3c1b640b1a76200ca056d2a3006502ae09480328153468401940a5abd200ca051d1d30065027e1608032813b381c019409b80024bba04cd4e30065023e0008e8c80ef1154019407581ba00ca033c0011d2901960008d4280c74d5c019405f80024bca02ec0011c45014e15e803280a3000473d404d80023a02022c0011cfd010e1708032807b0004755403b800234fa018c0011b95008e0008e82803f00046a3401d80023a1200dc0011c5100660008ea480270004750400f800206c4248400b800239c2002c0011d3d000e153839f0002000c1d3800500160cdc007838f074a0a6c1bd80751a82294c03a802700a200640e9400b8002000c1d38005001e0e94179838f0536004c6a0800b26010066043801d2b1a088c0e1400f874e00141bd83db07fe0e941c7808703a60ed400781c3083621eca16880f13ba2a348d282f4801f273c0318a8115820c04551823506b60b3435f8ab6800b0004002829b00060e941c7837b003201d46a08151001d006600083a5000a0a6c1c7877f0026003c6a0401380021dfc56180531d5e3a2c3ad8ea6800b044c1d2838f05360dec0028331000201d46a0807b004e003e0e180e31429001600083a5071e0a6c1bd800f260201d4000829b26020c641978004801f0a6c00081b08017021c000875929d5001e0008eac800b000403b8dcd1a9231247158eaf000a030a001c39f054e0e941d3837b002200040de808f059e0e3c1d283a705220a6c013808703a639c474f8ea11a8a4b6c12a85d3170619ac023883515462a04560823700461572000c12d04c6002c003804d04d600c400080f90086)) (q (ReplayFast.packedGroup 4 0x84435f93fe800f04dc0e940058002074c3278029004e0d5457a810b1585000e000807b206a0fe4001829f004e0ebc233800e800704b4000807b0116002c81a800305160fe40508029000e0014000807b014240d41fc8003049e1f4c2a2800701160c8450a82c300120c14099836a801300040e9800b0f5e193c50a8029019600244ee89cf139617dc9c3806f0e7201c416e83cd1db21af4159400980e60572002c001000a00040e987af07f228540f3864f08160f6c065800913ba273c4e594150bee1ce402481b5079a23b44e486d9095d002600081d30f5e0fe450a807302f205fc5608a930cba1bdc01b4007853a119c05a4003825a00040e9807b0116002c81a83f9142a0f6c001833d026e00040e9802905ea08dc2fb80070079000e000800900f6022c005903507f228540e983db005204dc0e982f5046e0c142fb8002801304b4004400b8002074c014802706aa2bd44ef8a5515850026000807b206a03ec007400585ea0c141c082cb296a1452001c04d003e05fc00d4001800601ec125800500020e9410e829f05560a5402a809f00123ee44048085004e00b402f800c80130d641c640058002000c1d2807b004e02140028009053a0a2c0d68fb9173a03c40064009800a000400183a500f6092c11c8085004e00247dc895d01ae) (q (ReplayFast.packedGroup 1 0x9c001825b000a01ac010807d02c646b40758161014e55ac059826a800b000403d80030a1240d41fc8a1503a6022c1ed8029000a0824003823706d6) (ReplayFast.packedGroup 0 0x1073e000403d92a70002022c03d824f0052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32917 : (runProg 6 (evenMask 217) (s32917,get4 s32917 0) p32917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h38 h44 h84 h86 h88 h90 h100 h102 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s32917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z723 u110 110),(R (R Z5014 u100 100) u106 106),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1550 u86 86),Z6119,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2673 u20 20),Z7008,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u84 Z175 84),Z3619,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z949 84),(R (R (R Z5342 u22 22) u86 86) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z6438,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u88 Z2892 88),Z7235,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u88 Z393 88),Z3847,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1247,Z5463,Z1247,Z1247⟩,⟨Z2238,(R Z6686 u44 44),Z2238,Z2238⟩,⟨(R Z3094 u44 44),(R Z7662 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z582,Z4757,Z582,Z582⟩,⟨Z1404,Z5895,Z1404,Z1404⟩,⟨(R u49 Z2510 49),Z6837,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3229 u110 110),(R Z7847 u44 44),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z751 79),(R (R Z5085 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1631 u24 24),Z6162,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),Z7036,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3683,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1010 84),(R (R Z5362 u22 22) u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2013 104),Z6486,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2932 49),(R Z7285 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1319 90),(R Z5635 u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2338,Z6722,Z2338,Z2338⟩,⟨Z3116,(R Z7701 u110 110),Z3116,Z3116⟩⟩,⟨⟨Z609,Z4837,Z609,Z609⟩,⟨(R u90 Z1432 90),Z5995,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2535 113),(R Z6876 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z786 79),(R Z5141 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1789 u33 33),(R Z6218 u110 110),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7123 u44 44),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3739,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1065,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1065,Z1065⟩,⟨(R Z2107 u33 33),(R Z6586 u110 110),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2986,(R Z7373 u110 110),Z2986,Z2986⟩⟩,⟨⟨Z486,(R (R Z4262 u22 22) u86 86),Z486,Z486⟩,⟨(R u90 Z1335 90),Z5742,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u38 Z2356 38),Z6753,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3153 127),Z7730,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4918,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1479,Z6034,Z1479,Z1479⟩,⟨(R u113 Z2569 113),Z6904,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5187,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1873 38),Z6306,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2849 127),(R Z7166 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3794,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 Z1158 88),(R (R Z5407 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2155,(R Z6654 u44 44),Z2155,Z2155⟩,⟨(R u127 Z3045 127),Z7606,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4454,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1362,(R Z5783 u100 100),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6815,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,(R Z7812 u110 110),Z3200,Z3200⟩⟩,⟨⟨Z691,Z4953,Z691,Z691⟩,⟨Z1510,(R Z6082 u44 44),Z1510,Z1510⟩,⟨(R u113 Z2624 113),Z6971,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z732 15),(R Z5039 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6134,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2688 84),Z7014,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z194,Z3637,Z194,Z194⟩,⟨Z969,(R (R Z5348 u22 22) u86 86),Z969,Z969⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6458,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u104 Z2899 104),Z7245,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3858,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1259 u26 26),(R Z5471 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2275,(R Z6695 u110 110),Z2275,Z2275⟩,⟨Z3099,(R Z7674 u110 110),Z3099,Z3099⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4786 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5954,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2518 49),(R Z6852 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3235 63),(R Z7851 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z758,Z5091,Z758,Z758⟩,⟨Z1655,Z6182,Z1655,Z1655⟩,⟨(R u113 Z2745 113),Z7050,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z3697,Z247,Z247⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5367 u22 22) u86 86),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2065 104),Z6502,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2947 113),(R Z7289 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,⟨(R u90 Z1323 90),(R Z5692 u106 106),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2342 u110 110),Z6728,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3120,(R Z7708 u110 110),Z3120,Z3120⟩⟩,⟨⟨Z613,Z4857,Z613,Z613⟩,⟨(R u90 Z1436 90),Z6007,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2541,(R Z6880 u110 110),Z2541,Z2541⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z790 79),Z5147,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1810,Z6225,Z1810,Z1810⟩,⟨Z2806,(R Z7141 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3759,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1072 u86 86),(R (R Z5393 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),Z6595,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2992,Z7397,Z2992,Z2992⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R Z4276 u22 22) u86 86) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1339 90),Z5750,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2360,Z6762,Z2360,Z2360⟩,⟨(R u127 Z3164 127),(R Z7788 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4939 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,Z6042,Z1490,Z1490⟩,⟨(R Z2593 u98 98),(R Z6913 u110 110),(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨Z139,Z3591,Z139,Z139⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5315 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u38 Z1881 38),(R Z6331 u44 44),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2859,Z7170,Z2859,Z2859⟩⟩,⟨⟨Z364,Z3816,Z364,Z364⟩,⟨Z1167,(R (R Z5411 u22 22) u86 86),Z1167,Z1167⟩,⟨(R Z2214 u44 44),Z6662,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3056 127),(R Z7629 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4506,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1369,Z5824,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6820,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,(R Z7835 u44 44),Z3208,Z3208⟩⟩,⟨⟨Z702,Z4965,Z702,Z702⟩,⟨(R (R Z1525 u22 22) u26 26),Z6090,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2635 113),(R Z6978 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z742 79),(R (R Z5076 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6146,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),(R (R Z7027 u44 44) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3644,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5352 u22 22) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1998 u40 40),Z6470,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u88 Z2903 88),Z7263,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1265 90),(R Z5598 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2290 u100 100) u106 106),Z6703,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3107,(R Z7680 u44 44),Z3107,Z3107⟩⟩,⟨⟨Z600,(R (R Z4791 u22 22) u86 86),Z600,Z600⟩,⟨(R u90 Z1423 90),Z5962,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2527 113),(R Z6859 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3247 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z762 15),Z5116,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 (R u34 Z1723 34) 38),Z6198,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u38 Z2756 38),Z7062,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u38 Z262 38),Z3706,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1037,(R (R Z5371 u22 22) u86 86),Z1037,Z1037⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6518 u110 110),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u113 Z2956 113),Z7332,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z470,(R (R Z3986 u22 22) u86 86),Z470,Z470⟩,⟨(R u90 Z1327 90),(R Z5713 u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2347,Z6739,Z2347,Z2347⟩,⟨Z3124,(R Z7719 u110 110),Z3124,Z3124⟩⟩,⟨⟨Z617,Z4903,Z617,Z617⟩,⟨(R u84 Z1440 84),(R Z6015 u110 110),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2545 49),Z6884,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3543,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z810,(R Z5156 u100 100),Z810,Z810⟩,⟨(R Z1814 u100 100),(R Z6275 u44 44),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2820 63),Z7150,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3763,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1141,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1141,Z1141⟩,⟨Z2135,(R Z6611 u44 44),Z2135,Z2135⟩,⟨(R u90 Z3004 90),(R (R Z7479 u44 44) u110 110),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z512,(R (R Z4290 u22 22) u86 86),Z512,Z512⟩,⟨Z1344,(R Z5764 u100 100),Z1344,Z1344⟩,⟨Z2364,(R Z6789 u110 110),Z2364,Z2364⟩,⟨Z3177,(R Z7793 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z671,(R (R Z4944 u22 22) u86 86),Z671,Z671⟩,⟨Z1494,Z6055,Z1494,Z1494⟩,⟨(R u49 Z2597 49),Z6923,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨Z152,Z3602,Z152,Z152⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1913,Z6346,Z1913,Z1913⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7183 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3828,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5415 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2223,Z6670,Z2223,Z2223⟩,⟨(R u127 Z3063 127),(R Z7639 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4735 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1388,(R Z5847 u106 106),Z1388,Z1388⟩,⟨(R Z2477 u44 44),Z6826,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3216,(R Z7839 u110 110),Z3216,Z3216⟩⟩,⟨⟨Z709,Z4988,Z709,Z709⟩,⟨Z1530,Z6095,Z1530,Z1530⟩,⟨Z2652,(R Z6987 u44 44),Z2652,Z2652⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z747 79),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1627 u24 24),(R Z6154 u110 110),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2727 113),(R Z7031 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3663,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1006 84),(R (R Z5358 u22 22) u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2006 104),(R Z6478 u110 110),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2920 49),(R Z7279 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3873,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1315 90),(R Z5611 u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6713,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3111,(R Z7684 u110 110),Z3111,Z3111⟩⟩,⟨⟨Z604,(R (R Z4797 u22 22) u86 86),Z604,Z604⟩,⟨(R u84 Z1428 84),Z5978,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2531 113),(R Z6870 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3505,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u15 Z766 15),Z5124,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1770,Z6210,Z1770,Z1770⟩,⟨Z2781,Z7107,Z2781,Z2781⟩⟩,⟨⟨(R Z294 u86 86),Z3721,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1046 u22 22),(R (R (R Z5376 u22 22) u86 86) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,Z6530,Z2083,Z2083⟩,⟨Z2968,Z7351,Z2968,Z2968⟩⟩,⟨⟨(R Z482 u26 26),Z4074,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1331 90),Z5731,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2352,Z6745,Z2352,Z2352⟩,⟨(R u63 Z3128 63),(R Z7726 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4910,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1465,Z6023,Z1465,Z1465⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6895,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3560,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 Z1822 34),Z6286,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u127 Z2840 127),Z7161,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3771,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1151 u24 24),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u34 Z2145 34),Z6619,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3018,Z7575,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4302 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1355,(R (R Z5772 u100 100) u106 106),Z1355,Z1355⟩,⟨(R u38 Z2368 38),Z6809,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3195,Z7806,Z3195,Z3195⟩⟩,⟨⟨Z683,(R (R Z4948 u22 22) u86 86),Z683,Z683⟩,⟨Z1499,Z6070,Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6960,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3318⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3615,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z935,(R (R Z5325 u22 22) u86 86),Z935,Z935⟩,⟨(R Z1922 u102 102),(R Z6430 u44 44),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2886,Z7227,Z2886,Z2886⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3832,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5442,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2230,(R Z6679 u44 44),Z2230,Z2230⟩,⟨Z3080,(R Z7655 u44 44),Z3080,Z3080⟩⟩,⟨⟨Z573,Z4749,Z573,Z573⟩,⟨Z1393,Z5875,Z1393,Z1393⟩,⟨(R u104 Z2498 104),Z6831,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3225,(R (R Z7843 u44 44) u110 110),Z3225,Z3225⟩⟩,⟨⟨(R Z719 u110 110),(R Z5002 u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u90 Z1538 90),Z6103,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2669 u20 20),(R Z7004 u44 44),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z727 15),(R Z5017 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1553,Z6122,Z1553,Z1553⟩,⟨(R u84 Z2680 84),(R Z7011 u44 44),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u84 Z181 84),Z3620,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z950 84),(R (R Z5344 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u38 Z1933 38),Z6439,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7236,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 Z394 104),Z3848,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1248,(R Z5465 u100 100),Z1248,Z1248⟩,⟨Z2240,(R Z6690 u110 110),Z2240,Z2240⟩,⟨(R Z3095 u44 44),(R Z7663 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z586,(R Z4761 u106 106),Z586,Z586⟩,⟨Z1413,(R Z5939 u110 110),Z1413,Z1413⟩,⟨(R u49 Z2511 49),Z6838,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),(R Z7848 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z752 79),(R (R Z5086 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u88 Z1643 88),Z6163,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2739 113),Z7047,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3684,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u84 Z1011 84),(R (R (R Z5363 u22 22) u86 86) u100 100),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2015,Z6487,Z2015,Z2015⟩,⟨(R u113 Z2940 113),(R Z7286 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1320 90),(R Z5636 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2339,Z6723,Z2339,Z2339⟩,⟨Z3117,Z7702,Z3117,Z3117⟩⟩,⟨⟨Z610,Z4838,Z610,Z610⟩,⟨(R u90 Z1433 90),Z5998,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2536 113),(R Z6877 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3522,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z787 79),Z5143,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1791 u33 33),(R Z6219 u110 110),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7124 u110 110),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3741,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1069,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1069,Z1069⟩,⟨(R Z2108 u33 33),(R Z6587 u110 110),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z2987 u26 26),Z7387,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4266 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1336 90),Z5746,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u38 Z2357 38),Z6755,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3154 127),(R Z7772 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4919,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1480,Z6035,Z1480,Z1480⟩,⟨(R u113 Z2572 113),Z6905,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z864,Z5188,Z864,Z864⟩,⟨(R u38 Z1874 38),Z6314,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2850 127),(R Z7167 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z349,Z3799,Z349,Z349⟩,⟨(R u88 Z1159 88),(R (R Z5408 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u34 Z2156 34),(R Z6655 u44 44),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3049 127),(R Z7619 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4470,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1364,(R Z5785 u100 100),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6816,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3201,(R Z7813 u110 110),Z3201,Z3201⟩⟩,⟨⟨Z693,Z4955,Z693,Z693⟩,⟨Z1516,(R Z6083 u44 44),Z1516,Z1516⟩,⟨(R u113 Z2632 113),Z6973,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3420,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u15 Z735 15),(R Z5040 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6135,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2691 84),(R Z7022 u44 44),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5349 u22 22) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6459,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u88 Z2900 88),Z7246,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨(R Z1260 u26 26),Z5504,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2278,(R Z6698 u110 110),Z2278,Z2278⟩,⟨Z3100,Z7675,Z3100,Z3100⟩⟩,⟨⟨Z593,(R (R Z4787 u22 22) u86 86),Z593,Z593⟩,⟨(R (R Z1420 u20 20) u26 26),Z5955,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6854,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3238 63),Z7852,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨(R u15 Z759 15),(R Z5095 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6183,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z7051,Z2750,Z2750⟩⟩,⟨⟨Z249,Z3699,Z249,Z249⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5368 u22 22) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2076 104),Z6503,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2952 113),Z7290,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨(R u90 Z1324 90),(R Z5709 u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2343 u110 110),Z6729,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3121,Z7709,Z3121,Z3121⟩⟩,⟨⟨Z614,Z4858,Z614,Z614⟩,⟨(R u84 Z1437 84),(R Z6010 u44 44),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2542 49),Z6881,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3264⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3538,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u79 Z791 79),(R (R Z5150 u100 100) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1811,Z6226,Z1811,Z1811⟩,⟨(R u63 Z2811 63),Z7142,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3760,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1074 u86 86),(R (R Z5394 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),Z6598,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u90 Z2995 90),Z7423,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4282 u22 22) u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1340 90),Z5751,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2361,Z6768,Z2361,Z2361⟩,⟨(R u127 Z3165 127),(R Z7789 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4940 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1491,Z6050,Z1491,Z1491⟩,⟨Z2594,Z6914,Z2594,Z2594⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨Z141,Z3594,Z141,Z141⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5316 u22 22) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1897 u33 33),(R Z6334 u110 110),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2860,Z7171,Z2860,Z2860⟩⟩,⟨⟨(R Z375 u40 40),Z3823,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1181,(R (R Z5412 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2217,Z6663,Z2217,Z2217⟩,⟨(R u127 Z3057 127),Z7630,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4562 u100 100) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1381,(R Z5839 u106 106),Z1381,Z1381⟩,⟨Z2454,Z6823,Z2454,Z2454⟩,⟨Z3210,(R Z7836 u44 44),Z3210,Z3210⟩⟩,⟨⟨Z703,Z4979,Z703,Z703⟩,⟨(R (R Z1526 u22 22) u26 26),Z6091,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2636 113),Z6979,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z743 79),(R (R Z5077 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6147,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),(R Z7028 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z218,Z3649,Z218,Z218⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5353 u22 22) u86 86) u100 100),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2001 u40 40),(R Z6474 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7268 u110 110),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1267 90),(R Z5601 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2291 u106 106),Z6706,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3108,(R Z7681 u44 44),Z3108,Z3108⟩⟩,⟨⟨Z601,(R (R (R Z4792 u22 22) u86 86) u106 106),Z601,Z601⟩,⟨(R u90 Z1424 90),Z5963,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2528 113),Z6860,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3498,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u15 Z763 15),(R Z5117 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u34 Z1726 34),Z6199,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2764,Z7066,Z2764,Z2764⟩⟩,⟨⟨(R Z268 u22 22),Z3716,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1038,(R (R Z5372 u22 22) u86 86),Z1038,Z1038⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6522,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2958 113),(R Z7338 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z472,Z4002,Z472,Z472⟩,⟨(R u90 Z1328 90),(R Z5714 u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2349,Z6742,Z2349,Z2349⟩,⟨(R u63 Z3125 63),(R (R Z7723 u44 44) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z618,(R (R Z4905 u22 22) u86 86),Z618,Z618⟩,⟨Z1452,Z6018,Z1452,Z1452⟩,⟨(R u49 Z2546 49),Z6889,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3553,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1815 u100 100),(R Z6278 u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2826 63),(R Z7158 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3764,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1142,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1142,Z1142⟩,⟨(R u34 Z2141 34),(R Z6614 u110 110),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u90 Z3006 90),(R Z7481 u44 44),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4294 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1345,(R (R Z5768 u100 100) u106 106),Z1345,Z1345⟩,⟨(R u38 Z2365 38),Z6790,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3182,Z7794,Z3182,Z3182⟩⟩,⟨⟨Z677,(R (R (R Z4945 u22 22) u86 86) u106 106),Z677,Z677⟩,⟨Z1495,Z6058,Z1495,Z1495⟩,⟨(R u49 Z2598 49),(R Z6928 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨Z159,Z3604,Z159,Z159⟩,⟨(R u90 Z910 90),(R (R Z5321 u22 22) u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1918 u102 102),Z6406,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7216,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3829,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1218 88),(R (R Z5416 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2224,(R (R Z6674 u44 44) u110 110),Z2224,Z2224⟩,⟨Z3068,Z7640,Z3068,Z3068⟩⟩,⟨⟨Z562,Z4738,Z562,Z562⟩,⟨Z1389,(R Z5849 u106 106),Z1389,Z1389⟩,⟨(R Z2478 u40 40),Z6827,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3218,Z7840,Z3218,Z3218⟩⟩,⟨⟨Z711,Z4991,Z711,Z711⟩,⟨(R u90 Z1532 90),Z6098,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2653,(R Z6988 u110 110),Z2653,Z2653⟩,Z3366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z748 79),(R (R Z5082 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1628 u24 24),(R Z6155 u110 110),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2731 113),(R Z7032 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3670,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5359 u22 22) u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2007 104),(R Z6479 u110 110),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2921 49),Z7282,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1316 90),(R Z5614 u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2295,Z6714,Z2295,Z2295⟩,⟨Z3112,Z7685,Z3112,Z3112⟩⟩,⟨⟨Z605,(R (R Z4798 u22 22) u86 86),Z605,Z605⟩,⟨(R u84 Z1429 84),Z5982,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2532 113),Z6873,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z767 15),Z5125,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1786 u33 33),Z6211,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2790,(R Z7113 u44 44),Z2790,Z2790⟩⟩,⟨⟨(R Z295 u102 102),Z3722,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1048 u22 22),(R (R (R Z5377 u22 22) u86 86) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2084,Z6578,Z2084,Z2084⟩,⟨Z2971,(R Z7365 u44 44),Z2971,Z2971⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4126 u22 22) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1332 90),(R Z5735 u106 106),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u38 Z2353 38),Z6746,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3140 63),(R Z7727 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4911 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,Z6026,Z1470,Z1470⟩,⟨(R u49 Z2550 49),(R Z6896 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1828,Z6287,Z1828,Z1828⟩,⟨(R u127 Z2841 127),Z7162,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3773,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1153 u24 24),(R (R (R Z5402 u22 22) u86 86) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,Z6622,Z2146,Z2146⟩,⟨(R u63 Z3024 63),(R Z7584 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4306 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1356,(R (R Z5773 u100 100) u106 106),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6810,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3196,(R (R Z7808 u44 44) u110 110),Z3196,Z3196⟩⟩,⟨⟨Z688,(R (R Z4949 u22 22) u86 86),Z688,Z688⟩,⟨Z1500,Z6071,Z1500,Z1500⟩,⟨(R u113 Z2621 113),(R Z6967 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3319⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3616,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),(R (R Z5326 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1923,(R Z6431 u44 44),Z1923,Z1923⟩,⟨(R u104 Z2888 104),Z7229,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z390,Z3842,Z390,Z390⟩,⟨(R u88 Z1228 88),(R Z5447 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2235,(R Z6681 u44 44),Z2235,Z2235⟩,⟨Z3086,(R Z7656 u110 110),Z3086,Z3086⟩⟩,⟨⟨Z576,Z4750,Z576,Z576⟩,⟨Z1394,Z5879,Z1394,Z1394⟩,⟨Z2499,(R Z6834 u44 44),Z2499,Z2499⟩,⟨(R Z3226 u110 110),(R (R Z7844 u44 44) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z720 u110 110),Z5008,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u90 Z1539 90),Z6110,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2670 u20 20),(R Z7005 u110 110),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z728 15),(R Z5018 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6123,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2682 84),(R Z7012 u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u84 Z184 84),Z3632,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z951 84),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u38 Z1934 38),Z6442,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u104 Z2897 104),Z7237,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3849,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1256 u26 26),(R Z5469 u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2241,(R Z6691 u110 110),Z2241,Z2241⟩,⟨(R Z3096 u44 44),Z7665,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4767,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5943,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2514 49),Z6848,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3233 63),(R Z7849 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z754 79),(R (R Z5087 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u88 Z1646 88),Z6166,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2743 113),(R Z7048 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3686,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1012 84),(R (R Z5365 u22 22) u86 86),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2029,Z6490,Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R Z7287 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1321 90),(R Z5656 u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2340,(R Z6726 u44 44),Z2340,Z2340⟩,⟨Z3118,Z7703,Z3118,Z3118⟩⟩,⟨⟨Z611,Z4848,Z611,Z611⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5999,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u113 Z2538 113),(R Z6878 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),Z5144,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1808,Z6222,Z1808,Z1808⟩,⟨(R (R Z2804 u86 86) u102 102),Z7126,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨(R Z1070 u86 86),(R (R (R Z5390 u22 22) u86 86) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2109 u33 33),Z6591,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z2989 u26 26),(R Z7390 u44 44),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4270 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1337 90),Z5747,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2358,(R Z6759 u44 44),Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z7783 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4920,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,Z6038,Z1481,Z1481⟩,⟨(R u113 Z2574 113),Z6906,(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5190,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1875 38),Z6326,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2852 127),(R Z7168 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,Z3800,Z353,Z353⟩,⟨(R u88 Z1161 88),(R (R Z5409 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,(R Z6658 u110 110),Z2189,Z2189⟩,⟨(R u127 Z3050 127),(R (R Z7623 u44 44) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4486 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1366,(R Z5786 u100 100),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6817,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3202,Z7815,Z3202,Z3202⟩⟩,⟨⟨Z694,(R Z4956 u100 100),Z694,Z694⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z6086 u110 110),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2633 113),Z6974,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z739 15),Z5052,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6138,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2694 u100 100),(R Z7023 u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3641,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z999 84),(R (R Z5350 u22 22) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u38 Z1944 38),Z6462,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7260 u44 44),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1262 90),(R Z5591 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2287,(R Z6699 u110 110),Z2287,Z2287⟩,⟨Z3101,(R (R Z7678 u44 44) u110 110),Z3101,Z3101⟩⟩,⟨⟨Z594,(R (R Z4788 u22 22) u86 86),Z594,Z594⟩,⟨(R u90 Z1421 90),Z5958,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2525 113),Z6855,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3241 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z760 15),Z5101,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6186,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z7059,Z2753,Z2753⟩⟩,⟨⟨(R u38 Z251 38),Z3703,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u84 Z1020 84),(R (R Z5369 u22 22) u86 86),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6510,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u113 Z2953 113),Z7291,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z460,Z3885,Z460,Z460⟩,⟨(R u90 Z1325 90),(R (R Z5710 u100 100) u106 106),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2344 u110 110),Z6731,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3122,Z7710,Z3122,Z3122⟩⟩,⟨⟨Z615,(R Z4885 u106 106),Z615,Z615⟩,⟨(R u84 Z1438 84),(R Z6011 u44 44),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2543 49),Z6882,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨Z88,Z3540,Z88,Z88⟩,⟨(R u79 Z793 79),(R Z5152 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1812 u100 100),Z6227,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),Z7143,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3761,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1075,(R (R Z5395 u22 22) u86 86),Z1075,Z1075⟩,⟨(R Z2133 u106 106),Z6607,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u90 Z2998 90),(R Z7430 u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z502 90),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1341,(R (R Z5761 u100 100) u106 106),Z1341,Z1341⟩,⟨(R u38 Z2362 38),Z6784,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3166 127),(R Z7791 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4941 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1492,Z6051,Z1492,Z1492⟩,⟨(R u49 Z2595 49),Z6915,(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨Z146,Z3595,Z146,Z146⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5317 u22 22) u86 86) u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1911,Z6338,Z1911,Z1911⟩,⟨Z2870,Z7172,Z2870,Z2870⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3826,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5413 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2218,Z6666,Z2218,Z2218⟩,⟨(R u127 Z3061 127),Z7632,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4574 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1382,(R Z5843 u106 106),Z1382,Z1382⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6824 u44 44),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3212,(R Z7837 u110 110),Z3212,Z3212⟩⟩,⟨⟨Z705,(R Z4981 u100 100),Z705,Z705⟩,⟨(R u90 Z1527 90),Z6093,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2645,Z6980,Z2645,Z2645⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),(R (R (R Z5078 u22 22) u86 86) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1606,(R Z6150 u44 44),Z1606,Z1606⟩,⟨(R u49 Z2718 49),(R Z7029 u44 44),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3651,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5355 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2002 u40 40),(R Z6475 u44 44),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7270,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1268 90),Z5607,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2292 u100 100) u106 106),Z6710,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3109,(R Z7682 u110 110),Z3109,Z3109⟩⟩,⟨⟨Z602,(R (R Z4793 u22 22) u86 86),Z602,Z602⟩,⟨(R u84 Z1425 84),Z5967,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2529 113),Z6861,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z764 15),(R Z5120 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6202,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u38 Z2767 38),Z7067,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z275,Z3718,Z275,Z275⟩,⟨(R Z1044 u22 22),(R (R (R Z5374 u22 22) u86 86) u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6526,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2961,Z7344,Z2961,Z2961⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4058 u22 22) u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1329 90),(R Z5715 u100 100),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u38 Z2350 38),(R Z6743 u44 44),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3126 63),(R Z7724 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4908,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1456,Z6019,Z1456,Z1456⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6890,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3557,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5174 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R Z6279 u110 110),Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R Z7159 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3765,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1145,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1145,Z1145⟩,⟨Z2143,(R Z6615 u110 110),Z2143,Z2143⟩,⟨(R u90 Z3009 90),Z7567,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4298 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1349,(R (R Z5769 u100 100) u106 106),Z1349,Z1349⟩,⟨(R u38 Z2366 38),Z6791,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3192,Z7795,Z3192,Z3192⟩⟩,⟨⟨Z679,(R (R Z4946 u22 22) u86 86),Z679,Z679⟩,⟨Z1496,Z6066,Z1496,Z1496⟩,⟨(R u49 Z2606 49),Z6930,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3316⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3613,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,(R (R Z5323 u22 22) u86 86),Z917,Z917⟩,⟨(R Z1919 u102 102),Z6414,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7223 u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3830,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5417 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2225,(R (R Z6675 u44 44) u110 110),Z2225,Z2225⟩,⟨Z3071,Z7641,Z3071,Z3071⟩⟩,⟨⟨Z565,Z4740,Z565,Z565⟩,⟨Z1390,Z5863,Z1390,Z1390⟩,⟨(R (R Z2479 u40 40) u44 44),Z6828,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3221,Z7841,Z3221,Z3221⟩⟩,⟨⟨Z714,Z5000,Z714,Z714⟩,⟨(R u90 Z1533 90),Z6099,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2658,Z6989,Z2658,Z2658⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z749 79),(R (R Z5083 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1629,Z6158,Z1629,Z1629⟩,⟨(R u113 Z2732 113),(R Z7033 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5360 u22 22) u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2009 104),Z6482,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2927 49),(R (R Z7283 u44 44) u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1317 90),(R Z5615 u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2318,Z6719,Z2318,Z2318⟩,⟨Z3113,Z7687,Z3113,Z3113⟩⟩,⟨⟨Z606,Z4827,Z606,Z606⟩,⟨Z1430,Z5986,Z1430,Z1430⟩,⟨(R u113 Z2533 113),(R (R Z6874 u44 44) u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3517,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u15 Z768 15),(R Z5131 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1787 u33 33),(R Z6214 u44 44),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2800 u102 102),(R Z7114 u110 110),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3724,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1063,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1063,Z1063⟩,⟨(R Z2104 u33 33),Z6579,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2976,(R Z7366 u110 110),Z2976,Z2976⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4253 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1333 90),(R Z5736 u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2354,Z6747,Z2354,Z2354⟩,⟨(R u127 Z3151 127),(R Z7728 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4914 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,Z6030,Z1471,Z1471⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6899,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5183,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u34 Z1834 34),Z6298,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u127 Z2846 127),(R (R Z7163 u44 44) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3774,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1154 u24 24),(R (R Z5404 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u34 Z2153 34),Z6623,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u63 Z3025 63),Z7585,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4310 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1357,(R Z5775 u100 100),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6812,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3197,(R Z7809 u44 44),Z3197,Z3197⟩⟩,⟨⟨Z689,(R (R Z4950 u22 22) u86 86),Z689,Z689⟩,⟨Z1503,Z6078,Z1503,Z1503⟩,⟨(R u113 Z2622 113),Z6969,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3320⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3617,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z941 u20 20),(R (R Z5340 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z6434 u110 110),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u88 Z2889 88),(R Z7233 u44 44),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z391 88),Z3843,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5454 u100 100),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2236,(R Z6682 u44 44),Z2236,Z2236⟩,⟨Z3089,Z7657,Z3089,Z3089⟩⟩,⟨⟨Z577,Z4755,Z577,Z577⟩,⟨Z1400,Z5883,Z1400,Z1400⟩,⟨(R Z2503 u110 110),(R Z6835 u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R Z3227 u110 110),(R (R Z7845 u44 44) u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R Z721 u110 110),Z5010,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1542,Z6111,Z1542,Z1542⟩,⟨(R Z2671 u20 20),Z7006,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z730 15),(R Z5019 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6126,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2686 84),Z7013,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R Z189 u100 100),Z3633,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z952 84),(R (R Z5346 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z6450,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u88 Z2898 88),(R Z7244 u110 110),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3854,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1257 u26 26),(R Z5470 u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2274,(R Z6694 u110 110),Z2274,Z2274⟩,⟨(R Z3097 u44 44),(R Z7673 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4784 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5951,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),(R Z6851 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),(R Z7850 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z757 79),Z5089,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u88 Z1647 88),Z6174,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2744 113),(R Z7049 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z244,Z3688,Z244,Z244⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2064 104),Z6498,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2946 113),(R Z7288 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1322 90),(R Z5691 u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2341,(R Z6727 u110 110),Z2341,Z2341⟩,⟨Z3119,Z7704,Z3119,Z3119⟩⟩,⟨⟨Z612,Z4855,Z612,Z612⟩,⟨(R u90 (R u84 Z1435 84) 90),Z6006,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2540 113),(R Z6879 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3525,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u79 Z789 79),Z5146,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1809,Z6223,Z1809,Z1809⟩,⟨(R (R Z2805 u86 86) u102 102),Z7127,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3758,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1071 u86 86),(R (R Z5391 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2122,Z6594,Z2122,Z2122⟩,⟨(R Z2990 u26 26),(R Z7393 u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z496,(R (R (R Z4274 u22 22) u86 86) u100 100),Z496,Z496⟩,⟨(R u90 Z1338 90),Z5748,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u38 Z2359 38),Z6761,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3163 127),(R (R Z7787 u44 44) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4937 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,Z6039,Z1482,Z1482⟩,⟨(R u113 Z2576 113),Z6909,(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5314 u22 22) u86 86),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1879 38),(R Z6330 u44 44),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2855,(R Z7169 u110 110),Z2855,Z2855⟩⟩,⟨⟨Z354,Z3813,Z354,Z354⟩,⟨(R u88 Z1162 88),(R (R Z5410 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2212 u44 44),(R Z6659 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3051 127),(R Z7625 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4490,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1367,(R Z5819 u106 106),Z1367,Z1367⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6818,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3203,(R (R Z7833 u44 44) u110 110),Z3203,Z3203⟩⟩,⟨⟨Z695,Z4962,Z695,Z695⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6087 u110 110),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2634 113),(R Z6977 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z741 15),(R (R Z5075 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6139,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,Z7026,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z211 1),Z3642,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u84 Z1000 84),(R (R Z5351 u22 22) u86 86),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1977,Z6463,Z1977,Z1977⟩,⟨(R u104 Z2902 104),Z7262,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z411 1),Z3862,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1264 90),Z5596,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6702,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3105,(R Z7679 u44 44),Z3105,Z3105⟩⟩,⟨⟨Z595,(R (R (R Z4789 u22 22) u86 86) u100 100),Z595,Z595⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5959,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2526 113),(R Z6858 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3244 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z761 15),Z5115,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6190,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,Z7060,Z2755,Z2755⟩⟩,⟨⟨Z258,Z3704,Z258,Z258⟩,⟨Z1023,(R (R Z5370 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6514 u44 44),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u113 Z2955 113),Z7292,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z463,Z3886,Z463,Z463⟩,⟨(R u90 Z1326 90),(R Z5712 u100 100),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2345 u110 110),Z6737,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3123,(R Z7718 u44 44),Z3123,Z3123⟩⟩,⟨⟨Z616,Z4894,Z616,Z616⟩,⟨Z1439,(R Z6014 u110 110),Z1439,Z1439⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6883,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z794 79),(R Z5153 u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1813 u100 100),Z6230,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),(R Z7148 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3762,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1129,(R (R Z5396 u22 22) u86 86),Z1129,Z1129⟩,⟨(R Z2134 u106 106),(R Z6610 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3002,Z7458,Z3002,Z3002⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1343,(R Z5762 u100 100),Z1343,Z1343⟩,⟨(R u38 Z2363 38),Z6785,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3175,(R Z7792 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z669,(R (R (R Z4942 u22 22) u86 86) u100 100),Z669,Z669⟩,⟨Z1493,Z6054,Z1493,Z1493⟩,⟨(R u49 Z2596 49),Z6921,(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨Z148,Z3596,Z148,Z148⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R Z5319 u22 22) u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1912,Z6343,Z1912,Z1912⟩,⟨(R Z2880 u40 40),Z7177,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3827,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5414 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2219,Z6667,Z2219,Z2219⟩,⟨(R u127 Z3062 127),(R Z7638 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4733,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1387,(R Z5846 u106 106),Z1387,Z1387⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6825 u110 110),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3214,(R Z7838 u110 110),Z3214,Z3214⟩⟩,⟨⟨Z708,Z4987,Z708,Z708⟩,⟨Z1529,Z6094,Z1529,Z1529⟩,⟨Z2647,Z6984,Z2647,Z2647⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z745 79),(R (R Z5080 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1618,(R Z6151 u44 44),Z1618,Z1618⟩,⟨(R u49 Z2719 49),(R Z7030 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3661,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2004 104),(R Z6476 u44 44),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2912,(R Z7278 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,(R (R Z5610 u100 100) u106 106),Z1287,Z1287⟩,⟨(R Z2293 u100 100),Z6711,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3110,(R Z7683 u110 110),Z3110,Z3110⟩⟩,⟨⟨Z603,(R (R Z4795 u22 22) u86 86),Z603,Z603⟩,⟨Z1426,Z5970,Z1426,Z1426⟩,⟨(R u113 Z2530 113),Z6862,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z765 15),Z5123,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,Z6203,Z1765,Z1765⟩,⟨(R Z2775 u22 22),Z7105,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z284,Z3719,Z284,Z284⟩,⟨(R Z1045 u22 22),(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6527,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2965,(R Z7349 u110 110),Z2965,Z2965⟩⟩,⟨⟨Z481,(R (R Z4060 u22 22) u86 86),Z481,Z481⟩,⟨(R u90 Z1330 90),(R Z5716 u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2351,(R Z6744 u110 110),Z2351,Z2351⟩,⟨(R u63 Z3127 63),(R Z7725 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4909,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1464,Z6022,Z1464,Z1464⟩,⟨(R u49 Z2548 49),Z6893,(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3559,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 Z1821 34),Z6283,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u127 Z2837 127),Z7160,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3767,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1150 u24 24),(R (R (R Z5400 u22 22) u86 86) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u34 Z2144 34),Z6618,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z3012 u106 106),(R Z7573 u44 44),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4300 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1351,(R (R Z5770 u100 100) u106 106),Z1351,Z1351⟩,⟨Z2367,Z6807,Z2367,Z2367⟩,⟨Z3194,Z7796,Z3194,Z3194⟩⟩,⟨⟨Z682,(R (R Z4947 u22 22) u86 86),Z682,Z682⟩,⟨Z1497,Z6067,Z1497,Z1497⟩,⟨(R u49 Z2609 49),Z6937,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3317⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3614,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z934,(R (R Z5324 u22 22) u86 86),Z934,Z934⟩,⟨(R Z1920 u102 102),Z6418,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7225,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z386 104),Z3831,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5432,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,(R Z6678 u44 44),Z2229,Z2229⟩,⟨Z3075,Z7642,Z3075,Z3075⟩⟩,⟨⟨Z567,Z4747,Z567,Z567⟩,⟨Z1392,Z5869,Z1392,Z1392⟩,⟨(R u104 Z2497 104),Z6830,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R Z3224 u110 110),Z7842,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z718,Z5001,Z718,Z718⟩,⟨Z1536,Z6102,Z1536,Z1536⟩,⟨Z2664,Z6990,Z2664,Z2664⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z750 79),(R (R Z5084 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1630 u24 24),Z6159,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2733 113),Z7034,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z5361 u22 22) u86 86),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2010 104),Z6483,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2930 49),(R Z7284 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1318 90),(R Z5632 u106 106),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2319,Z6720,Z2319,Z2319⟩,⟨Z3114,(R Z7700 u44 44),Z3114,Z3114⟩⟩,⟨⟨Z607,Z4836,Z607,Z607⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5994,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u113 Z2534 113),(R Z6875 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3519,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u79 Z785 79),(R Z5138 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1788 u33 33),(R Z6215 u44 44),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2801 u86 86),Z7116,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3735,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1064,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1064,Z1064⟩,⟨(R Z2105 u33 33),(R Z6583 u44 44),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2977,Z7368,Z2977,Z2977⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4254 u22 22) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1334 90),(R Z5737 u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2355,Z6752,Z2355,Z2355⟩,⟨(R u127 Z3152 127),(R Z7729 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4917,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1478,Z6031,Z1478,Z1478⟩,⟨(R u113 Z2568 113),Z6900,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5186,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z6302,Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z7165 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3793,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 Z1156 88),(R (R Z5406 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u34 Z2154 34),Z6626,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u63 Z3037 63),Z7602,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4422,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1361,(R Z5779 u100 100),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6814 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3198,(R Z7810 u44 44),Z3198,Z3198⟩⟩,⟨⟨Z690,(R (R Z4951 u22 22) u86 86),Z690,Z690⟩,⟨Z1504,Z6079,Z1504,Z1504⟩,⟨(R u113 Z2623 113),Z6970,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3323⟩⟩,⟨⟨⟨Z172,Z3618,Z172,Z172⟩,⟨(R u84 Z948 84),(R (R Z5341 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z6435 u110 110),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u104 Z2891 104),(R Z7234 u110 110),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3845,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1235,(R Z5457 u106 106),Z1235,Z1235⟩,⟨Z2237,(R Z6683 u44 44),Z2237,Z2237⟩,⟨(R Z3092 u44 44),Z7658,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z579,Z4756,Z579,Z579⟩,⟨Z1401,Z5887,Z1401,Z1401⟩,⟨(R u49 Z2509 49),Z6836,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3228 u110 110),(R Z7846 u44 44),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R Z722 u110 110),Z5011,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u90 Z1545 90),Z6118,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2672 u20 20),Z7007,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3395⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32917 ok32917)
