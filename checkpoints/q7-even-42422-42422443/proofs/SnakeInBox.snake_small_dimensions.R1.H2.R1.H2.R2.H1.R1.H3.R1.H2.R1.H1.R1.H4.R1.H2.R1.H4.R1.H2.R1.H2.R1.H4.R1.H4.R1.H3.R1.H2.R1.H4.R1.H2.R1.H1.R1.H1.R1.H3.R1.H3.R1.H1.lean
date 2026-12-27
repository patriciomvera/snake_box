import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s29940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 1099008059235991640) (lf 57349)) (node (lf 1269911) (lf 1008906378532012072) (lf 1269911) (lf 1269911)) (node (lf 5033730061) (lf 1062954524816015372) (lf 5033730061) (lf 5033730061)) (node (lf 16175177961) (lf 7453232280287582666764) (lf 16175177961) (lf 16175177961))) (node (node (lf 1138699) (lf 1080943082922672144) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 1008908577555300396) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116164759) (lf 122607492431922) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956185273) (lf 765693305077186580) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 9297969744653746339864) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8855401024664405458996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 1044946177043005514) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 8707691958588081111082) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054252200188107194376) (lf 810733699129049116) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564847) (lf 8265105228598277226574) (lf 1564847) (lf 1564847)) (node (lf 9150666052579048063176) (lf 801715504489578504) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391789) (lf 909828285704781880) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3506545) (lf 1089541) (lf 1089541)) (node (lf 6509830169) (lf 981894675969933352) (lf 6509830169) (lf 6509830169)) (node (lf 16040714439) (lf 945860935041040404) (lf 16040714439) (lf 16040714439)) (node (lf 16846332147) (lf 8560090967907697573900) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559947) (lf 1117010364996435984) (lf 15944059559947) (lf 15944059559947)) (node (lf 1966254) (lf 1080973869248479276) (lf 1966254) (lf 1966254)) (node (lf 51133398278219) (lf 1004411580903374904) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 81368424349716) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944596496403) (lf 7600959361861928157208) (lf 15944596496403) (lf 15944596496403)) (node (lf 11511025036863824265240) (lf 1117024661197946934) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 106994141370981130044981282) (lf 134155384815704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 1098971775352111146) (lf 3285391) (lf 3285391))) (node (node (lf 6107144219) (lf 927827290380304412) (lf 6107144219) (lf 6107144219)) (node (lf 56630687899719) (lf 9298239996915272777818) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846250187) (lf 945830694041911304) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 1044943972181000252) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 1867908) (lf 1080983764853276712) (lf 1867908) (lf 1867908)) (node (lf 131956429406352) (lf 105014501015590) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712114419) (lf 990868890009960460) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301739535) (lf 819738698689347608) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376486105234) (lf 1135030259721961516) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 9224371956933029609626) (lf 122609103093820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 9002920916466635718676) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99516071190661) (lf 1117015863091527704) (lf 99516071190661) (lf 99516071190661)) (node (lf 855786745484361882) (lf 136352864206912) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906709733) (lf 7305541231908302716936) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 97862441009202) (lf 3457297) (lf 3457297))) (node (node (lf 51131384569877) (lf 9298122869240100470812) (lf 51131384569877) (lf 51131384569877)) (node (lf 48933166964805) (lf 105012487749640) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135039063399416036) (lf 8707754990291166740488) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342663) (lf 990902974870536260) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926016521) (lf 702640709391581200) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999369) (lf 981883680853491756) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056095482002) (lf 122606955561002) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 8707773006888699510796) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784716) (lf 927825091356885016) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16443154611) (lf 927840484519837748) (lf 16443154611) (lf 16443154611)) (node (lf 16980353243) (lf 14965997636) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 1044926379994873894) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 136349911154716) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977629) (lf 7896134315027861192776) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781959) (lf 8117233999950018412552) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 101159633649720) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489084556) (lf 131948911886376) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663051) (lf 1004396184787566604) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 6124985642184786214924) (lf 16040911055) (lf 16040911055)) (node (lf 3211609) (lf 1098987168514900038) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155655) (lf 3309923) (lf 155655) (lf 155655)) (node (lf 1237135) (lf 900822184887795752) (lf 1237135) (lf 1237135)) (node (lf 7315628101) (lf 860278798225293332) (lf 7315628101) (lf 7315628101)) (node (lf 17248952553) (lf 6567806579146423091212) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033517067) (lf 1116991673298485264) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 109955995140140) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553951382) (lf 105015306551346) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 8560054943508725055508) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570453523) (lf 1116992773347000344) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 1117012566435643444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 122609640079442) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 1044928579018129450) (lf 17249050873) (lf 17249050873))) (node (node (lf 88520954912905) (lf 9297969746852769595420) (lf 88520954912905) (lf 88520954912905)) (node (lf 11806492703664705601568) (lf 1117015866715406414) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117024664621465800) (lf 8117369107938839773192) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3227955) (lf 1062950674377670712) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1409392645) (lf 1409392645)) (node (lf 10805813401) (lf 1135017065582231592) (lf 10805813401) (lf 10805813401)) (node (lf 16174932169) (lf 1004423673115541524) (lf 16174932169) (lf 16174932169)) (node (lf 16577880243) (lf 828739301813977100) (lf 16577880243) (lf 16577880243))) (node (node (lf 3020038157) (lf 6641530511643681980440) (lf 3020038157) (lf 3020038157)) (node (lf 1966224) (lf 1080977167783411756) (lf 1966224) (lf 1966224)) (node (lf 104576584825608357357895706) (lf 1004418177973239864) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 1062930883168141332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836931263069331474) (lf 8855337958876459368472) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 136901614280857) (lf 1008908577555349562) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876163) (lf 1062977070374420584) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 828760192534904882) (lf 3178761) (lf 3178761))) (node (node (lf 10537361547) (lf 1134992876326354972) (lf 10537361547) (lf 10537361547)) (node (lf 98530627489893313900199942) (lf 1135043460572610656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 1062924286098374664) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 127550328864828) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 85766403620892) (lf 13355786375) (lf 13355786375)) (node (lf 30239724216359) (lf 136354475016232) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618214931) (lf 1004411579695415334) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028069) (lf 891789696731480076) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956875) (lf 963853888912687128) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 1116991675311751214) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057755) (lf 14965997628) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 8707854076080038838292) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12147990677) (lf 1135043455740772376) (lf 12147990677) (lf 12147990677)) (node (lf 9224227823600260169882) (lf 136353266909248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941733) (lf 8117197971152999383048) (lf 1941733) (lf 1941733)) (node (lf 3178773) (lf 1098976173398458418) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736280076) (lf 9298239962830412316700) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166964745) (lf 1004411577682149384) (lf 48933166964745) (lf 48933166964745)) (node (lf 138554371817700) (lf 8707773004689676255240) (lf 138554371817700) (lf 138554371817700)) (node (lf 3408207) (lf 1062964968028782660) (lf 3408207) (lf 3408207)))) (node (node (node (lf 79791760605869319544422404) (lf 8264843985735028801552) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884478223274941366282) (lf 1135006070465789996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16443482261) (lf 1044940128319766570) (lf 16443482261) (lf 16443482261)) (node (lf 16577880279) (lf 1062926485121859596) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956877) (lf 1080947480969183256) (lf 9731956877) (lf 9731956877)) (node (lf 16443154581) (lf 1080962874132135988) (lf 16443154581) (lf 16443154581)) (node (lf 15101304989) (lf 129755190755396) (lf 15101304989) (lf 15101304989)) (node (lf 2105535) (lf 8560199068592405823526) (lf 2105535) (lf 2105535))) (node (node (lf 14429905047) (lf 819740897712635932) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 8265105225299742343240) (lf 68723839311901) (lf 68723839311901)) (node (lf 1908841) (lf 747672309497905160) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 1044936275599523896) (lf 3473695) (lf 3473695))) (node (node (lf 270359) (lf 95661806960680) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 105012756185100) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856946281) (lf 666609714691473420) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359067) (lf 8560235117180634153034) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3260777) (lf 1106053) (lf 1106053)) (node (lf 1826959) (lf 117653516058664) (lf 1826959) (lf 1826959)) (node (lf 1495254456089526284) (lf 860288693830090772) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1990771) (lf 8560054939110678544396) (lf 1990771) (lf 1990771))) (node (node (lf 13624254603) (lf 1008885487811166224) (lf 13624254603) (lf 13624254603)) (node (lf 11745452199) (lf 123151745286188) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348761) (lf 1062972119552196658) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615707) (lf 7453286327881157722132) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 900803493190172696) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 9298167918430513791028) (lf 31339772813337) (lf 31339772813337)) (node (lf 1153045214564941984) (lf 1062964973599031378) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018081) (lf 1044928579018194986) (lf 17249018081) (lf 17249018081))) (node (node (lf 6789122479188201341064) (lf 837755296893321244) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 614467) (lf 1117012568717344854) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 828737102253850632) (lf 7315742763) (lf 7315742763)) (node (lf 3178809) (lf 108856349327420) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 15100813465) (lf 136353266909224) (lf 15100813465) (lf 15100813465)) (node (lf 16174932113) (lf 1062972117538930708) (lf 16174932113) (lf 16174932113)) (node (lf 2007157) (lf 8117396131735627300876) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720901) (lf 7600761203478323494936) (lf 86321394720901) (lf 86321394720901)) (node (lf 92487031319405306755432466) (lf 136353803845676) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139083) (lf 1044957721445335096) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558077) (lf 990873288056537108) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 86321931657363) (lf 8265069170114444247064) (lf 86321931657363) (lf 86321931657363)) (node (lf 136351858458776) (lf 1117002671233499194) (lf 136351858458776) (lf 136351858458776)) (node (lf 1089999768121016514) (lf 1099008066416705644) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293449) (lf 97862440943666) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 8265042150715703230492) (lf 12550627467) (lf 12550627467)) (node (lf 118211393167559) (lf 14965997631) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742765) (lf 945830694041976840) (lf 7315742765) (lf 7315742765)) (node (lf 3195205) (lf 1062977062656868412) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 5756068777307456864272) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 138555109113896) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470404365078690807826) (lf 1004423674323501094) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905641205941) (lf 1044912086343778316) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745222795) (lf 136349642719256) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286613) (lf 1117015864567922734) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605853) (lf 129755190755388) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910172) (lf 801731997700866086) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3691192343) (lf 837755296490520604) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 1135024762163740736) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 6124985639985762959368) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 9002920932959310135346) (lf 3326229) (lf 3326229))) (node (node (lf 121506572230797) (lf 100059182366760) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259970569) (lf 1004423672310235144) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584210991) (lf 1044909887320686600) (lf 7584210991) (lf 7584210991)) (node (lf 3539279) (lf 134148203937860) (lf 3539279) (lf 3539279)))) (node (node (node (lf 110511187370117) (lf 963849490866176016) (lf 110511187370117) (lf 110511187370117)) (node (lf 129204361715851) (lf 963870381587218476) (lf 129204361715851) (lf 129204361715851)) (node (lf 16376365204) (lf 1004403883919212594) (lf 16376365204) (lf 16376365204)) (node (lf 16577650871) (lf 9003056020057410568204) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 6715425574329711493144) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 8265042163909842763828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 1004418178912763974) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 9003074048749571244070) (lf 2056383) (lf 2056383))) (node (node (lf 48929945329673) (lf 927827290380140572) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570745373) (lf 1117012567777820744) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282160193960349040680) (lf 765686707470549000) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260711) (lf 909828284765208632) (lf 3260711) (lf 3260711))) (node (node (lf 188431) (lf 900818886352863272) (lf 188431) (lf 188431)) (node (lf 129207314768011) (lf 1004411577950584844) (lf 129207314768011) (lf 129207314768011)) (node (lf 1657395039200723052) (lf 8559955859918876213260) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3539291) (lf 8560280153176907939914) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 4362346525) (lf 16643522600) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339913230) (lf 105013293121556) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896979) (lf 801717704049704972) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624369291) (lf 8043681215233716191248) (lf 13624369291) (lf 13624369291)) (node (lf 16040452263) (lf 927851479636181036) (lf 16040452263) (lf 16040452263)) (node (lf 12691792317210438467608) (lf 122607895019576) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980599019) (lf 828743699323617300) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 1008889885857677336) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 136351656181814) (lf 35737953542185) (lf 35737953542185)) (node (lf 876647) (lf 122610311200856) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 8707755008982864412714) (lf 3187075) (lf 3187075))) (node (node (lf 828750302635278472) (lf 8855274910680699322396) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1728707) (lf 1117024663345430614) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 8707691939896383438856) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 127550328700988) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 352291) (lf 1080981565829988392) (lf 352291) (lf 352291)) (node (lf 16175079569) (lf 860285396503117862) (lf 16175079569) (lf 16175079569)) (node (lf 1675403390463279156) (lf 76970377838604) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 85771571798154) (lf 8855139800492854706200) (lf 85771571798154) (lf 85771571798154)) (node (lf 133603213631667) (lf 136354072313900) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407790235) (lf 1099000916973879352) (lf 138003407790235) (lf 138003407790235)) (node (lf 68726792364093) (lf 8560181044298291658772) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537312403) (lf 9298122867041077215256) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 927851479636181056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 6567671468958578475016) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 1098976173398392882) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 9298086840443081441308) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486430125394151096454) (lf 1004393985495842824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 1062924286098440200) (lf 8389500973) (lf 8389500973)) (node (lf 3162439) (lf 1044943972181000260) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852209159) (lf 7379382255796850196496) (lf 40133852209159) (lf 40133852209159)) (node (lf 126456052375686) (lf 819754091852234796) (lf 126456052375686) (lf 126456052375686)) (node (lf 16309215443) (lf 1099000915765919782) (lf 16309215443) (lf 16309215443)) (node (lf 16980549813) (lf 8560181039900245147660) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187857) (lf 819738698689380376) (lf 1187857) (lf 1187857)) (node (lf 12416622771) (lf 7379535397975390371892) (lf 12416622771) (lf 12416622771)) (node (lf 8389369885) (lf 111063492804676) (lf 8389369885) (lf 8389369885)) (node (lf 1056879) (lf 828753596807315494) (lf 1056879) (lf 1056879))) (node (node (lf 10268893331) (lf 963856087935942684) (lf 10268893331) (lf 10268893331)) (node (lf 33539064438813) (lf 1135030259721961536) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257863) (lf 666607515668217864) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 8560280139982768406578) (lf 3490073) (lf 3490073))) (node (node (lf 121506572181645) (lf 113254932512808) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490512009) (lf 860268902083624972) (lf 13490512009) (lf 13490512009)) (node (lf 16175194319) (lf 9003001974662858768392) (lf 16175194319) (lf 16175194319)) (node (lf 3293523) (lf 1099005860212703300) (lf 3293523) (lf 3293523)))) (node (node (node (lf 900799099506311300) (lf 1134986279256391696) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128655344099466) (lf 1135007169977434156) (lf 128655344099466) (lf 128655344099466)) (node (lf 47834326425623) (lf 122607492366386) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456441) (lf 747678906030800916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187977) (lf 7896017195049270280216) (lf 1187977) (lf 1187977)) (node (lf 135802102669491) (lf 8265069185507607035956) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 1062972120894373958) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 9002812842170206535722) (lf 1958079) (lf 1958079))) (node (node (lf 48932092846089) (lf 1080949679992438812) (lf 48932092846089) (lf 48932092846089)) (node (lf 516151) (lf 9298167929425630068808) (lf 516151) (lf 516151)) (node (lf 136904835915977) (lf 765686709349597192) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195179) (lf 1062950674377506872) (lf 3195179) (lf 3195179))) (node (node (lf 1319063) (lf 837769590141796392) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 105012756414476) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194349) (lf 6567788564747913576460) (lf 16175194349) (lf 16175194349)) (node (lf 3440993) (lf 9003074068540780544074) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 9003074085033454960744) (lf 155653)) (node (lf 1269903) (lf 1080963973643681832) (lf 1269903) (lf 1269903)) (node (lf 7315628107) (lf 1062972117002059788) (lf 7315628107) (lf 7315628107)) (node (lf 16175177961) (lf 747674509863337996) (lf 16175177961) (lf 16175177961))) (node (node (lf 2885787659) (lf 136349105881104) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 1080966172666970156) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116066455) (lf 1004411580500721714) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284712) (lf 7453250299084138692628) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3422724115) (lf 819738699360550936) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1117010367412355124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 1044957722653294666) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 9002839863767970807850) (lf 8657969249) (lf 8657969249))) (node (node (lf 84122774184073) (lf 7379508363183486566428) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806208975238779568160) (lf 1117010369157185614) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1117024664621465828) (lf 801715505026449416) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359023) (lf 8560199078488010473528) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3539313) (lf 872488965) (lf 872488965)) (node (lf 4362346513) (lf 1008916274136809512) (lf 4362346513) (lf 4362346513)) (node (lf 13893165199) (lf 1004418175557320724) (lf 13893165199) (lf 13893165199)) (node (lf 16443662547) (lf 8707664920497642422284) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957189) (lf 1117015862554656784) (lf 1140957189) (lf 1140957189)) (node (lf 16107552912) (lf 136352864206892) (lf 16107552912) (lf 16107552912)) (node (lf 104576584825608357357961290) (lf 909832140437930040) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250203) (lf 909808493555843092) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004497941) (lf 7896107267041817853976) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107974297) (lf 1135043457754038326) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892581) (lf 1044957723861254236) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 8707908131370195288106) (lf 3293443) (lf 3293443))) (node (node (lf 3959644179) (lf 1008892084880932892) (lf 3959644179) (lf 3959644179)) (node (lf 56630687948871) (lf 1135043460169957466) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 74772696760328) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 990902974870536252) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 900803493189935128) (lf 9597689991) (lf 9597689991)) (node (lf 15302295684) (lf 136354072313896) (lf 15302295684) (lf 15302295684)) (node (lf 1080987069697294480) (lf 122606687060006) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 136905641320629) (lf 1044912086343712780) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301723147) (lf 83567179005976) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376620322962) (lf 136355548889132) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956382669815962) (lf 115461539381308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180253) (lf 8560235087493820203028) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10268876933) (lf 9298167903037351002136) (lf 10268876933) (lf 10268876933)) (node (lf 1126004372998078634) (lf 1135017065582231616) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443580645) (lf 7453115184498247565320) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 990889780730953778) (lf 3490065) (lf 3490065))) (node (node (lf 51131384569869) (lf 9298140883638609985564) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259987013) (lf 122604673794056) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135039063399416036) (lf 9002902895471056437256) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424585) (lf 1044946171204288580) (lf 3424585) (lf 3424585)))) (node (node (node (lf 40134926082057) (lf 702640709660016656) (lf 40134926082057) (lf 40134926082057)) (node (lf 1333122668064743432) (lf 1008905279020367916) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 16443482323) (lf 945860936517435434) (lf 16443482323) (lf 16443482323)) (node (lf 16712130791) (lf 9002920912068589207564) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784712) (lf 963853888912719896) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134702322573461) (lf 963869282075672628) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832853149) (lf 122610311200836) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 1062940778772791334) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 1134992876326158364) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 1117005970707955784) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 8559955857719852957704) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 891813885987225656) (lf 3522845) (lf 3522845))) (node (node (lf 990878240020267148) (lf 16643358760) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6107553867) (lf 1004400582834143244) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 6272559594774731063308) (lf 16040911023) (lf 16040911023)) (node (lf 3277145) (lf 8707908146763358076998) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3342691) (lf 155659) (lf 155659)) (node (lf 1564823) (lf 1080966172666970152) (lf 1564823) (lf 1564823)) (node (lf 6241689613) (lf 1004393986301149204) (lf 6241689613) (lf 6241689613)) (node (lf 17248952553) (lf 6789167508031340363788) (lf 17248952553) (lf 17248952553))) (node (node (lf 9597722763) (lf 1116992772810129424) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 113254932676652) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553853078) (lf 122607492595762) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 8707628896098669903892) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 82814444134824463330082835) (lf 9297978751853001097240) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515577) (lf 9298140896832749518900) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450662432) (lf 1004423677276291154) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050865) (lf 1098971775351881770) (lf 17249050865) (lf 17249050865))) (node (node (lf 101715631349909) (lf 6863008536317934354460) (lf 101715631349909) (lf 101715631349909)) (node (lf 11806492703664705568800) (lf 1135043459364651086) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1117024664621449416) (lf 8560090965708674318344) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277107) (lf 8707854095871248138296) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630618117) (lf 3309941) (lf 4630618117) (lf 4630618117)) (node (lf 10805813393) (lf 981897974504865832) (lf 10805813393) (lf 10805813393)) (node (lf 13893181585) (lf 1044940126843371540) (lf 13893181585) (lf 13893181585)) (node (lf 16846315731) (lf 7305739392490930634764) (lf 16846315731) (lf 16846315731))) (node (node (lf 3020136461) (lf 6862891440528599253016) (lf 3020136461) (lf 3020136461)) (node (lf 1466419) (lf 136353266909228) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 105015709204536) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 891794094777991188) (lf 2072701) (lf 2072701))) (node (node (lf 10182836929063844724740) (lf 1117002668951797784) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717040857240) (lf 1080966172667019322) (lf 101717040857240) (lf 101717040857240)) (node (lf 1925351) (lf 1099005865245966440) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 8707691962986127622194) (lf 3211529) (lf 3211529))) (node (node (lf 12550643867) (lf 7600959364060951412764) (lf 12550643867) (lf 12550643867)) (node (lf 98531217785703672605851654) (lf 1135043461646352496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930667) (lf 1098953083654209544) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 129749620555836) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 138546787147820) (lf 11208351879) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 1135030259721961512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63227757748243) (lf 1004413778718703654) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980582645) (lf 909804095509397516) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956871) (lf 981868287690604568) (lf 9731956871) (lf 9731956871)) (node (lf 33538661834773) (lf 8265042160611307880494) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555816989) (lf 122610311200828) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131228) (lf 8707908119275567382548) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12147925125) (lf 85764860084252) (lf 12147925125) (lf 12147925125)) (node (lf 35738222026805) (lf 1008923970718318656) (lf 35738222026805) (lf 35738222026805)) (node (lf 2007269) (lf 8559919828922833928200) (lf 2007269) (lf 2007269)) (node (lf 3195157) (lf 891810588660383794) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663780156267462668) (lf 1135043456009207836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259986953) (lf 1004413776705437704) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554573168868) (lf 9002920909869565952008) (lf 138554573168868) (lf 138554573168868)) (node (lf 3440975) (lf 120952453791812) (lf 3440975) (lf 3440975)))) (node (node (node (lf 84122371432583) (lf 1116978479158755344) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884532266470469812234) (lf 837769590141796396) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16376365266) (lf 1044957720505810986) (lf 16376365266) (lf 16376365266)) (node (lf 16577880247) (lf 1098955282677694476) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 136349642752024) (lf 9731956873) (lf 9731956873)) (node (lf 1098979476296319124) (lf 136351521964084) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218653) (lf 129757338239044) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 1044926379995103270) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 837755296490553372) (lf 1253401) (lf 1253401)) (node (lf 33538661785629) (lf 1117010368754532424) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129454243881) (lf 747672310840082440) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490079) (lf 1062950674377441336) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 136351119163432) (lf 270351) (lf 270351)) (node (lf 58829174300683) (lf 122604942229516) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577380161132323242088) (lf 666609715228344332) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391835) (lf 1044946171204403274) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 8191210140627507527822) (lf 119852807749672) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 1004403881905946644) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 9002776796880513089548) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476787339) (lf 136349106044944) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 131948912050220) (lf 11745452175) (lf 11745452175)) (node (lf 48934106505241) (lf 1098983324385181746) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389615675) (lf 8560090972305744085012) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 927825091357048856) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558569) (lf 1117024661063729204) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 1062972121699680338) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 1062942977796112426) (lf 17248952545) (lf 17248952545))) (node (node (lf 720660063086346376) (lf 7379535384781250838556) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 680003) (lf 9298140915524447191126) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 828737102790721544) (lf 7181262891) (lf 7181262891)) (node (lf 3309881) (lf 111055641018428) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 15100813457) (lf 1135020364117164072) (lf 15100813457) (lf 15100813457)) (node (lf 16175079625) (lf 1098983322371915796) (lf 16175079625) (lf 16175079625)) (node (lf 1675407238955417700) (lf 8560117989505461846028) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 702640716170477700) (lf 7895909108658213191704) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619602099) (lf 1135024762163740716) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733373595) (lf 1062954527768805432) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366109) (lf 1044916484390289428) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99516071190675) (lf 1117005967486730264) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 9298059835337991585850) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 990889780730888242) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 1117002669220233244) (lf 14698373275) (lf 14698373275)) (node (lf 127008023060679) (lf 1004379691844468744) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389533805) (lf 74772696825864) (lf 8389533805) (lf 8389533805)) (node (lf 3260741) (lf 1099005860212703292) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 684626310882066448) (lf 13356032135) (lf 13356032135)) (node (lf 100067236438150) (lf 95661806960684) (lf 100067236438150) (lf 100067236438150)) (node (lf 12470512451469747699730) (lf 1062954526560845862) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114357) (lf 1062926485121695756) (lf 16712114357) (lf 16712114357))) (node (node (lf 11745222791) (lf 1134990677302902808) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 819754092523339828) (lf 64325524332597) (lf 64325524332597)) (node (lf 8389402717) (lf 129757338239036) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703836) (lf 8707664934791293583398) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5838675991) (lf 85766202261532) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504365) (lf 136354072313920) (lf 33539064504365) (lf 33539064504365)) (node (lf 6912794663) (lf 6272559592575707807752) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 1044932977064869938) (lf 3375385) (lf 3375385))) (node (node (lf 88521223348365) (lf 102258474057768) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745161) (lf 1044957718224109576) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449731119) (lf 1062924286098604040) (lf 7449731119) (lf 7449731119)) (node (lf 3162451) (lf 1044956066809086020) (lf 3162451) (lf 3162451)))) (node (node (node (lf 110511187435657) (lf 981863889644093456) (lf 110511187435657) (lf 110511187435657)) (node (lf 102266259726474) (lf 1008906378532012076) (lf 102266259726474) (lf 102266259726474)) (node (lf 1761367) (lf 97860763222066) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 9003074034455920082956) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805715085) (lf 810731500105793560) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 1117002670830846004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 122608834773062) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 6789203553321033809962) (lf 2023663) (lf 2023663))) (node (node (lf 48932092846101) (lf 963856087935975452) (lf 48932092846101) (lf 48932092846101)) (node (lf 95509714816837451367415836) (lf 9298140907827865796680) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 108807456308923179341512744) (lf 765686708007419912) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309863) (lf 101160975892536) (lf 3309863) (lf 3309863))) (node (node (lf 516119) (lf 1008905279020367912) (lf 516119) (lf 516119)) (node (lf 1053962173398212802) (lf 1004413776973873164) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723048) (lf 8707529812508821061644) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3318163) (lf 8707854105766852788298) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 6509830173) (lf 138546787123240) (lf 6509830173) (lf 6509830173)) (node (lf 13893198023) (lf 122605479165972) (lf 13893198023) (lf 13893198023)) (node (lf 8255332435) (lf 7305712370893166362636) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624500363) (lf 8265042144118633463824) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 963880277192015916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549287205854838808) (lf 105015709040696) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16980599003) (lf 828743699860488212) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 1080947480969347096) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542169) (lf 1135007169977516086) (lf 35737953542169) (lf 35737953542169)) (node (lf 942183) (lf 127558314950744) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 8560199070791429079082) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635262088) (lf 1116994972638724124) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11953940559313576148996) (lf 9298239994716249522262) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726059) (lf 74771354583048) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 129749620391996) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 136353803845672) (lf 417827) (lf 417827)) (node (lf 131956429406408) (lf 1004400584578973734) (lf 131956429406408) (lf 131956429406408)) (node (lf 13724936101522781798452) (lf 891789696731414540) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 85771370446980) (lf 1116978479695626264) (lf 85771370446980) (lf 85771370446980)) (node (lf 837769598330101906) (lf 1135026961187029036) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9224371956933029675210) (lf 12818350140) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 8117477200926966628372) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86321931657349) (lf 8265123213309972791320) (lf 86321931657349) (lf 86321931657349)) (node (lf 102816351084699) (lf 963880277192015936) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 6789032397843495747592) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 891810587452407858) (lf 3375377) (lf 3375377))) (node (node (lf 33537319477269) (lf 8043744272225569259548) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466154191170060422) (lf 860285394489851912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016824881924623630630956) (lf 1098953083654275080) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3211591) (lf 1062958370958917700) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541666164741) (lf 8264825971336519286800) (lf 22541666164741) (lf 22541666164741)) (node (lf 31338833174537) (lf 837768490630152236) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430134419) (lf 860288695306485802) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513076) (lf 909804096448970764) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 18143082815497) (lf 837753097467297816) (lf 18143082815497) (lf 18143082815497)) (node (lf 101716973740181) (lf 1116994974249336884) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101305051) (lf 122609103093828) (lf 15101305051) (lf 15101305051)) (node (lf 1007727) (lf 8707691956389057855526) (lf 1007727) (lf 1007727))) (node (node (lf 10268893319) (lf 981870486713860124) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860077) (lf 136355548889152) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257831) (lf 666607516205088776) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 8707854092572713254962) (lf 3375389) (lf 3375389))) (node (node (lf 720662262378037388) (lf 117653515894824) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 128106595147913) (lf 1004384090159480844) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194287) (lf 8707908112678497615880) (lf 16175194287) (lf 16175194287)) (node (lf 3342675) (lf 1099008059235991620) (lf 3342675) (lf 3342675)))) (node (node (node (lf 900803497552822404) (lf 79169132527632) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1053944579064422538) (lf 102258876825644) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 103367511432038939215052822) (lf 97861098790962) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283625) (lf 747678906567671828) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1319057) (lf 8264952076524132401176) (lf 1319057) (lf 1319057)) (node (lf 101717107859607) (lf 1117005969365778484) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 1099000917913403462) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 828755793951522858) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84626873552489231146975240) (lf 136349911187484) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516143) (lf 1117024662405906504) (lf 516143) (lf 516143)) (node (lf 136905372803301) (lf 8560054936911655288840) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244331) (lf 891813887195267128) (lf 3244331) (lf 3244331))) (node (node (lf 1319055) (lf 100059853537320) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 122604942458892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 6789149493632830849036) (lf 16175194345) (lf 16175194345)) (node (lf 3473761) (lf 1062970465587003480) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286725) (lf 3195235) (lf 286725) (lf 286725)) (node (lf 1564827) (lf 136351656099880) (lf 1564827) (lf 1564827)) (node (lf 6241738765) (lf 1098983321835044876) (lf 6241738765) (lf 6241738765)) (node (lf 17248952557) (lf 8560036924712169029644) (lf 17248952557) (lf 17248952557))) (node (node (lf 5033271307) (lf 7379508356586416799760) (lf 5033271307) (lf 5033271307)) (node (lf 1351139265865949196) (lf 136351924568108) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1108007568553951430) (lf 1004413779524010034) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360888) (lf 765693306419363860) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570207763) (lf 7379517368183718068248) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 9298122882434240004148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944728738600517664) (lf 1062972121162809418) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8657969217) (lf 93463052255274) (lf 8657969217) (lf 8657969217))) (node (node (lf 101715094462613) (lf 8264952078723155656732) (lf 101715094462613) (lf 101715094462613)) (node (lf 11806492703664705601592) (lf 9298140911126400680014) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1080992019110461640) (lf 7453286321284087955464) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506479) (lf 8707773031077955321912) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3178869) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 1080973869248479272) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 105013293285396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 9002812825677532119052) (lf 16443662515) (lf 16443662515))) (node (node (lf 24740957921293) (lf 702645107438092312) (lf 24740957921293) (lf 24740957921293)) (node (lf 16107552912) (lf 1135017065582231596) (lf 16107552912) (lf 16107552912)) (node (lf 104575551798932480008470554) (lf 1004413779926663224) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 81369766526996) (lf 16846250171) (lf 16846250171))) (node (node (lf 83417800140907063963435012) (lf 8043681219631762702360) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136901614297269) (lf 900822184887844922) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925349) (lf 1062972122370768988) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 9003074050948594499626) (lf 3326211) (lf 3326211))) (node (node (lf 6107389979) (lf 1080949679992602652) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 1117024664016519264) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 990866690986704904) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 1044946171204288572) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 136352529317912) (lf 10134560903) (lf 10134560903)) (node (lf 15302295684) (lf 1135026961187029032) (lf 15302295684) (lf 15302295684)) (node (lf 131956429357200) (lf 105014501081126) (lf 131956429357200) (lf 131956429357200)) (node (lf 16980549875) (lf 1062926485121630220) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301723143) (lf 900803493189976088) (lf 5301723143) (lf 5301723143)) (node (lf 1482805) (lf 1135039055815114796) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 122609640030268) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 1062930883168370708) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12147957909) (lf 1117024659184680984) (lf 12147957909) (lf 12147957909)) (node (lf 1126004372998078618) (lf 963883575726948416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1908965) (lf 7748263089678137262088) (lf 1908965) (lf 1908965)) (node (lf 3522833) (lf 1044932977064706098) (lf 3522833) (lf 3522833))) (node (node (lf 85837127537679366701088780) (lf 1117015863359963164) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 40136939708425) (lf 105012487815176) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957302051044) (lf 8117477194329896861704) (lf 131957302051044) (lf 131957302051044)) (node (lf 3391821) (lf 1062960569982206020) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760533807327459983364) (lf 702640711002193936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 1080962874132037676) (lf 1400875) (lf 1400875)) (node (lf 14832787605) (lf 105014769680426) (lf 14832787605) (lf 14832787605)) (node (lf 16712130775) (lf 990868890010189836) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971768328) (lf 981868287690637336) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12416622741) (lf 981883680853590068) (lf 12416622741) (lf 12416622741)) (node (lf 139103053766813) (lf 127556167467076) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 1098969576328626214) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 783712100156801052) (lf 12282159239) (lf 12282159239)) (node (lf 35738221912093) (lf 9298086864632337252424) (lf 35738221912093) (lf 35738221912093)) (node (lf 15503777959) (lf 8707529810309797806088) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 945857082320977976) (lf 3359007) (lf 3359007))) (node (node (lf 990879889489035404) (lf 138546786959400) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6107521035) (lf 860288693293219852) (lf 6107521035) (lf 6107521035)) (node (lf 16040714415) (lf 6567707499954620760076) (lf 16040714415) (lf 16040714415)) (node (lf 3293529) (lf 9003056051943247773766) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 286739) (lf 3178857) (lf 286739) (lf 286739)) (node (lf 1826967) (lf 136351924568104) (lf 1826967) (lf 1826967)) (node (lf 7315431437) (lf 860280997248581652) (lf 7315431437) (lf 7315431437)) (node (lf 1974505) (lf 765688907030675468) (lf 1974505) (lf 1974505))) (node (node (lf 10403029131) (lf 7379535378184181071888) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 117653516058668) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 1004423675128807474) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968632) (lf 801722101559345172) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10134659219) (lf 837753097870065688) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 8855446060660679245876) (lf 35737953558581) (lf 35737953558581)) (node (lf 17248821469) (lf 1044950575089516626) (lf 17248821469) (lf 17248821469)) (node (lf 17249050849) (lf 891806189405896746) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715094446217) (lf 7379517370382741323804) (lf 101715094446217) (lf 101715094446217)) (node (lf 565315) (lf 8265123247394833252438) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 8707664918298619166728) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 8707908139066776682552) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630683653) (lf 3342709) (lf 4630683653) (lf 4630683653)) (node (lf 15100813469) (lf 1008919572671741992) (lf 15100813469) (lf 15100813469)) (node (lf 16175079631) (lf 1044957719029415956) (lf 16175079631) (lf 16175079631)) (node (lf 16846315699) (lf 7453313345080875483148) (lf 16846315699) (lf 16846315699))) (node (node (lf 80999653353768227677749252) (lf 702645109048705048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32439284441139) (lf 1008923970718318636) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139091) (lf 122607895248952) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 909808493555908628) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836931262867980292) (lf 9298059816646293913624) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136351858475188) (lf 136351924617274) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990887) (lf 1099005867393450088) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 9002839868166017318962) (lf 3227913) (lf 3227913))) (node (node (lf 14698127515) (lf 7896107269240841109532) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 122604673818632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194667) (lf 891787497708224520) (lf 7584194667) (lf 7584194667)) (node (lf 3547567) (lf 134148203937852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 136353803845667) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 136355548889128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 63228026183699) (lf 1004418176765280294) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104933028021) (lf 76971720081420) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745239183) (lf 1008889885857480728) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299827) (lf 9298086850338686091310) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369947) (lf 127556167467068) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975724) (lf 9003074038853966594068) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6641530511650192507012) (lf 810733698323644444) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738222026797) (lf 1080981565829988416) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 8707493781512778776584) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 8560199075189475590194) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736230924) (lf 95660598984744) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57730333745221) (lf 1004418174752014344) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 8707809033486695284744) (lf 1957999) (lf 1957999)) (node (lf 3457359) (lf 127550328864836) (lf 3457359) (lf 3457359)))) (node (node (node (lf 110511187370119) (lf 9297861653864642740240) (lf 110511187370119) (lf 110511187370119)) (node (lf 102816082649227) (lf 100059853537324) (lf 102816082649227) (lf 102816082649227)) (node (lf 14765670548) (lf 1062972119015325738) (lf 14765670548) (lf 14765670548)) (node (lf 16577781975) (lf 8707854071681992327180) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187983) (lf 1134990677302935576) (lf 1187983) (lf 1187983)) (node (lf 1499191) (lf 1135006070465888308) (lf 1499191) (lf 1499191)) (node (lf 16980353181) (lf 134153237332036) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 1062940778773020710) (lf 2056431) (lf 2056431))) (node (node (lf 48929945346069) (lf 85766202294300) (lf 48929945346069) (lf 48929945346069)) (node (lf 68723570810925) (lf 9298122893429356281928) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129453998121) (lf 8707610875103090622472) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522847) (lf 1098979471933276216) (lf 3522847) (lf 3522847))) (node (node (lf 221207) (lf 819754091852234792) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 105012756250636) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 7453151215494289850380) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3473755) (lf 1062960569982320714) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 2214830105) (lf 123151745286184) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339946054) (lf 105013293056020) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679251) (lf 6789203536828359393292) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 1134986279256588304) (lf 13624270987) (lf 13624270987)) (node (lf 16040452267) (lf 16643522604) (lf 16040452267) (lf 16040452267)) (node (lf 53332287234073) (lf 1099000916571226162) (lf 53332287234073) (lf 53332287234073)) (node (lf 8255135803) (lf 8707664924895688933396) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 963853888912883736) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 1135043457619820596) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 1098993770618060882) (lf 942181) (lf 942181)) (node (lf 1157563659344281824) (lf 1098971775351947306) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 828750302635278484) (lf 7600896313666168111132) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1630403) (lf 1117015867252277334) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 828737104132898824) (lf 16040960235) (lf 16040960235)) (node (lf 3326265) (lf 5906137148) (lf 3326265) (lf 3326265)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 1008894837687255184) (lf 981902372551442472) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15101141137) (lf 1099000914557960212) (lf 15101141137) (lf 15101141137)) (node (lf 13724936101522781798452) (lf 8707691942095406694412) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 702640716170477700) (lf 8043483061248158040088) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617462112403) (lf 1008926169741606956) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003542139035) (lf 1062972119954849848) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366077) (lf 1062930883168206868) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268876947) (lf 8043744270026546003992) (lf 10268876947) (lf 10268876947)) (node (lf 33539064487979) (lf 8855419042361449857082) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 6124949611188743929864) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 1044932977064640562) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 9298059818845317169180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489772093634) (lf 1004384089891045384) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930605) (lf 990866690986770440) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 1099008059235991612) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 684626311150501904) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 126456052433063) (lf 900815587817930796) (lf 126456052433063) (lf 126456052433063)) (node (lf 12470512453668770955282) (lf 1062972118746890278) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549861) (lf 1098955282677530636) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892968591) (lf 783709901133545496) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864341) (lf 1116992775226048564) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321693) (lf 134155384815676) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609204256988) (lf 828753594928267302) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3691175955) (lf 900805692213231644) (lf 3691175955) (lf 3691175955)) (node (lf 33539064504349) (lf 1080987063388209216) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040927463) (lf 6567707497755597504520) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 1062947375842787378) (lf 3424537) (lf 3424537))) (node (node (lf 121506840682645) (lf 4295327784) (lf 121506840682645) (lf 121506840682645)) (node (lf 12101460469257547055112) (lf 1098983321566609416) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175194347) (lf 1098953083654438920) (lf 16175194347) (lf 16175194347)) (node (lf 3195219) (lf 1062970465587003460) (lf 3195219) (lf 3195219)))) (node (node (node (lf 684626317392527492) (lf 1080943082922639376) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128655344124075) (lf 1080963973643681836) (lf 128655344124075) (lf 128655344124075)) (node (lf 48934106587207) (lf 105015306321970) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554793) (lf 6272640663966070390804) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187981) (lf 7379508360984463310872) (lf 1187981) (lf 1187981)) (node (lf 101717107957927) (lf 9298059832039456702516) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 1004423676470984774) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 801734196724121642) (lf 2023647) (lf 2023647))) (node (node (lf 48930482233353) (lf 981870486713892892) (lf 48930482233353) (lf 48930482233353)) (node (lf 532543) (lf 8855446071655795523656) (lf 532543) (lf 532543)) (node (lf 13282128667113555558440) (lf 7305676339897124077576) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424553) (lf 990893079265837112) (lf 3424553) (lf 3424553))) (node (node (lf 86441664369572614215221262) (lf 136351521865768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981897982089117834) (lf 945860934504169484) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200706664) (lf 9002677717688710758412) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3375457) (lf 8707908148962381332554) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 2214797329) (lf 927851479636181032) (lf 2214797329) (lf 2214797329)) (node (lf 16040714443) (lf 1004411578487455764) (lf 16040714443) (lf 16040714443)) (node (lf 7718199347) (lf 7748434228663000907788) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 1117002668414926864) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174669969) (lf 981894675969933356) (lf 16174669969) (lf 16174669969)) (node (lf 1549291054346862616) (lf 122607895085112) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 16980598971) (lf 7453313349478921994260) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 136349642915864) (lf 14161436819) (lf 14161436819)) (node (lf 31339638497305) (lf 8265042165009354391606) (lf 31339638497305) (lf 31339638497305)) (node (lf 942187) (lf 129755190755416) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 1044928579018358826) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 9297996768450533867548) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1135043459901522006) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 891787497708158984) (lf 16040943819) (lf 16040943819)) (node (lf 3178813) (lf 134148203774012) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 1474692) (lf 1135024762163740712) (lf 1474692) (lf 1474692)) (node (lf 123159128375440) (lf 860288695038050342) (lf 123159128375440) (lf 123159128375440)) (node (lf 1675407238955302964) (lf 909804095509331980) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 85771571798148) (lf 83565836828696) (lf 85771571798148) (lf 85771571798148)) (node (lf 1089973376620331187) (lf 1080987063388209196) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8191345281055680184474) (lf 14965833788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 8560199058696801173524) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99516339658901) (lf 1117012564556595224) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001260109979) (lf 981894675969933376) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 630578718649188360) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 909824986230325298) (lf 3408145) (lf 3408145))) (node (node (lf 33537050976269) (lf 8265105201110486532124) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 1004400582565707784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 891787498916200456) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260743) (lf 1098987168514752580) (lf 3260743) (lf 3260743)))) (node (node (node (lf 22541666230281) (lf 1116976280135467024) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 98960341893164) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309248211) (lf 122606955495466) (lf 16309248211) (lf 16309248211)) (node (lf 2023543) (lf 8117477196528920117260) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 83567179038744) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 9297996781644673400884) (lf 134702591025331) (lf 134702591025331)) (node (lf 139103322218715) (lf 115461539381316) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 91264028999718) (lf 974959) (lf 974959))) (node (node (lf 12282175639) (lf 1008892084880736284) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860061) (lf 1135039055815114816) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 7305577260705321746440) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 8707908135768241799218) (lf 3391773) (lf 3391773))) (node (node (lf 8117288054694580748428) (lf 119852807585832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15638012041) (lf 860278797688422412) (lf 15638012041) (lf 15638012041)) (node (lf 16040943823) (lf 9003056017858387312648) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 1044943972181147718) (lf 3359063) (lf 3359063)))) (node (node (node (lf 900803498022609030) (lf 900799095143497744) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 33538124898317) (lf 900822184887795756) (lf 33538124898317) (lf 33538124898317)) (node (lf 135804116164807) (lf 105015306387506) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 6789167512429386874900) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1204243) (lf 8855247886883911794712) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 8043744285419708792884) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 122609103208522) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 828755794488393770) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252196339615170568) (lf 1134992876326191132) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564859) (lf 9298239987019668127816) (lf 1564859) (lf 1564859)) (node (lf 136904835899593) (lf 8707628889501600137224) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309867) (lf 8560181064089500958776) (lf 3309867) (lf 3309867))) (node (node (lf 1564833) (lf 900819985864507432) (lf 1564833) (lf 1564833)) (node (lf 6241738821) (lf 1004423672578670604) (lf 6241738821) (lf 6241738821)) (node (lf 16175194345) (lf 747674507984289804) (lf 16175194345) (lf 16175194345)) (node (lf 3490145) (lf 1062977062656868440) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3260771) (lf 548869) (lf 548869)) (node (lf 1826971) (lf 1135007169977434152) (lf 1826971) (lf 1826971)) (node (lf 7315480589) (lf 1099000914021089292) (lf 7315480589) (lf 7315480589)) (node (lf 1974509) (lf 8707610877302113878028) (lf 1974509) (lf 1974509))) (node (node (lf 2885902347) (lf 7896017190651223769104) (lf 2885902347) (lf 2885902347)) (node (lf 1433647) (lf 1135009369000722476) (lf 1433647) (lf 1433647)) (node (lf 999917328870719638) (lf 1004418177570586674) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 8117333085738890510356) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570256915) (lf 8264961083723387158552) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651826838) (lf 8265123228703135580212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471084095537184) (lf 1099000918181838922) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657838145) (lf 93464394432554) (lf 8657838145) (lf 8657838145))) (node (node (lf 101715094462601) (lf 1116991674103791644) (lf 101715094462601) (lf 101715094462601)) (node (lf 96718788228421268288241696) (lf 8855446074954330406990) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117020816129425608) (lf 7748434226463977652232) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162419) (lf 1044936275599753272) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3195253) (lf 4630585349) (lf 4630585349)) (node (lf 6510092321) (lf 136352864206888) (lf 6510092321) (lf 6510092321)) (node (lf 15101190345) (lf 122605479329812) (lf 15101190345) (lf 15101190345)) (node (lf 16577880275) (lf 828739301277106188) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946296333) (lf 702645107706527768) (lf 1946296333) (lf 1946296333)) (node (lf 16107552912) (lf 1008919572671741996) (lf 16107552912) (lf 16107552912)) (node (lf 104576584825608357357961242) (lf 945860937456959544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 1044916484390223892) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 8265042148516679974936) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136901614297241) (lf 927843783054721082) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990885) (lf 1099000919389798492) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 828760191998033970) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 136349911351324) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768226848834) (lf 9298240000213807661152) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9224444023324234301610) (lf 1044909887320457224) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473729) (lf 1062960569982206012) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 85764860043292) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 1080987063388209192) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 122606687125542) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 1098955282677465100) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301985295) (lf 927825091356852248) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579221) (lf 138555109113900) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510321755) (lf 12818513980) (lf 6510321755) (lf 6510321755)) (node (lf 141304224653533) (lf 8560280123490093989908) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537312389) (lf 9298239960631389061144) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998013082) (lf 1008919572671742016) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443613413) (lf 630578720528236552) (lf 16443613413) (lf 16443613413)) (node (lf 3424531) (lf 1062947375842623538) (lf 3424531) (lf 3424531))) (node (node (lf 85837127663781805736280084) (lf 1117024659453116444) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333745223) (lf 122604673859592) (lf 57730333745223) (lf 57730333745223)) (node (lf 138554573168874) (lf 8560199052099731406856) (lf 138554573168874) (lf 138554573168874)) (node (lf 3359055) (lf 1098989367538040900) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605864921497911300) (lf 7379400270195359711248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 136351521865772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16443400341) (lf 1004423674591936554) (lf 16443400341) (lf 16443400341)) (node (lf 16712130743) (lf 1044912086343942156) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956877) (lf 1008889885857513496) (lf 9731956877) (lf 9731956877)) (node (lf 16443187381) (lf 1008905279020466228) (lf 16443187381) (lf 16443187381)) (node (lf 16980386013) (lf 127558314950724) (lf 16980386013) (lf 16980386013)) (node (lf 2105567) (lf 1062940778772856870) (lf 2105567) (lf 2105567))) (node (node (lf 14429642887) (lf 810733698323677212) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311917) (lf 8043744296414825070664) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076870068535266164902) (lf 747672308961034248) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 101160975827000) (lf 3408159) (lf 3408159))) (node (node (lf 270363) (lf 837765192095219752) (lf 270363) (lf 270363)) (node (lf 58829979639883) (lf 1004403881369075724) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 6789068428839538032652) (lf 1974385) (lf 1974385)) (node (lf 3342681) (lf 9003074066341757288518) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 109955995140136) (lf 1564815) (lf 1564815)) (node (lf 7315628045) (lf 1004400583371014164) (lf 7315628045) (lf 7315628045)) (node (lf 2105585) (lf 765688908372852748) (lf 2105585) (lf 2105585))) (node (node (lf 11476770955) (lf 900799095143661584) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 119852807749676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332287348809) (lf 1044957721042681906) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056315) (lf 801722102096216084) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 1116994972370288664) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 1117015864970575924) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304993) (lf 1044957723190165586) (lf 15101304993) (lf 15101304993)) (node (lf 17249018097) (lf 909820588183814186) (lf 17249018097) (lf 17249018097))) (node (node (lf 101715631349897) (lf 1116992773615435804) (lf 101715631349897) (lf 101715631349897)) (node (lf 581699) (lf 8855419057754612645974) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 9002812823478508863496) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 9003074058645175894072) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 10805780625) (lf 1080977167783411752) (lf 10805780625) (lf 10805780625)) (node (lf 15101190289) (lf 1062954525352886292) (lf 15101190289) (lf 15101190289)) (node (lf 16309182643) (lf 828739303156154380) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 7379400274593406222360) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031301390908245950482) (lf 1080981565829988396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439131) (lf 1004423675531460664) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558125) (lf 81369766592532) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182836931263069331460) (lf 7896134288639582126104) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136351858475160) (lf 1135009369000771642) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990891) (lf 1099008064269221996) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 97861098766386) (lf 3260681) (lf 3260681))) (node (node (lf 12550627475) (lf 8043681221830785957916) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768159698950) (lf 122609640030271) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389501035) (lf 909801896486141960) (lf 8389501035) (lf 8389501035)) (node (lf 3178821) (lf 1062970465587003452) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 136354475016227) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 1135039055815114792) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668972421186) (lf 122606687289382) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114405) (lf 990868890010025996) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892722831) (lf 1080947480969150488) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 1117010367009701934) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869853) (lf 127558314950716) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975708) (lf 8707628905994274553894) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237015) (lf 819740897712603164) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 136353803845696) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 9002641686692668473352) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 8707773027779420438578) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230805) (lf 98959536521256) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166948361) (lf 122604674023432) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211023) (lf 9002956938666584981512) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 129749620555844) (lf 3490127) (lf 3490127)))) (node (node (node (lf 84122371432581) (lf 79167790317584) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167055019) (lf 900819985864507436) (lf 129205167055019) (lf 129205167055019)) (node (lf 16376283284) (lf 1099000916034355242) (lf 16376283284) (lf 16376283284)) (node (lf 16577781943) (lf 8707908114877520871436) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 1116988375300423704) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 7896107282434980642868) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520860) (lf 134155384815684) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 8707908129171172032550) (lf 2056415) (lf 2056415))) (node (node (lf 31337759285257) (lf 900805692213264412) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570810909) (lf 8265123239698251857992) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282160193960349040712) (lf 6789167505832317108232) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162407) (lf 891813885987291192) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 98960341893160) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 122604942295052) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657386792662171752) (lf 666609716570521612) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3490139) (lf 1098989367538155594) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 2214830097) (lf 131948912050216) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 122605479100436) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 801717703512834060) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 7896107262643771342864) (lf 11476885643) (lf 11476885643)) (node (lf 11745419407) (lf 138546787123244) (lf 11745419407) (lf 11745419407)) (node (lf 1549291054346977352) (lf 105015708975160) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16980599027) (lf 9002812830075578630164) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 981868287690801176) (lf 14161207443) (lf 14161207443)) (node (lf 31339772715033) (lf 900819985864589366) (lf 31339772715033) (lf 31339772715033)) (node (lf 827427) (lf 1099000918718709842) (lf 827427) (lf 827427)) (node (lf 3162371) (lf 8560181056392919564330) (lf 3162371) (lf 3162371))) (node (node (lf 828746454143238280) (lf 8264979100320919928860) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663171) (lf 9298167937122211463254) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 8560117987306438590472) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 120952453627964) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 319523) (lf 1008923970718318632) (lf 319523) (lf 319523)) (node (lf 16174882961) (lf 860280998456541222) (lf 16174882961) (lf 16174882961)) (node (lf 1675407238955417652) (lf 9002839847275296391180) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 79174300680324) (lf 8264843990133075312664) (lf 79174300680324) (lf 79174300680324)) (node (lf 133602945179827) (lf 1080983764853276716) (lf 133602945179827) (lf 133602945179827)) (node (lf 120410684874907) (lf 1098983324787834936) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 1098959680724041748) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 99516339626131) (lf 1117010365533306904) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064422427) (lf 1135043458022473786) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852597349) (lf 6272523563778688778248) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 1062947375842558002) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 1117005967755165724) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 860278797419986952) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194605) (lf 1044909887320522760) (lf 7584194605) (lf 7584194605)) (node (lf 3342661) (lf 108857557303364) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 684626312492679184) (lf 1122313) (lf 1122313)) (node (lf 126455515504774) (lf 1008901980485435436) (lf 126455515504774) (lf 126455515504774)) (node (lf 14698602707) (lf 1098983323579875366) (lf 14698602707) (lf 14698602707)) (node (lf 139104664461493) (lf 891789697939456012) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7600842263877932630150) (lf 810731499300421656) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299797) (lf 837768491032854580) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057693) (lf 122608834625604) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 828753595465138214) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 927827290380107804) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 136354475016256) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577798375) (lf 6789068426640514777096) (lf 16577798375) (lf 16577798375)) (node (lf 3473689) (lf 1098976173398622258) (lf 3473689) (lf 3473689))) (node (node (lf 121506840682637) (lf 109955994976296) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638012103) (lf 1099000913752653832) (lf 15638012103) (lf 15638012103)) (node (lf 16175194343) (lf 8707854069482969071624) (lf 16175194343) (lf 16175194343)) (node (lf 3277139) (lf 1062977062656868420) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7379382255801213173892) (lf 136349105848336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128654538793098) (lf 136351656099884) (lf 128654538793098) (lf 128654538793098)) (node (lf 48934106488855) (lf 97862910705714) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554745) (lf 6567788569145960087572) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805715081) (lf 7600869289869380583448) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 7896134304032744914996) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 1044957722384859206) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 8707664936990316838954) (lf 2023615) (lf 2023615))) (node (node (lf 48932092911641) (lf 1008892084880769052) (lf 48932092911641) (lf 48932092911641)) (node (lf 516155) (lf 1117015866312753224) (lf 516155) (lf 516155)) (node (lf 136905372803303) (lf 7453250292487068925960) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162411) (lf 1044936275599589432) (lf 3162411) (lf 3162411))) (node (node (lf 1319067) (lf 1135006070465789992) (lf 1319067) (lf 1319067)) (node (lf 1053955576127045770) (lf 1004418175020449804) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192107241) (lf 6272640659568023879692) (lf 132507192107241) (lf 132507192107241)) (node (lf 3408225) (lf 9003056054142271029322) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 873778601320824964) (lf 3482023) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 4362346521) (lf 963880277192015912) (lf 4362346521) (lf 4362346521)) (node (lf 13893197967) (lf 1004413777510744084) (lf 13893197967) (lf 13893197967)) (node (lf 16577896691) (lf 8117369110137863028748) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 9298059812248247402512) (lf 1155085) (lf 1155085)) (node (lf 1425552) (lf 1008916274136809516) (lf 1425552) (lf 1425552)) (node (lf 1794139) (lf 891817741928415288) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 8707691946493453205524) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 1134990677303099416) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 1117002670965063734) (lf 35737953443865) (lf 35737953443865)) (node (lf 942115) (lf 129757338239064) (lf 942115) (lf 942115)) (node (lf 3260675) (lf 1062942977796276266) (lf 3260675) (lf 3260675))) (node (node (lf 3959660571) (lf 900805692213428252) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 1117015867520712794) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943787) (lf 909801896486076424) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 108857557303356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 1867956) (lf 1008926169741606952) (lf 1867956) (lf 1867956)) (node (lf 131955221397648) (lf 1004403883113906214) (lf 131955221397648) (lf 131955221397648)) (node (lf 139104933028083) (lf 76971720015884) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 810731499300388888) (lf 3154255887) (lf 3154255887)) (node (lf 1089971177462849682) (lf 136354475016236) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9224371956933029675162) (lf 122608834625596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 8707773011286746021908) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537345173) (lf 8855446045267516456984) (lf 10537345173) (lf 10537345173)) (node (lf 138001260044443) (lf 1008916274136809536) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564549) (lf 630578719186059272) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 945853783786160178) (lf 3440913) (lf 3440913))) (node (node (lf 51129237020685) (lf 1117010365801742364) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 1004403881100640264) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 8560181037701221892104) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293511) (lf 111056580591684) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852274697) (lf 9297843639466133225488) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 900818886352863276) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 105014769516586) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 8560199054298754662412) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224988445433233416) (lf 900803493190008856) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12148170901) (lf 900818886352961588) (lf 12148170901) (lf 12148170901)) (node (lf 123709890977949) (lf 122609640030276) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 91265371176998) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429659287) (lf 1080949679992406044) (lf 14429659287) (lf 14429659287)) (node (lf 35738221977645) (lf 138555109113920) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911015) (lf 7453151213295266594824) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 9003074055346641010738) (lf 3473693) (lf 3473693))) (node (node (lf 990879889489084564) (lf 123151745122344) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127556839325832) (lf 1004393985764278284) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943791) (lf 9003074032256896827400) (lf 16040943791) (lf 16040943791)) (node (lf 3178841) (lf 1062958370959065158) (lf 3178841) (lf 3178841)))) (node (node (node (lf 900803498022609028) (lf 1008885487811002384) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59927477723179) (lf 927843783054671916) (lf 59927477723179) (lf 59927477723179)) (node (lf 118211661586583) (lf 97862910771250) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 765693304540315668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1543675923) (lf 1116991673835356184) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 8265105214304626065460) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 1004423676739420234) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 828755795830571050) (lf 8658067553) (lf 8658067553))) (node (node (lf 84628054252200188107210760) (lf 6862999529118679597084) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564855) (lf 1135043458961997896) (lf 1564855) (lf 1564855)) (node (lf 136905372803273) (lf 9002776794681489833992) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326251) (lf 8707755016679445807160) (lf 3326251) (lf 3326251))) (node (node (lf 1826977) (lf 981884780365135912) (lf 1826977) (lf 1826977)) (node (lf 7315480645) (lf 1044957718492545036) (lf 7315480645) (lf 7315480645)) (node (lf 1974511) (lf 747674508521160716) (lf 1974511) (lf 1974511)) (node (lf 3514795) (lf 1099005860212703320) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p29940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448e10d8801038e1d8e3d68762a217089c885511f8d3a0d0a285c4f30a1535862eb85d50a61070e88f8d610382070c6994d619ac206f46a451218ab6160a88fcd591a7a06fc6d2511d808e00c403a490f9176243c1ac88eaa2370a642fe82a09cc70ffc2068e62a2331e1c3d74a05871a00b409590d1073524265028908a22f0e642375115950a269c4cd834d12f5444e27f866d0766122a888c4ff202e440c336848aa21f24ac02e889ca21b2474487834d11d5442e27987070a0e424c80a50fd872e16942984a85a1fa2a541a78a84868b0df41a2510983ee08040c851078066011c03a4b1984621442405c59101061484134880b0eff1e7c3bf4a0596320c7c18a8a049633286418b8b189213242446883131239441600d8074a207011c12c51018ac6157c37d42af84760aba87fc229032143f61ac8365165943ee34e8344a10f1c2c8434905920a0c4c48850f98a9e00fc2ba806921ef204c398c7f30e61073e37b86f5039d43d62ad8254a1e702fc147434786fa0d1a878c37d0d3a0d1a877c1ab03c143b62d2809b04f143ae2a582e1048943a629c8574a1cf178c2ef8530a1cb11d424d4fdd8472020c1354fb79fba3f341e58fb69fbb0f441e28fdc9cbb12442498b769c9f393c0bc81711bcd393e717816f1bdd392e7258e5d1c9e0ffc7364e5d9c9639741fe8e529cc30f4429c839a9cbb100c725ce611cba10247254e7d9ade39f40b88efe95ab40448728ad5062a2baa872d01111fd438e01c814ca1c31bac370868aa1bf057c2444fd5880a10047ea50dd83ee08040c950db8472022413547b58fe61ed286cc1f70402066286bc54b0cb51d3e3f9874e8c17182c2fe86faa1ab00dc11e50d3806e0912868c7b70ea31e7c3a850cf8812102c6a650cd8a5614b435450178aca405a865c6f10dda1bac128830904120a6a864c5d106f602fc14643898dfe0dd411383670711431e3808386a18b13cc3818508a1870ba40cd50c18f0e1d2285fc0bd0e121bea85ec3950a0213fc1de50bb8cf21a0437d50b982e204aa85bc617020618ec82382b08f0f20cc3c350b58b6e16cc560424385ca066e01c8242832f065c0fc819aa167047423042f186f20bc2858c72b0f6142361ba908ca15f02441fa50ad835a06a41fa50ab89fe058c00f81a7042542a63d0878390821e0a853c4f30a120714852c7f70ebb20e43ae50a382be066205ec6990d2e14c205cc0b9002602f2850c1ef01c1427e34d84e50da142760d084a8a13717442f9509981220fe222ec69f08ba12fa84bc5410b32171284ac4f3044e423428490938f521ff63ff87fca1231514847c03704814236113838aa11700d4086801ea1131a540d28338a10f175437d508589f613a4288508389fa0df435386faa10300e4238507f8af21a0a83dc64b0d9d0796317811d057d078e0f181f703c941a61678103025941862a9804107591cae41a872a826f04dc830506381ea02da38cc0d9054504de09b8d951ee6418c38c907b1f011a3634e86fa8d131a343718688a0cf203c3d85063804e3dca38cd0630a52149438c838f1ef6106c1fb47b98e161b2a38ccf7320c604dc6ca83d120d21ebc38c87b90a52149483383f6a0d314cc1cd5063a0d2418a83ed0370f5d41ee1ff9062826f418c09b9069a0d23dca837c02f20dd04de2a48f891ee604dc83cc40d1c5d41c60b5812a826f41c42948033003e03c4059823d00ea04dc80e90778452065283ac40d1f1141ce1418f66a0e33dcc2a48f8900221034717906f81de02da836c52504ed41ae35a863aa0d30ffc2068f81012238ba833c41308363dec2a7803f07551c8639088290c75419633881690609418e2a48f88a0c315147c3505f81f201e282ec1890306084a82dc1050259416633881690911415e1c98615020a11523a6c8190e9941560fa87eb10721d9a829c6750cf61bea828c69b097d413e2a2823e80ff023c059407d80fe004403e5049872e4122826c55b20970bec0c5c04f04b106160c2818b029906160868213030a0532824c5a501360fda820c6a50685001600280032081043e047829104ed0436087810d0425411e3c38833104940ce2ba876fa0661dba822c54904811b5628085e508491b4e36986e10da94036171900ca08720342ba50418c2e0aba81fc52304b140f60ae832303211dce3b987bf8fe61efa81dc2e92073152c12250378e321ee2816c00500060b3481650358f7240ce419880c8eef20cc3bb479582be084a393c7270f293c3e2c8858f1e1d1f5e39087d6a063001c000902f8a9e0eaa407c5750e3b1c74407502d866a185c158478b8e421e2a3ddc71d0f7540ae172823ca053151412050278a8a15247eb50258c1a16123c4c8330edd1dee3c4882f0ef5408e2a88574a04303943a0c7fb0b97207c3a0416382c6059c00f45c78b9614942e3501f82ca058400f501d82b6056400f501b8d3606b425f5019817e038a80bc05304b140561ba8388a027404c18683191409404e58c830f143140468078b1906222472807c30d06362422806c1110c4a0afa805c1f9040207827c2c1a9035a0fe27b8d00b1f0a10347b8500b880e10047bc5009881a3e4a0eac5370c65073e0e781d5042536f61e183d1079a36f2803c6e90dc206ac1a24ffb8dd21b9c025804f042539967328e6908163fea732c40d08123992802c227070d) (ReplayFast.packedGroup 6 0x17c07151df844e42da8b9d1730be14776112805f092a142c8ab817e907b1a7441e51d1a38a07bc8e851c18e0a470241ec41707c20f8c58484dd1079476e3a0850aa3b31a541f184a8a3af1d640bf51d5a03e0c1a8e9c0c7083147468ce87a90ec21d0c382821922de029c8e281c90182131457d842715e6017c58c88fea39f086426b90b6a39b1a9c26151cb82ba0c128e4c0c108320f2c2f951c78a4e0afa8e2d0152387466407051c1a33a46fe8bd85f0907b06cc26047638d7e1d8c41e51bd8c8a1b2a8ddc1a5095146e60fd8209032546de0ae8306a36b011c12b50f9a1f20eb28d9c55b04ad46c68cc9014a35f054c0bf51ad8e0240528d5c019077546a62a4823ea34f06b426051a580c2038a8d1c565077546860d084d10beb1a4425441dd845204fc0ee45ef8bea1b642f7519f84360eb28cec21923371c1480a51998e861ea28cbc0e1018210a457d5195844e1c1c80a87a90ffa142c85b848f098e2c0c584901b89fe115c80d519389d608b28c8c7072029463e0198244a31b0ddc3a4812aa16f1c1c85b518b832e057419651898182105a8c3c5cb01c5461640185f2a307024405d50a5839242941d651818be216dc533517f8b9e0e7c20c517d842e137458480a7034207243af85cb21722bcc03080e4a173109c85c80e0a2f71eac411517986ee1eba8bbc2330a214276019909ca2eb08cc4145173a2d6142a116c22d0a211d663ac87a8a2e3421c03c516f814e03928b6c3ad22d71ff441051698f8e1cea8b3c0f900f945962ad9102a2c71d142f951618d22129a8afc5e70551454e1048198a1f31afc879c7eb0fed431e8ae874101c542de85b9014a173030457d4387870e42de3d490a78ffa0eb2850c039213b15141225095835a2c22810c225015240841d6508780860114109507fa142072283dd02122b941a607085f10e8b1d14411502f803201d280cc53f2281401626284709fab08a48a94e618762122a4fec69109e9210606080e2907f00cc11e48398f2e0ce241bc11d0c5e0b02405c239101520d61e590f8906708ec85b48318436429a417c02521710dd61ba9094905313ec4fe481f880e3f5240ec0271cc1206634c908690130dec879480786ea431a27ac4f5213920161c7902e8fff00b483447f38cc641fa3f7c70920f50e2e1ba838a851b0dec146426b847209aa134c23904d114261119018875b13cc28443a7871e0e9a1bcc38f07590bce1bc82f2849b08dc126424b846e092a147c37b051d099e11c8266856308ec15847ad86ea40121c3c375070d0e161ba838487070dd41c144538726114a1d4c38f07510eae1c783aa875f0e3c1d7444f8726113a228c39308a1129627a84a4895313d4254441789f2105a251c4f509451c8e3d687228f571eb43d547458f5a1d120fac7ff03e91d863ff87608f9f1ffc3e7479f8ffe1fba3a1c7ff0e851d663ff8758801f1e7c00747398f3e1ce2399c79f0e651c6e3f9871a8fcb1fcc3f247d98fe61f62401c81f10391f3640f87cc821720c408547c390621f0a3f5c839106d1fa641c87ea8f8b20e43e2479990721e623c0c8390f011b7e42086de8e3f210438f47e390821fa23eec8410fb91f1e42087c68f2f21043cb47e1903220a23e9c8190fc51cde41787368edb20d43f0476590661d921bbc83306ed1dae41987d28dbf20fc36f4521900e14823b4c8050a411d9640185208e8f202429041f58ed607d2392c76903e91c8e3b681f48e3f1d940fa410b8e8e042a007c725001d1c6e391800e8e2f1c7c00744f78e36003a1bbc717001d0ce61bb8338894f13d4253447b89ee11ea20ac4f90829106627c841888ab0e4c22a450789e6141a282c4f30a092c5e1138b16a23f0df488f505189fa414258cc4fb1631437e27f90dea1f70df487d515d844a4312846c7072119436e2c990daa15b0e5c85650af872e42ba859c62f216542661cb9098a10b08b4842508986ee4222830c38f20c1117627e845ca0830df4820501b89ca406a815c03920550a6e1c0829a884b140421244bb89fa12ea1fdc39707f50fd61cb83f487e70e5c1f9430386fe0c0a183c37f060d0c261bf830886930df41a4434386fa0d0a1a0c37d068111861cc846087770e541dd448d89fe1232245c4ff0915122627f848886030dfc180430586fe0c121dec39507790ee61ca83b8876b0e541da43b7872a0eda1fbc39707ed0fe61cb83f8890b13fc242448789fe121a288c4fb0a21130e27e84c2897f13f425f44bd89fa12f2260c4fd09813e161cb8f848a530e54294512f864e44ba8adc549211d430e2a590c2a0b313fc82c506586fe41928acc103055e430409651578ff21d564188754a2ab405c12c855b07bd454e09f81928ecf1d9c0fa5151805a0e6a8a7c12d229b43441cd514b820a28128a4c52d0cb51dd64188774a28f057c88881928f1f20c43c75047a08e0aba8a2c1ab03b5450e01691418c7244fe1cd913d8f6a20aa89dc103140944e6149809304ed44de3a7882aa26b158c2ad8684a26716f42df8530a263011c02983de8a53014c2b283bc81a7034c068801e87370e341cd4017802e14a4120512f86fe199c0ae8304962f13cc383850693fb139c2884905962e2414462831513f9241618f8904a25b1a6c27286ce962f244458b8317141d44ae01991032253148c12051278ab640a4892c01104b1)) (q (ReplayFast.packedGroup 6 0x2edc928c19102de22fc18988f2a49f0b1c146524d807209142a2828d248b1ba437b8682858f1ba41bf86f7248e30e41638c57059e0b246048c3d0486491419642c7a48e30e410581fd06fe430c2a58c09048a0b1c0198c3d2497064c1955249806640e2923c37d06fe490a922c5450d05490e15e82bb0a4e490600a8244a47f0ca491ec145032948ee1b18806a38b1c14316c223238918a63168628a3fb031c8fe4eaf881a3aba8fac15f03251af626486910dfe086c8fa836f0d79465e11280c1232e142a91cc7090c961a1a91bc7110d0d455e110805f22ad48d606480cb003d08b62748711045948ce0d481a700de01ac00f5231a3320e2a19cc19f0d260ce2917c66f061148b637f84c9075948ae11284de8cbf089428541578cbe055c179522991a616d446741c986ba07225cec4911739489e80f801f056a0c12845c08f211548966cc81711d3d42d691290b51579489685a85b9174d48864a08e5d172929c65389220a447125445d4abba4462aec265897ca447132426b897494e31254538448d82d21232910cb6b1fe712444954a71891e24da0a8c15102a629c27e0c1a703b5046e725881f1f8210347f941178236045c109445f88be13ba7f6cfed1cd210047e7521f8b6e16cc56349c389a6135426389c2a43b115c2424fcb8292076a732ce651f95486e1ee8588966b1a4c3488b34a4331c0434884cd23d1485e1be81ab042548560d583468e8b017c3a242f182ae0bc2908c2df033546461139190a3771a548dd458b835643ea2c4c5890a46162a83fc2170e861d8483f5205a3ea1d040704725826a050c00f471f8e4a03820b6c22509e6038c39d85cb0e3e1fec0b6850a816700bc059520388ae1222126c03d049947e602f817ea3e3048c10a81c6a3cf086c8fa47638ec6071a8f2c03100ed465e20b91958f9a1fea8c0c2ad211145fe08882baa1f305a424550f382be122a35ed0f30d7942de37f90f8a15707c407142f18cbe0bc2853c7f50759425639187d08ec71d843cd41c9833e1a4c3b181c8a0db057c7304b158e9e1df2589c45720b12c3e36d86be96131c743d84afba10e01d2579c7550f4a0e2a575c44708dd2b6e3ae81c8959305740ca4a678e1a45d24fac54b047d261e11e823f002641b247fc0330a92091241ec7e90fed206e8cc908c89d740540e487610f51137e06080e0851b13ac26f8439161e0a74575822714ce13ac26f8439161e23fc4c3883d06ce2c541a68adb035643c4132870b0e0e10c457d8ac90ba6031c40d80af04ee0a342de87852422429a41ec4eb09be10dc5798439161e42dc8ca9202903713ac11584df08722c3c383883d075a42dc3fa87830f8e206a47fc4d506ca42da40dc4eb0456137c2188afb018e48048fd92151612099427281ad162a0d448fc8ada89bf13ac58989f5085e2bec2e78aeb0e0a23fc26f87c71036460247fc4eb01ea2c4c575870513ea10bc57d85cf0466299c2db85f110461eac8cd836506ce0d34902898689bf2bac10f88ff0432261c0f58b1309d627d42178afb0b9e45fc20c841716060e741f083e302be2c2424581ad09be1bac2605069816242aa4facb0f13ea089c57549f596262c3c38184eb23e2261c11580f5107a0eb43fd880314ce16dc2f885ef0b9e2bec21592169113069c0d4801e907b131426390948e8b05440bf44eb911220f48cb84eb0c1e181c2168afb0e8a03042748a670152038439d87c715d6481c58a86d123ce1a7436c8adb069a4792275c88909d61d161118aea89d72c4c8cb888909d6030457d842715e6299c4fa80a90b6e1d12275d197107a2c4c83486fd162a13ac36c888914ce02a42db80e10e761d0c3e388210bde479c57d8427242f2bcc2b689f4a0d32c4c8cb888914ce02a42db906901822bec2138af313ea1d162b680610bde1d14072506991122c4c53380a90b6e465c83489f48e4b172c3925215a1de078456d819d035a2c2490091d90f931fa43e45197907a222458782250552183c3038a670152484457589f50e0e0eb481087fb00c2172c8cb8af2a42706ac878521189a6131c58a909f1611483e09f8194a41b08a409f90dd03b5482e0d3813903bd455e28591570301482637186eb0da1481e380836723c9481656d8b1509d643ba901c4d3162948061f191fd8ba6105a314c6290df547ee2e9828ca3a33e14212517d8f521ff4285516f8d4a0d1a85cc457097e1bac2445095a12a078241ec889130e029c8fd883d08662bcc57589f514ce02e40308365107e34f241ed1fb1112261c0538217162620f426c8b150e1a42e241ecb1323fa20f458a50b995d61c14533836523a120f68fd8889130e029c10b89f514ce02e42db917d15b645bc579842721722bec39d85cf01821f1c41e516f842e15b403085ef0e8a45ba834c0e120d21d0c2e7882115f617bc213856d15e545f61ac917d1c8147fe3868828a3fb2c4c2d986ab1112261c0538a670172171c1b88e44a35b0da48d651fb9112261c10b8b0f23e3135457591f1216d47e63538346a3ef1bcc14d51f589ae47ce37f83aca1371fec40185cb0fea1e0c05f85d12136202412f80e2a3e30d9453351ef86d2473a8f6c59b04e91e5627f8794a3d71c048f4d0150d7e1fac3d151e7882e0f841f18b090d36469a8f2c223015247128f1c13b0262007a8bfc435085e2bcc8bf8afaa3c3) (ReplayFast.packedGroup 6 0x2f9c173828d17d62f6c27f84fd05962f8c31290d70d9211b408e8460a1c7044487152bf9f96445295ec2c505ca0b9c16c8bdb180e2f8c0168c218c2e040c1cd87af0f6e1ecc3c3875118414aee1cc90b2a23b03e488e52b985da0aba95bc26117664ad60199044a5672fc42948bdea56315240cd52af89fa1404956c59907e54aae27f8501077e0f441e18bb317e24aa602483b6a49f14e427f8501249e2fc42948bdf0aa215d41df83d1076e01245d951938e1a464a953c07305514a9635381b3068d24361b4835d12194a8e29f882510561e1c3da8005073547a6380869123d1468e02991a2a5431c3c345468d8e161a3294fc1030c2e0b3c09590c1a1820ac294cc3cd252f14e4941c25d0ae949de29b8638a4af181c2e352438522095a7eec559077134be2298d2b80120de268ad277089d344616b81bd20b512ee34d84ba9a1b166c2e24cd18b320fda666c6330b6615ba661c5a507f132de2a783cb007e0eaa659c2d7252e06f4415874f20b5329e2c882811fb9328e17a8258993f1a743664c978aa20932634c54f079615d2631d27708a1316e17a82be986f1bac3718c338cae1b32246c671091930ae292852308360ee400c83f698431f84608c2b10ffe0d7431d44eb843213aa604c0f501713016084861d08a92fd60b8806897d3002c1584be586a229725ecc37f06552f563c3879c950b06dc05d457186ee1d22152c37d06fe490c152917f253e314c15d8237058a0b645428571193630446538be5192e0e340168615020a09d494b8c5b104a20ac2c8876b0eca1ed4229854d0aa60e6c2398c9f07fe0efc1da841b194515c654282d9058a0a94600917f253e314c15d82370ae22fb466e8cbb04ea0e4c30a929718be20942c887650aa242446724571858a0aec11b838d0ae230845ec8c150c2a09d435a8c0d0c76164441287652122154461545718dd216a437886cd058a1bdc2b88bd517d209d4848868518d2495c6664be9820a00b45f4929710561d3c94c4bd59a1a42445fa45718dd216a437886cd058a0aec11b86f70ad2154412e86850ae218545fa8cc304ea1ad4631827f158d15c61c68639104a209c3b2871d0b5a15c2542c2d9058a30048bf929f07024a0c6198c05196e34548488d2b150a30245ea4a8582de4a92152cc01150a30141528d2e98030df41bf92a0950b45fc94f8c5306fa1ba437b8631254630dc6178c011a2200b40828615248e32cc16a8cd121221a145424c37a2fe0a9461b8be5248f0b64923517f86fa0dfc16f917e986f07f41028be903b60c2c318837d0dd21bdc61b868522294a961e88a04950b2a1431c913702594a8e5f6915b19d14a7e94f85370a7e33948488beca53f0df41bf92830a724a7c950c62505c20af294fcc05212234aa941c2ab25060b84676529d802a007405b529b803202da936c02f24d9345607e8d14a53304ac0b98bf8a52f185483545818c1a160262bc0150036315a94ac015003a03d405a529380ce43dc2b94d15820a0df41bf8c530586189468a50b1a1620e6a13dc083010a317c13d8cd8a51f009c1cd90b100cd0aee94782baa5231ebc1cd50e984c21ec438e90e8a51f0dfc1c0825300220dfc1c0912904a94a3629585c8a517004412052898a561702943c5230a5617124f6c6530d0922fe45f89ec8cb714bc32d525186fe4942942c03f02de01a2941c37d06fe33b492f8c7c84f70df41c085a5013609ea940c5910ec949fe29583f6a4fb040c167927ba4f244dc41752798a6e0b3c92552778fae1ef293ac707098e0dd2451c8a110ba124445152738dd20dfc37b927283eb13e406381f4a4e70cbc19592718ca61a0a937c57f0d0549b603b926b803202d2152c3810c0e03d4152526982f201a2933c60d0875499620d9048a13312ac84c526380920eea62bc0f900ed314e1be837f1883047431782c2986f0e0430182a085770aec84882bb006e30dc61cc54b048130de61c86e90dee1a1462b82bb04ea30dc37886e922b6314c62086cd24af09fc61ec6b5158d3026077829e84eb0df41c0925684e709d41398bdd8a4a004c12042bb97ba0aec1be81fd040a31049318c3d05d230240ed81bd12d625b41a891150c9a25f261ecbdd1882498c61c8c3d03fa08141bf92651812076c0de896912da0c4c4a5526597ba498c61c8c3d05761ba437b803920521a141be911524ca04f44755263850609f4931526586fe311654a831514ed30e615d82e705b20b946208c57187230249308bdd188a06f430b810305760b143ff87490f0e0ac4206833524c7314c8f68c36a4c30e0407a829ea3db0df41c091eca4bf189415e525d8a92434a92dc3350b223f7292cc3cf0735495e0478272a4a70f2c2a7803f06f1493e1e1854f21d1493630e810908a50b1e0b9812a857727d49238c39249e0b1c62b924d18120aec9298617055e49563c388250c71494e92382cf1871493662b837d06fe45fc01c924d187209141648545187a4946922832ca49f14cc11f524b8c2e18e25dbc0f9053d0aee1be837f01fa040c15d8c38917f22fc189831711e522fe45f831513dd0b1e163820b03fa493c861854b181209140198bb72496494461e524b841607f41bf924aa49f493c16386e90dee4934929868306fe0cac10581fd0a8a463c0c95253858e4934604924f04161ba40fe86f7187a1a142a282450066))) (q (q (ReplayFast.packedGroup 6 0x24bc2508ca4833733dc0a4819aa59313f45d150d789fa2e8c27d89cb09962ea2689c4fb03fe081c27e81e117522e8c26589ca9853318461e84fd0a022f6c6188c29215e100c60f4cf981ea01fa648c0371871318661e8c6122b62f6a630cc6105d24974636d0d717dd318637386ef0d9e495a61ecc3d255e3184636840d183531860628c6d0a6a30f496d84fd0a0232442328cf91a264b246308d2919be08e4140859107261da440587bb050e0fd41f980190a5642f466b83c708ea418412b8c468b5716ac2b752c9881a31b2689c40d08ca337c30a846919dd33e62068ce0999f15442a78d1a992310342078ce298db0314636853919d531b60628c3d18624b2468992db18da333c67c84fd0a020fcc2c6852519d600ac948839304721d9430e921119214b2601c8ccf19ee33ac23386110a4e14e40158d3122820b141224cf989fe14042a8854f25e5333e1df8ccf19f20f1c68f410982120ac2584cb09073530b661687b0a57f03e4220456b8ad61d9261ed2c925ca4afc97a840d0dde1b9c37a90c319de40ac34286cd187a32f2125c551007a097c12552f59a0a100467552f399f214a462a52bfa5ca4b2404f86ef0dce07fc10386f525e6334c01c903b205634c465a868505a60a3416f8345257d43a61e890e8a5e70a0c2038cc0a5e314e429b90c319dd4b9697292c8a5df166c13c52e58072411296bc0f908794b3e11387070716424c58b52c99836100460f52bd83b613ba946c4ff0a0215442a78c0b0a5230728edc9b309962dda84ad095082d34be28e85191a5d4416060822523b6038a694c4ff0a0215442a78d23988e14a466b4d1b89fe1404627852919e5343e023807a9a0713fc2808c590a5233ea67bc4ff09fa4af2673c0390479323e01d84ff0a0214a41db8c5107b200f45e840db81b61c8a616c71d0add0b8e312811105c60b025ffc3cd1a312f4e00a9104818b339c0628bff08024b3a062c0c51a3524be27e8501215d03166738c8f125e13ec27e850125ae4b24691846908c630b4687802d02e204145e992ef036e42bc681928d018a34a4078843d07b233dc969874925ca04b2969d0370ed6114c228851b07c60e9a946d2c91a4624bc6478469185a05c45e98ce708c64a3496952efa592348c6738c8f25a64ba627d84fd0d9213ba964d2e925914bb61828908a5d3430c64752c989fa131423684ff191e188c230801b125e30b40b88bd3005e05ac88bc0f100e9416e0208553075534b630a89bb20b5323e4978c8f17a64ba46738c8f17a6009c9648d0308022ffc1fe8d231a5a14fc27d84fd08ca076468d8d0f09de4b5c30a86ab07361ecc3f08632991f339c9648d0308022ffc1fe8d2301e24b2c67392c91a06140427d840117fe03c421e83bf1a5a14fc27f84fd185a11bc88b802d21660e6c64787b30fc24b32974cd1b02e230b2971c11f08dd4b3630b853f059e18e2497d2cd1a0624bc1ff8ce6a5c3149413c493d809242f2497cce71a364ba469492cd1a0624f4497820d03fe4b840c9928d08c60ff4691528d8a8e343c23684750d9233dc024928d21794b869708bff1a524b8c49e52e9a5c22ffc694893d25c64ba2975c7210f654ba66968ce70a7e4b845ff8d2909fe13f461692e508de0e648598c8f1a36040c50292d7a5ae0f0467b52e78a464a32972c2c524b94b8e0a2925ca5c34b34681840119cd066e293819aa5bf14bc23052dd88d21b3296dc4fd0a02026c2d283faa5b3189416052d789fe14041df83cf076e01245e9493da5b24abc68192d719ce10045ff893d0ca6497249ec4fd25b60f8c49e52db8a0224ca96ccd29018b339c96483ff1a05030e06180c506ed4b5e37386f50a021a0c96b83e312654b5e27e86e70dea1a0c49e48b589fa140445a83e311614b562a590d2a41f13fc27e92ba999f13fc27e8501076a0edc295801907f532c686186ca98d719643674b03825626ee89b863a925f339c28084ff137624bc27e893507c64b2468149bb98d608340ff920f18d626ec6738cb10dce13ec37a84fd09de4b4c3648d2d0d0a333c1698b02a5a74b2468183ff1a512c0e10684ff03fe06540a28b02a3f7031c8fd49bb841a07fc63589bb03292e4e27d85010879270601990ea9377348c27f84fd027e05145c989bb138234b432589bf09962e424e0c6ef0dce18c496949bb937613fc27e89c0a5a74ac43654b938dce13ec27f86f50d162e524e0cb93099627024ddc4ff09fa132426b89baa5a3434409352cf9a064b369648ce698d731ac67392c91a060ffc3038d28a597076405c52c989fa140485792af17fe10346944c6b89f614042208c6b041a13ec0ff8501087601cc963d02b032546168c2838aa2bb1c0c8ae92b7a2d617ca635c4ff11c6140427f892f09fa24d496392b707c62ffc6948d03050241246355185a30a1e9a95bc50109fe24bc27e8935255e4ada963c50109fe24bc27e8935215e4ade1f18d02a1af435c86192b6a58b03e403a52b7a1ae2ffc60392b1256e2faa961c4ff09fa184430a8bf7257b044c23052b7858a4aac29c92bd05be2f9c5f192b70c2e493c31c92c18fc2204286bcbff255614e437386f517b600b41cd87b30f621f8438e90d7180e1a0c92792b717ce4b0414682d717d54b0693c82d917c5435e5ff90d70ca6151c11f50d797b600b4955853907361ec438e924f256e) (ReplayFast.packedGroup 6 0x83427d84ff03fe13f42b48ce1195e047c5d18bc707be064c0b88923124a249c23a8ff319be192c231892d0992338a625c54b18870b9c11f4bdf805e2f7a61dc54b05ce09125efc047222d228662781bf078e13fc27e856917be312c623853911420e648598c3b18860e6c3d987e1021e49e462c846307fa3142450c8a11899315627d8501257e211461448a1837e11d462385390ad22f7c62583c7108a22843d7839b188700b40874c3f888230a62f3856e97bf4abc62a892f17be10346234bb98206185c82392789747152c4e0493d804a4a120dfc1bf0a7231220dfc93d177215a4087802509fe1404624838d07a220743db8751196214a461f8c291746152c2318d1b18a205c40df4ba3987e30a4624838d127a2ee440e87b30fc22e8c6814c3f98920e3449e8bb9103a1ecc3f08569021e333c61f8c4324f2340a621cc49127a2ee41e88569021e310c68d8171140a0b144fa4ccf999e0b844fa4ccf888e15a4971810e996331241c6893d177220743d987e10ad2043c08f8cb11a0611bc5d1c569021e13fc27e8399216649e461f41bf9886281409382c5037e434c5d14cb18c6231241c6893d177220743db875107a215a40878c43004a047c10684fb09fe07fc27e8d1b03260f7c0b88923124e249435eca05024e3fcc32586bd1259312627f85011a45310e0828103188630a43178c3e972703e45c94c4389fe13f407e810508c230a2169c3d905a524f649e8523138300cc120493d8ad224f46248047188630fc9078cb118522f9c08780331382340c16a8cd70c2a041429c802d228218e41df882b00f61d3c83842c7820a0b1a621c93d1892011c10686f50556310c1828258988724f46249103195e32fc68182cf197e340c29b8c42997f0b9c9244c439892185c92a8c42983f00bc0778078908b15a42a685510a9e307c5dc893d108a043a658c93d196121162a8854f183e2ee442282c50a9a463c92485271a060b541678be71a2630fa60fc845058a153c2a8854d0ad2307c1308be7021e333c85e8cf119060b2c65f4ccf821e047c27f84fd0022006c12285270a96332e230846e983f2114162854f0aa2153460f8c3f1996312485e8011195e0b3c81c8d029997333c1e985690a0213fc2948057041a07fc087811f02e2064c1ef88c4983f333c1e98057108a0b142a785510a9a083437384ff03fe1bd42808569183e2f9c0cc868b02f2332c4958d030c4a34a429483de9a53083437a8c49060e42f400d82be983f333c02b820d0dce07fc37a8569195e047c0b88193183e1a0c4684c1f999e015c0ff820d195e047c0c985510a9e05c442282c50c4a307c96a811f03fe081c5d181db037a229260fc5510a9e2114162854d09fe140460f8d13989233de17a82bf0036328a678d0bd1946312261fc4ff0a0230fa665c8450ad20b5408748458a9e15444228d1a98870bb417a8c8302060aba422c54f0aa215a44228d031a52310c0874cb19892011c6514caf8ad2043a621c5130a360f348a148458a9e1544289851b0a9a13fc27e884518520e6485984670c464a346948461005a0f3407e801b0736281485e87af02e231245e48c830f0e310a630c72b0e95310e95c9102908b21142898d29079a310c234928d020a00b41cd87b70ea204b40db82e709f613f4146864b09dd310e223856908da30c608f810e908b15a408785510a9e2f9c68d86f50ad21b9c345820d09fe07fc27e8501023e05cc0ca8845186204140818c29216630fe6418529187530c610681ff023e06542a785511a362f9c0b986f50ad21b9c34584fb128213fc49b848f0a2628146944c2989fe1404626852919e12ee627f8501179214a45dc4c1f8a52310a5f3c4ff0a0232842948c3e97c30d1413c4ba389fe14049594b8b803202ea5b5c7890e512c8e047827691434b4c426d0371a550b4e27f85012551076627d85010c0e2132087c2d31922043c16981d922b630c20ecc5a9021e140416984fd215e307c37386f50d060762426c0f508811ae661192bb181d07666188c350dde1b9c27e8501182e1b3435a8b8b07c62e8a087c2d3006e043c06286e709f6081c37a84fd08ca076435c92af0a9249749749211058a0b9427780bb25e21a1487d86ab0032023c88a8cd5198a317466086150c7a0e4c11c8593104a1d942a6854f217a32fa35cc10f05a6076437786e709f613f496e84ee89430f1c1e18ce085a7043c61e8bdb205603146368c030a6a11945fb839317ce0b4c5ef82370aa209742348c0725862fbc927880d0eca066c2c78be125b62fca169cbe708ca2fdc26280c50dce13ec27f86f50a0214a45f890c30d0a0b4c5f78bfb255611d45b58b9514760f7c13080f91142089483d42d3a186301c96180c50a0213fc2948bf118da300c29a854f08ca2fdc1c984ff17de2fec95584750ade213440690370ed634bc3b2419b847214d4940410f8dde1b9c6308c29196230a4630810f007240ec0cd8d311a4e1ae466a419b83361acc35b8cd28337349435a8cca821f30a401c8c61187a1b9c37a903b20561a140cd8bfd1a4a2b1c169908f0a4a043c633827f19950b4e657820d0dea0c1c6288b2305de323408882df238e48420cdc6e70dea00e481d902b0d0a344c86b92c9033633dc2508cc505a6345a250c4a125ca24bc66052e585a624bc68342d385a605241464cf79952)) (q (ReplayFast.packedGroup 6 0x46568ca83aca6b304f487f4077805e01da7f0c3c51fc14d5e237847108ae13ba567c491159d042630b8108a37b1bb437291bc9ef73dec7c383c31ee54d561aa8b24a6a73e34719840d1eed4d462708916a69f0d444c9534d8aba0ef29a5c4011d694d2600d83bca68f089c10d822111594d169a283cd07a6366a9a2cf99079e369a9a1cfa91f2a0f446d153419a3229c2910c55d076929c65389220a67f246410a89a2873318941cc49bf891e26fa99ec65511414cee046808b04252e6615682f0947729242478a3a96f72e642478b7a971700445c54399873211ba99cc3d11a8d01fe01b807e906313544185337a426274a99ac24902ad4cce1a589d2a6631b94379926ea65b0e7c996850aa65f15542c2532da32a474a995c31b05194ca6270845c97ab2f541b95327a64e259c1a78a5aa64f0d841a5896aa64b0c14181816504ad4c8e0d8827688b3116424453218402414298fc653246d053601a814ca63b16542e1531b83560acc1a253198dda1b9498a86cca62f15542c1476386720d740cf8762a62b16542e2531392f20da456251ad9f4e46b47cd531186de25b283ccf8920f23dca987c14505194c368ca84148c5f1224242816707710e661cc862f0a611a5634a81a5094d2ac655f848f15614c2e22c90de9d5f3b147578deea613116482c4387844e0d841c3530782be480a982c40f1c991f267f987c920714c0e1b48976a60302ac1b5812309aa072a8d3c4e5234d4bfe053896ea5fb0acc83252fb82d20c2297cc6e50de61a0a891d12307594bde2488a3aa5eb0f1c1e68e48a5e707dc25f52b9a5722e9258bc4d706d22c5a978c2b321f50e1e26a8386a5d31c1c1c34fb78e06142a179c78f05e529e64b4836914f136f67db8dbca5cb0f446b84e2d892a2d0236fcf711c6a38a41ff8e2c8d5b1ab436f52d5820a114a969c169060d3f8e24a865e9fbf376c7eb83c51fc530ce7fa8e6f08023f5a403c21906d2201a3f4cffd1cce10347e647a38fd21e8a0f4c1cd1ba6079e6e083c11b7107360e68fbb07923f3a0e6c3c5079e3f7a0bdc12302f5072e0e581e70399060637686e5186505f60c081e902f946068c089dca5932e944a284911731280e4678a17062a280a961c83706110d260d98348a57f014c12b476f8aa2092c3b785729b7b37446de8db29b87370c6ee83c31b754ae624a8b7aa567004c00c807aa487087c24a9242a557011c0228308a4d70044935529994ee0c3454a528d86362752942c8eb157e12445585281880e105a92dc227248511ee1cf847aa4ab04340a6524f89da02e2924c3cb07a23eea58bcb1721261eb2921c70722fa1eb2916c4e90881484608b8460a403277c45e849113b547661ed80491fb947261ee807ca38f125446e4a878ff6200c2f5435786ae0d8c1a58a8686af29ec1ab8a969c7b38f41ff8e38a35b10047225157811e02da2b8c57102593fe67ed8ff9080239ca5b5c02707a200f41258b6b00cd450e11581daa28327842dc8a4ea22f00b487cc6172031435e02483b8a1a71e1c15850bd949e0d9c50b50b38c2e040c15850a794360dc44a942af82060aba83dc9e512960da44ea507184ae006413b4ca38a4e148c17a8ca300360b0a405c281101532ce29d8cb2a0ab12548ab4745843a1d12419c2cf106532be2aa8cae8c3314e430c4bb9859e2ee2346c37d0d19411e2a892989a2300a468841f586f607d281dc27f24b540e606392009fe706948ec4d2b850234aa628c2e518a13e8e1b2919c992f097c64b433986ba0ce27cbc21923593e4e11890a2903b0e3440e47ad8e0e1eb2697c033205134ae041859104d134a629f92589a4712ac1fc4d198ce243e2689c5550aae1bea681c55b2485333e2718cce99e30eb48ca8418999f115c0d684be996301441db4caf8b2a15042984c558aba0ee2026c04d0425314686182430a8a4942627c629058131361ca85650179214610c8223043e21425e8cbd108120ffc7d14bd19f2e100c7c94bb18b9e03043d487a70e861f3c40191c901c50dd63838374975f03042e78418975b026425983f8924b023c13c48a18dca1bb436548438e121a0a38fc6530d11071e10d81c68d7b089491646238f56423230dcd0725b631ba157c617055d18661e19150818715a4061810e89e311d492644a58c4611821d2c8450add030e0618c4d037e128429c802d07361ec438e8c548187047c06183a5098a11b427f84fd0c46118400a84a5179e05bc61d8cac894b13f431184ff08c200540b9817118762efa1d2c0c3074a118c68c817117a10e9606181bf073a15a41ef8c4d094214e4016839b0f621c743d7876b206e13ec27f84a502e22f3423a8105074a2da2252cbcf02de312c65643a5844221142788171092215bc5e68bad074e114c2e787030c32186c36f90a68187047c0ff820d032606fc1ce856907be31342508539005a0e6c3db87330ea21ebc45086e709f613fc37a84fd0a02248c4928921124e210c62786bd018603f408281031a12321c7f986250d16194c62d40c3874a0e3c278812701860ddc10d81a107d212945d88bcf1a12019423c80a10e3d1296278847708ea2ebc82a84a48d7b047c0ff820d032613ec49384fd124a13fc491802d07361edc3a8863108c6188c2308d1901fa1af2627c11f09fe13f426284cb08da049c31180fd08c131360df84a1073a) (ReplayFast.packedGroup 6 0xa843068ce4854b0aec12d825d178a34bc672427b85760df41bf8c41054a30048bf8cdd04f633b460c8393020a00a416a8c8d178a4ad46748c671975323611b803d02de4632633c37d06fe3104600917f19ba33b46598c1884eb0df4876827519b2101c5f6485b843e088c42d4bff8c9a501a5fec039205124be671892f018a2ffc671892f021e00b406288450a720e341cd87af17fa0e146938d0b191a33fc96d92af18ce066c6924bfd99c613f42808bfd01020fd467f8c8d88020ffca0c4bfd99c624bc087802d191a0e3411b8377191e010467a492f99c6508c67f892f17fa4abc2068d24a847338c848840117f95086095941f98c201a2a0ec4fb0a0203c4220444389f6140407883dd0885506e07c82a288871834221541997fa07646924c8d820a040c6464d0b8c2e1854646cc8d241e342aa0bc2310329505633284848c83193c3208530a8270e042f186faa82315641da540f82be50361148192a8170b841a244c18d3e14c41f684c0a80306cc35383449cc319947304547872e151ca0054098652065aa03c709280b0ca434344c38406130a8e6c1b323991a7e34f86a30a6119a62ab86690a61500e1489094a803166429853ff8eda209a9fec5f90df54fee16a9276a7f31c3c9eb53f78e224f5a9fac09120dd4fce04880b6893334ac14382a2889f1854227407b806601ea0d1c7d30931044e089801e810f1ddc043826b03460dda9f8c02300cd43a62a890e8a7df1c4458c45bb8d6a14ec2dd4785818e1e12974c22725d14fb6019804700f14fae1bf86670df5330e04d8cc28acb014c2b253e98af615dc2984f0d9e1a3c441e58d72a7cf393472b83c31ccd4bfe05492fe8acb15941dc51a58cda122a764c95500ba22ba313cec91d6a0ff475f46218c56189c37d461f8c42187c37d501586ce4052656c223234932ae6568cab042545f6383822722f94f9633186610a611d16111831515e61d129f1c23f209e152c9eb53e18b3624929efc70f2266198431f8684a463088c91853dd865216229edc66702d24afc2448309064a20da9ecc327236d4f5e3328682a7ab15fc95053d384460174918d23101c547e610e91f88eb31d649ba53d18af24f4232fc7030cbd4f462be80bca79f1c2436553cd8c7e210a9e5c66509154f2629f87ff0c2e26ea910c3b52442478e2b086fa9fc33f447f08dd482771c442884131827604c41c080d3042606a48f151f7a3ee0c22252c471094a11b23c2c5d323fa1e14147419182ba06429e3d3c715be0d9c57a53c786be0db45a151b1a36203929e2c13f03bd4f0e2e7812ea513148c9444be594b62f9453453c1809201e29dfc5a107e54ef627686d2a58705a468c9059212a4b0a9ddc6590da54ee63258842a37f15ec2bb80bc8f0b1f3c3c2438581860312097c705237e0e12094c12f000604a29dbc5410a56165c85d85828bd70f8c2e786fd0b66133434885eb10421e7c3e784a9276b07bc20b53b3820a040c79f53b1883a4122483c31f0626241a9d7c7030dfe2d729d6c56d0bdd4d76117813d2466076a92cc02524b132ce0148cb2a61708749ae44598cd21162871c2df21c520a61188828a3a7174c8e94d29804e34a28d3c69b234d4b4e334930aa57f19c496950958aca4afa27cc4f921294eae7198e2b078638a29d4c5e50bb20a8295bd2b71f6d315662a8a26a70305142384a3b9476289a62acb1f06262d02210c42118a917de2fb9380a74f11fc23053a5866a4a7a9d1c18704254e861d88d18a73f05fc9cec7590705157e023855e897f080425f513f8a7e00b489f863ca63317fc98c537ba6f6289a9cdc13d21ba450a5a6c491169945b6381916d0be14e6697b88d0a6cb4d949ba53978566447a543c703150e0eb22aac555272b15142c2539395120dd454f538d941e0dd45114d359a96097469a4eef828a065a6b6ceef1bb609746b64eef84c2096c77753178a8a4c5a98cd38d03024c62594cd911daa097c7b44997932e2ca29a1d34526854e4650789d706ca25528cdd36523354e3e031817ea633196498c4d419a820f0c6a54fe587a20f147f2538d8a924c529b2d17b26c94e2e4cc8a92a713009c87c455f8abe095a9c3c02720312dae12f8b6aa70b185430b8d86a707002450253818aaa15042c2537f93be442c4ea537d9db23e1c12f8d94a6f7292424a88d0a6f319344214fcd8a6a14f47e653778dca1bcc9b65361805a4062594cb29134529f653e899f15120d64592533fa6c24cfa9b4c6ed0dca1b4295bc703256d4d1e3c191fa96532ca41ac8a9094fb4d1c1b2834f14f94d1e4b7834d1325311662288eaa2e71c0c8b9533fa68e4cfa4ccd36912f20d344cc51738b6e45ca0e3c1a10996071a9bac70507154dce8b585eea2fb45f48465371878a39629b3c70322e5424e11387070a16424c8c84997a6ce265c1a689769d3305c474c536f8c9a1a129b6c64d0d0d4dae475849515454da61b2834f15054d9e1b2834f15014c8e88f932321f54d9638285f0a6c70d941a788daa6c34d1c10f8219116d047608e846e894f1a440d084d1094d2cde90184ee93372cdc1a8836913352cde4e5834f166d42962ce841d07e5392e27086ca903f0894852411b9c96046c40f840f08163f12852c0a709aa42929afc14903c51f2626287c8902b1d4440a535d843e0854432535b844e142a1c3c707070d)))) (q (q (q (ReplayFast.packedGroup 6 0x26413a8c81002603e48b843af883632c211bd2b30075028e2a8854f1da2068c79d403b881a028c6c180ff1e820f4c01d8ed104be101c79e840f1e86112c77a828113ad028e206840f1e86101c79e80f901460fd426d843c8147103407c84071e7a103c7a180ff00763b442258ef50106154411b841308363cec02083af100a1dcc203840d1e7a103c7a184b304023cfc01d8ed11e7601041c780ff08963bd42c880830aa208dc29a87bb0ed23d0424383c708ea2d9c44b844d014613da1d7c38f0956348c29784651d1e00a41d787df0ee61f0400780fd08c211cc7a083c7093605ac03e43af871e40dc1bb83af01fa11cc2304805881a00ec76884071e7a106c79d8041083e104c07c840f1e8603fc2258ef5010608dc03e838f04ea320482e8e8f00524ecc27b87bb0ee720141e38f40889714d42d2904924ca348c2098f3b02023cfc143844b1b063d041e3812717463d22225ccb70ee6092a01dc40d080e3cf40d18f3b048e103c7a1851f01fe09d4640803b0a5644045d683f70a1a183c209841f088a036407d80f904263fec6c183cb007e32dc22587c10efa1ccc49193f104a6098417d8f28807703fc20684071e7a068c79d824700761df42258d8316c303e49f6444b8f7e153c1c78535081e10347a184071e7a008c01f8cb724a6104c3c2904907ea3bd425582390106202c79f844b0e3500ee1238407081a3cf4491825704aa46d401d801b1b061e645b081011de92d8620684071e7a068c79d80ff196e1eec01183cb0a9e0e3c29a840f1e8608e4041859109ee1da43088b6118c6123468c8460891b3cfc246844b089a2d9a631c611072e12ac1f68f3f0a6218542a58f4896c30fd42558f3f091a112c5b04799880e103479e84130f0a41243cc4923881a0a1c14887999a563bd207fc40d1e8a03fc768855b0ecf18349ca4735880e103479e80190136095c77a82871a55147e2d084b107f1068e20d856481ff10342038f3d01fe107c63280ed087d03fe206851f1d1e103c7a184071e7a248c79d85530082331c20980ff1dea169404d8cc31a46127c9d98f3f1e8211d463183ae8203026c2d2827681ff10347a2860d081a101c79e8cc7083a091c132829b0826248c79d80410aa603fc3be87bf020103fe206840f1e86147c747802912463cec66384130106101c79e841d048e099414d81a30502329c695828901fd068e0208553071e08dc27b87bb02030eaca0d81011b0503fe20e93b30956506c9d980fd082601042a982751902360c07f84450a0614347a0862102e20f2423083ab08e6068c3de40ff9b06104c02085530052036407f80ad0e6a40dc1d5810187923d0207fc0ff020231ec63f81b9037a1d9c3cc8f4121120f2454e4cc7881a248c79d80410aa60e3c11b851f1d1e00a463d84071e7a412477a8281010616447a08c65087e036407c8d8302e20f2403287290e5a1ddc81b808706ee1cdc69583ab01fe02b4144828b037213e2632c40d0c1a3d12491c40d1e8a09d4640840f1e86101c79e841b1fba006402883f50966084c28792668fab025420f83f48a3f103428f8f448c6712c49df45ab8c1a162228fc40d04ea32042078f43080e3cf428f8d83006218cc81285250b5518ce20684071e7a09d4640840f1e8614ac2d5cbad01f21834222850f22e1147e206840f1e8611942038f3d0a8a147c79d841b0ab20ed431786650b01147e207840d1e8611942a28f3f1e820e7423a83c900723d041228243028a3ca40bc8923282a24aa093c4750a9e0e3c30a8127001a00241bc87bd206e1eec3f0880d0ed216ac31944538022004c93f83b8824f18542a7853b08ea114c3ea876b0e3a209466640a182e204141c98029007e0f2423a8c650a3e146c1bc87c10ea21ccc007812701420192632c171020a00a401f847508a631943ed4c898c1a1112632c7510e66049c053806498a7150c7a44c258cce4f62600c22306ca02948d84bf9a332037a535c2b3225d083e13a8a6b1912083c6128bf9013e33a468e91ed18ca0df40fe8205198e076c13e81bd066a25aa535c20f1802314c237420f99d234749588bf919d234748f68c65198e09f48bf8c89066a0aec105837d041e07f4102837f05ca29aa5fccce91a3a456c5fc4ce9a4c233a2535ca6b05de32aa674c40d17f12a1654287fe99cb14b4293858699c718a41614cdd8a4e170266cc0ab09d532ee2388d2308dd204629b87d30eda204441385750a364fea64dc29704ad07ae24183bc822708ac0ef40e58062044a06fc0df03d60392647c1fd0416064a646c201068931f638081a109a213aa633c0c12389314626383e318a1317e335830706120adc1984c51875a20f42544c1985023c0a5f6cfb505023c2a5e2c6670d152bce0be821f15e52ede29e85390a7e400a5d5c54113ce17024fcc945063e2d6a4f4d21f158616e45d549e78a5614942c1498ba0b2405a4a8cd19212a4afa182c3810e26176c37d42a58cce0c1213dc88903b509d613d8c7d057609d464d82ef06fa0dfc15289f913f632344e8427587020a7c07a827b18fa314460c8cbb13ce07f41028bed03b606f44a8833518be47b413a8ce892a30aec1be837f12a209244c5427b84f6491c64d49e78702279c5db8bc493cf0aec1be838113d2319c4f349e985760e04150860d19ca097c4f489cd191b0d3465d4c6784be) (ReplayFast.packedGroup 6 0xec20682751902103c7a184071e7a015c0068f3f09561f5408b83df08360fd41f980990a5e4e9c109400d80aa015c01d83df081a00347a48393088e008c02a8f4500760efc2078f43080e3cf4932841b1e823bd4033823901063b4412f803d01420ddc9d984691d1d0286394806902e2430c747400d8726111c20680551e8a14d401d83bf080e3cf430a800d1e76499420d8ef500ce3b442a8825f0336410a033c98b0a51003630a840d00aa3d14006803f0a9e0e4c0118535080e103479e849f19863bd411c80830b221da43a387bb0e361124929400d881a01547a2803f0a9e18541c980230a6a00ec1df8c7b18fe101c79e80a108f2003465b841320923bd411c80830b22066c40587470e521e1414491fd0e36097c3e8810701b6019a006c615072614d43de87bf0fc21f5c22a800d0e8e16bc0ea40a19a2a494a02ac03b077e10342078f43080e3cf41ee83d71b063d0479d803f00aa169404d90491986348c209849f1e7e11d41d487bd0fae113c206803b07ba360c7a083d71e76101c79e840f1e8601542d2809b1a463cfc0508e8f21863d2202ac40d081e3d0c2038f3d1dea183402a80d901fe053c25590a50faa0a6c153414f881a00ec1eb8f3b1dea03fc768855300aa036430683dd1b0600fc7a083bf1e7e11d41bc810b8f821dfc24c40ff881a1834041823900760f5c79d838f07ba360c01f80231e82014c13a8c81081e3d0c2038f3d02161df43df87d90e3603f40a782990372127c25584b11e7e03fc23a844e8373156c30683d71e760f746c1803f1e820efc0dc9155031600641fa83f9082614bc4f383a9279611d42308f3e8373320413a860d029e0a642ad83d7049e34642a285830372004c81441b9872e147c1fc801f20a614bc01c8cca829f156c87a82570032013c025851f042612cc5d690a513ce4fac34082a48217015406c860d089501562c88083050208e4206803b07ae3cec1c783dd1b0600fc0118f41077e31ec2078f43080e3cf40a787290e5a1ddc81b808706ee1cdc6958ca701fa02b41438333036e042c76887990ab643d402a83a91a324c9423a866b07de3cfa085d05b20c20a2414591fd08ee11d427c87cb0372042a02ac053081a09d4640840f1e86101c79e855b209a1cd402a8256829f103401d83d71e760f746c1803f00463d041df806502f205c47948e8f0147151412140558096084c25981b480a710342038f3d01f6103c7a1850f029e015476880531e76011c6c180a30882107400c851f00760f7c07f844d075e1ad4797444d829e103402a8ed1008e014c07d8f3b1b06028c3bb844b92460a9a1f7c4ab08c10ebe20684071e7a103c7a1814f0032147c02a8ed100a63cec0238d83014603ec2878441083a03fc29d8631002209d464088250a8a448412290bb058a0bac31a861508ca3cfa07fc27519023d2462990532241015620680fb081e3d0c287803b077e101c79e80551e760f641eb841b1b063d047a28441004614d42f380fe80ab091c0a78019081a03ec2078f430a1e07ec0fc803b077e101c79e839d00aa0f747a08f45046e10a4154423788820fd42f384ab046e3cfa0a7c40d0076053c6c183d91e760ebc768804107ba3d142a7853501f60efc1f78413075640dc40692831e52063c019807487df10341d78ed10076053c6c183dd1e8a0f6479d8f4101f6103c7a1850f077e09d464084071e7a11042f385ff0c1e08dc79f84ab0c420fd42328013003a3a3c03a846308c205ac0c78f4908e63ca412e8811093508de2a7853508ea08dc83043af881a03ec01d82751902103c7a184071e7a0ebc15382570852183c295910109620fca1d7c40d029e360c01d83d91e760f747a2854f0a6a0e3c7a080fb081e3d0c28783bf080e3cf4143829112463bd43be877910161d3c3df871d0c220ebc2098c3e875f153c1d59031074e002423984751e7e12ac23284611d1e005423180751e9205ac0c7812b05aa3ca20a7c14f01f60aa20bac25b24d1053e011805700760efc20682751902103c7a184071e7a179c30685ff0852183c7a2853501463cec7a080ff1da214a48aa867120b21bec25593be81ff154401e825f0ae6203440987890e62325c03482ed02d605e40b88f291d1e0b9419540a38c1a00ec02b839d07bd00ee206840f1e86101c79e80ff0a6a028c7a0814f0a1e05d479d83c701f610f422284130bce00ec6c18cb7046f40dc406856e807710342078f43029e03ec07f8f41080e3cf401d81751e760f1c04d8ef5050208dc11481a3a5fe21f20bac50f083603ec21e414f881a101c79e803b012a026400c82751902103c7a18213029e3cec20d8421075e0ee4241852b07e612c437d850d0c1e10ea0a7c40d03463b442258d83080e3cf401d8099012a09d46408213029e3d0404d8ef501fe31ec1c7825f007a008c2c88281047214d441a8c6902ea20343bb9037010e34ac65b8289051613e20d1c40d01fe112c6c184071e7a00ec04c809504ea320410980130346098479491292095068e206844b1b06101c79e8f4101fe0f4c05185350346203c3bc41a3881a03fc2038f3d0076026c77a8f410896360c0d18f3b007e0e3c12383d30046026404a82751902084c05185910472007400c80810a6a1e644918735196e2874129852d0f821eec1f7816908c2003c2468768889710342038f3d0076)) (q (ReplayFast.packedGroup 6 0x34a1ccc52d0731201624788049cb71bac18442f385e61e92695c00d1c31349e0f08f8502353496263916c851f4644854828e9a47199c9dc4d1d8e26421268ac1ad09c60772685c229278933fe325868899eb1c0c2e79163245533b6060923099d3173c9b24b4d8ada2d324fec2230e0a27f266cc22326e93336329832a9997030490347dd863e4f4a0bec12300ba05f23cdc4d523bd1d8e34d87ee8dbb177c14d460b93161a24333832a8a0f005c8df860a8673085419c84d70f361d8c3fe81730a0d11ee1cf87c70fba106436e847a998f13b4653c6d322b64d7a646c01701de4d7263fc617254618e263ec0170c961bac9e888428b470d141a085a3164531ee11385cf169931a614882a098cb00b408292d10735318e5788c5386ea2b7a61fc7072461306627784a497d3135c1ba4bd1802e1a8435293e88c3b4e146c7861d1b9d224610d8219042e22425d8c0d517611afe26b86be9763033c14f4b4d8e0a46122e0c5410b812a1e5438d9b07963e62543c3c50786369a4fecbb126e927ee29f839a93171c3c93749238e1245d244bc7cf207121f6384936e8a13474c8b4850890db0f4478b45078dfe141a367c6eb0d9d20d60d084cf06ca3362414cff91cc63f1c2038e5490272f447d38f9b07fa3eba408c21f26e9071e09181c6901f13b407a81e290170c7414648058ba64cb22fac7cf0f3e0f8c9da85f481bb1cec06e47df861e4cd23edc36918f91f6611481db0faf08040ca47d188d21a223e0c43b088a033c21247bf8e0248c23dec5cf150d1eee06091868f330f8c4fe44eb814a13aa3bfc2070df51df630382a88ef70cd4158877b21b51de60d583408ee73e7c1e18fa88ed33fb43b48fbf080e39323b4c3ff081a396a39cc2b306060c043758c8c8e6f380c1418ede8e6b14fc947472d8dd61b8434346d58e124db2362d0c303c5196e37586cc8c7f17448b945af844a03822cbc5cf0b6e45b22b9c2fd04b1154e2e793668a3f057c243450f8e1a20a227cc20103f2077a27bc0d50da91266114813d03bd0a9615982a4891b4b6441b811920a1120e3338303226a4c92240c57f27f111e62d9916c88ef08a490b445b864a4bf2228cb43092a247a227c6c70d861bea226c6510d11112e277811a889310b486b43f18436132c89143ef89ae086c85b43b38ac2199493143af86360c444fd43a98b2a165c37d43a786ca21b21cbc6c50d8e11c21cac66724710de6292865a8517246c5a68b5485131bcc372868a848718fc3248530826308a40988194846f116c23741d5a73229220dcc5610cca0ef20cec4ef095611ba0bac39507664c2429840c9819e03241fb414f82d20ef2090c33517d209aa085c83720c9041e0af8665091103fe10d84cb0759036e2db84d522d902b60ae818a81434534094405580aa0284437806310a90286030805f117901564eb887d00ba237a029c67125f501067c78c191c6d00ee17382e120c9003e01e8174801b00ec1df840d080e3cf402a8f45001a360c1ec8f411e76153c0078f3f08ea01040298379074e002420983f3093e02843ed8450814300ec1df840d001a360c1ec8f3b00aa3d142a78f41001e3cfc23a8053074e036c3bf879880a7103406d8ed10142014c13a8c81080e3cf405680950426004c0068d83210e1f043bf80f9124601d40ae825281b70284029840d04ea32042038f3d015a02541098013007600346c183d91e763d040078f3f08ea0efc07f40ad80820284206803b001a360c1ec8f3b1e82003c79f847500aa3d142a78053077e09d464084071e7a0fdc209841f074e084c81b880d01b63b4401980ac81b700ec1df840d001a360c1ec8f3b00aa3d142a78f41001e3cfc23a84071e7a01041fb8413074e1f043bf842b0852112a020c40d00760efc0068d831e8201547a283d91e76003c79f84750a9e101c79e852b0b4a3bd4020849f01b63b448da82871a561df43df87d906f2002422840db880e103479e804107e20fb401d83bf001a360c7a080551e8a0f6479d840f1e8603e426d82368083101c2068f3d0a5609d4029800d1b063204050908700760f6479d8f41001e3cfc23a83bf0faa084c02083f50026036c76880ffa0c240d405640dba206057496240ad881a09d4029800d1b063204050908700aa3d1401d83d91e76153c29a83bf25063ca407c818700e9010620684071e7a169477a800d1b0600ec1ec8f3b1e82003c79f847500aa3d142a783bf00810286206803b077e00346c18f4100aa3d141ec8f3b001e3cfc23a854f081e3d0c2038f3d0966026466183f51dea010620984290856042c1d3400f881a01547a2803b001a360c1ec8f3b0a9e0e3c7a0853500a60efc63d82751902103c7a184071e7a12ac66187d51dea045c11c8281010602840ce820101322eb41fa852f082611942308e8f08e6346401483a722221f043de90371da21dfc39c87d3101a01046958497093615bc00782890e0604840b680ac814310342038f3d081e3d0c640827500a612ac3ea811708c63d246618ef500aa3d1401d800d1b060f6479d854f071e084c84380a107f20fcc009842b00ea057c82e818708c23a3c7948611033620949fd40a1881a09d4029800d1b0632042038f3d081e3d0c25587d50426045c8528cc300760f64295852f0b42118468c848122061bec14d80f90c1e0a8a006c05500a6) (ReplayFast.packedGroup 6 0x13ba1a3c5450c06279c2e240a3a09e07fc91382070a8a423c0ed83290dde0b641a282e70ad20c2c93382bd014631e466a86170941028e933819b068e14542c9839b0f661f8430d8c9501462f5c69081030e3705c4502461b8a2a066c30b863d181e2ef464581711155164e677861719010d1e93384fb0dea14041a3859319c2306c5f78171037a22bc45688b71162262c63d88b88b27066c0ec84fb2032028c6038d21037a05c44568375116d0af61df921f057912860cd8cbd2032335215ed233057a33ca1a3c19b178e40645eb42d5833613ec27f850115f20e7c57f42bd877e0914062921f17920f3c66b4245877e0f34250419b982e076449785930336118c9078c948337164c16a8c170336325465f8bbd127a03141c28c8104be211429c83d120ce20720cdc2c5209e1bbc103861b068e164c0cd810f00520914062871b1a2e31bc5eb8cef0726041411c8083237e45e440e4245858a20fa0cdc2c5107e1bbc103861b068e164c062884505aa0b1438d8d17180e31bc5eb8cef072600dc92e881d048a34c43d78c590f12066c12f824d0c220bb415e471b858a152c664461b8b260b144fa871b04ca186c603840119dd164e49e810f05ae164c5f5871b858a43522c9c4fd09fe0b549138c99257624f408782d7198a041430a8393018a14dc42282c50052404462e82390106164c3a3871b237e2f0c47f8cbd081a334a2c9c4fd0a0216442c98cd3255a3302808c93d021e0b5c65e893d021e0b5c96d84011981326660b8c7905ae303a16ac2d5058a404465c8c9905ae304c850810ea1d7007413c501185aa305c6388625058a1bd4106893d070a091c18390ea9993490496c4c17858a305c1658cc8814730d40518c309993413c0874c1785aa0b1460b82cf1932335465f8bc3004a413c062838504be00f466491dd07a601a439987b7103a32f2051c0a31971305e16a8c99182e028c08742d585aa24f6162904e84af004412b42d5858a0314618810f05aa40441c281bf19de0f0c30c87b70e6620fc1859269127a2f5a808c30b0dea0834123830718621b9c0ff81950d16404293fd0e9103949be8988258a38729c465550eb857e0054875513b859e44ea49ec261004a01a449e91c2a4d332e461a816f17ad499e933802d004e2ed2933cc1b004a2f1a63fc53f05de31fa929c4ff0a02494a930c173140913c63b584f0a4a715641de524781f2472291ad235063a0c644885235918a0c6c50751c5842208340ff8207238948ce9198bcf078a3382919c3c907822f1a918cb7916da24b2913c0a31861487e27f85012821128625084ff0a02338466b83d325522f1a902c02d014147f623a906094c3298453184c914d147b627f85010ab20f5c1da51e3859e4f228eecbc302e233228eac56d12c1243648689b4a39b33549258c7896db124424a8b6ca38b32ac5e7816f184d174e0b88173177d0a3e06385d3051d470e01e81bea31b08340ff867f03293416077802f253601e2601c01900f12fce07c819287fb14bc29385c483b307646018bf283b30ff4201840519d607645f74c03a55e300a5f9d18d19b6341420581d917e546fe01e803f037d46c627f8501076a0ef421b80112535467e30a86172333337c9078c80a31b10242018cda980713f428090af180633ac2078bee980710242058c02a3170c1c18483230581037610e80dca30f134c1ba5185898e4312321c6f30dca17842ee86430d0d45fe37f91dc921b4d3c4cf48ab921a22ac1a888ac8d7f1bf41b885b50d7d45ce30293fca2d3004c00c809700ea063c9d15163805e2bea8b0c1452811194626992e88c8719443218530a29b425468c5135926612445c151338c2e14ec35a8591225318ec41287770f0e0482891c1b30d4e4a941a2810103ca4732888c0a52409440e26991dea1eb470c1c150e78cca1a1a86dc5b326c939661e08e58809b014402650d78afa15e429850c78e06467a85fc4d3218918b6052862c9cb74c6c1598f291cb542de8c58fd4a15308a488481daa117173c2db919a8c1715fc3054ac986462b22272c1ad09ca1262844c36523bd41a6114820103b602bc05886baa0a3138c0d68d0aa09b115c90184e1264117d62fa9238900f06848b087a3100d17d69dc864b217632bc4504009844a431a000c001001204aa22ac10508a9086e26685cf0be9036e10d80da99471bcc3728684848b0b64651824481bb03040a9805f08f60372821c4db0a2207e4901447989a611e25fac02517e940d62ae91e282630c641c34017802e04c2121c0170485039600b80e48c83005c32044c1802e130234fc0170d3d19a600b866884f7005c13d5031802e41a2444c0171111407e00b93d0a03b005c8df4ffb802e4f7a7fcc01727c93fb600b91d49fbb005c9f44caf802e32ba7dfc01724653ebe00b92349f4f005c9134725802e1c927cfc01721153e1600b90e69e7f005c8994d61802e358279ec017217d02f600b80bc9e53005c80f46bb802e40720b1c01702c5007e00b801e8a63005c2984691899a173c2d986fd0d2217d441d86ba8c5718ac25684609e2f087c9cf4f0b8afe1dfe33292a08bf317e43028205840a1dfa1ccc52707311e6626687989c971a6c7254cad818232b2152c32505493bd6383935a83d715840f5485b844e216a182c4fb06093b4633093cc9cc71c1c9d740d3802e))) (q (q (ReplayFast.packedGroup 6 0x15a43de8b8e848b091467042bd97260282122c2bd0142066c0ec86e709fe1bd42808393077e4aa466b824505aa123c146868707470c2c1ba8ae2848b0e4c05083bf057a0e8c122832922cd09161c98245018a0efc2d543a3841a1b9c27d84ff03fe1bd4343923d14e10e4e15e86e709f613fc37a83a3092e29c434383e507261b9c15e86f509fe13ec1d1849714e21a0c050868707ca0c948b28c4718ae01f428092a919ae13f45b48b1d144611d41248cdf1596118414e85178a5a149c2c243938616076427f837507250f960cd83e4892f0af40cd820d0dce07fc37a84970d0e4c3c0ca4497857a02840cd86e70dea125c146909d0d05125e15e80a1031a11bc223919918360c2c1d183e702d633bc8cf819b03b208340ff820709fa48fc5b88b41092e18e431b853b100e33ac4d9915b1f95125e081819b03b2209441587870e9e0ac4094834f25d10f9e0cd86e709f61bd45bb940515e10e8e15e8cef233e02840cd8517074605ac03683e719ae494c06285370c724ffc24e43e781420e8c0b58517057a33bc8cf819b0dce1bd424e87e70eda1d4441386390c6e0f9c29986870652463a1f3c16b0336076410684fb09fe07fc27e828d172a2e7c0a28475183606541858129100e2d5a1d1c517057a028402b86e709f61bd428083a312622e24343868313160c2c2b48b87145a2d1c382821f07161e943ba82628747145c15e8cef233e02840cd86e709f61bd427e850107ba0f64062868319ae14dc42783a3173e16341f383f319b50e8e1c78639104a20ac3b287e50746125a28bc2bd01421b9c37a851707ba1a0a28bc0a107ba0af4677919f033613fc28080c50a6e18e4413871d074a145c89a80a109f613fc00480f911450026050805703b2002228bc2bd19de14dc8cf819b0c72209c38e83a50bce028427d850100e61102004c0c100110af628b82bd03b224bc10681ff08d2065228bccbf01410af60508cbf19c2327427d84ff057a29c427880c5070a09740ea44f187ba028215ec65303b224bc2318cdf0142066c37384fb09fe1bd4280828d0d16476466b847511f22bfc24a83dd05790fc60d083f0894313fc27e86b888ab0764497846505b6321a1f2c2bd11e90e4e19482c79676124448842bd833613ec27f8aef09222bc2061c0d9055102861f280a101860af41638393077e32e40ec892f042208340ff820708ca483c6098c71195632742e983e98a7e44ea1f2c0a1058e2efc15e80c30422083437384fb09fe07fc10386f50d0e32ac0ea83e517ce328412f91ed01890f9637a80a10dce030c163868703360a3415e8bbf07260efc1038211041a07fc6558ca919723274237802713f60b7c3d784f118e10e4e108820d0dce13ec27f81ff040e1bd434391c2858f1bd405086e701861a1c15e820d058e0c1c48442c78142030c15e82c70726151437a86e70d0e183489043938dea1b9c34380c5021e09840b788d0858f0af406180a10dce13ec27f86f5058e03143428bcf14e2075412e83df073a06fa163c54501860af4050820d0dce1bd43438bcf211e4bb45d9819b051a0af40ff820705be2ed40ed8bc302e606f445d42bd814208340ff81988187030c06281d9125e118c050846924ce0af41638bbf176a2f1c5e68bcf02e6186a163c0c3018a076449782bd08d2499c23180a10336084410681ff040e13f428082c7195232746558c130726174c082812b140a1d2428b85150a7a1dac96a8455196a11d49568be7194a00f41f28376858f030c06281d9125e11a405081ff041a0654231819b0dde081c1638c2302de42445fb8cc503b606f445488ad0ca61964a05899a858f030c06281d9125e0af423492670142066c1f4803d04b60b1c61391c5020a5082163c19b001e1ca439790370e9a47f416391ed18390fa605081d9125e11a493380c3018a0af4250872b0726066c27e8501184e471468d8105140a00fc09585170a2a144c29e87491a3e40dc3b58377255a0eac22a83e919f91cae0ff820d03b224bc23481950942066c27f850102f2186c6058529183a11d447c8653126d186e0ff820d03b224bc234819503361bd42808105058e28143a485150ed6115430d88f511ee0a3491c93d5120217ac47e461b83fe08340ec892f08d2065437a865305c24bb2250c1d9125e11a40cd8c1b19c205bc163874b0e561db400790e51891030e0ec892f08c602840cd85690186043c61884a119c232749338bc719be05cc12282c704ba46fca0f44a1818607644978463042208340ff8207094246fc1e8881d04be1edc874873317ea32aa250c02d03362efc5e68bcf208e205416340a385b24352050c0a3021e489c10681ff040e13f4280819309424ab48ad8c6d03b6028465e8ce1178e336c0de817111690286250915b014631b428084fd255a489c933810f018a066c29c861b048a10046608bcb037a05c4050461b814612848ad8c6d0a0213f4956840119f9164e62586828943312c2c981ff244e081c0ed81d9125e1bbc37384fb09fa12822c9c0a30dce1bd401b8c3b0d0600dc61d86ef0dce1b340ec892f09f613f427784fd0a0242bc10681ff244e064c27d84ff0c36164c538461b99c2347c1ff8cfc8b27028c0ec892f0a020f7c84780f50a4646c491640a3a122028c82782e7244e076449786ef0dce13ec0ff820709fa076c1a384a18d9a) (ReplayFast.packedGroup 6 0x35725c3cd5b07963aaa335c66f0cd614c22f1c5e30bbe2e0e32092f8970316840ec4b7d8a4a24925b4c6770cfa0762163c2c7167d2c8e5918525211d23de72188f71c712d9e05e893c959705e45654b47a6324c7259dcd911ec20f3c7b34b2b934a0d645954b1d8452076a580cb011f320f1c7c84b0187820f347d049bb937604b257fcfdf249236e41e18dc090db3c3457f886d1ae92bfe1e183c51af52bf67fc868495f702ac0548866950f02944cf48f9950e23e47c84af79cce4ce472645c98752113c2e44895927a1bac43e42af9bd238e47238e17055e44644fd45738ac615ca1d3c3a711292bbe10385c28e5336a43948fb095d705e40b78ec495c7368c565c16f1d492ac66c88e991ecd28b6338816909423e9a49ec64d126f1c243664935840607ec0ef492f8dd61b8434248b9925e22e44cf492f86ce0d944da48ff83ae07440df43a786ce0e9a44ac86506e2225247ed0a706ca0d9c4b148f99f420f446ce48f787a234f2103cff9040d22e61b88b42916b063c0c384a09163063c0c381be915700f42a892929153128405b40f3911206fa073c0f301ce06fa443c6bb20ed0e9694c828c812b026404a83a48973123c24888c487f712e41fd484f89262e5a1fdc5a107f521360a282ea908b12e41fd481986fa2f440ec4815835e06fa403cab1154506c626b84c9135d06be0d881af003d1f9624a917c8f5b0d34849478586fe05740df476d864e0e52351c1450ca6502469786888987017410e831f23ae33621f6c3ed0d46130c212474b86464d6226ec70d09ba14423a3c15f03291cbe069829a8e570a440804729a1863ed416282df1e6e185c7cd83d1270d013e027804b037d1bee29b90228deb48bc0b084608ddf14fc8a846e7859e0aba35cc7ff21a227ea346c30d0f5905ee10c831b02f518e63148aa10b662a92314c5b70b722df2310c6650d150136809828c80130024026461f80122bea30cc00922c5180600490348beb00248b4458d801217d2283c00922e51406004850689ff002492a43a980120ea223bc00908ed113e004844e802f002400b44fd8012338a27dc009282513c60048c4e8943002499d44978012188223ac0090c3d11560049220888700248b843e780124eda1f2c00927d50e96004905c87470024689439380121a321c2c0090c510b4e0049216857b00247cf41178012045a122c009210d084e004881884230024880420d801242ea103c0091e7907fe0049052830b00240c2410d801204320ecc0090df506fe0048212833737146d7840b1a85043e0048621242103162768659194d028629b8639258215d2039c5390735002600483bf0579002600482450142084410681ff040e0af41ec83dd19e60314422810f1a12066c30c87b10e3a01cc1c28cbf252e32aa0cdc0a103b224bc6138c3d17f603c4965410f801209140cd81d9125e118c232920f1a42309c88b8c8a80e7047c57540098142043c923810f01421bd437381d9125e091403983c1001211d41698463037e0e8c343830b07ba066c1c98c5307cd0e8e12281d9125e118c05083dd033613ec27f84fd1cba486c672860108c203f4502853d0a7e34c20dfc24503b224bc169846308ca06fc0cd8bdb186a128401590f885a706fc05083dd048a2fdc01582d318460914050819b03b224bc37386f508d2345c1d186872032063430b845507c90e8e0cd84fb09fe4c3c53842d381420f7408f92e305a60b56306921a85a7194c8c683e4837f110c050410f818a01cc0048475048a0f0405081d9125e043c30c87b70f661ec43a887e10e3a06fc16982d508c60e1465f904719510b56122810f005a30c4062853903360e8c68b920f192a040c16a43a3848a14e40cd93610c2211bc122802d033613fc27e920f08c203f416ac12d037a4732169c1d9125e2fdc231920f180e49e45f141bf848a043c06280730c321ec438e83c1048a14e442280a118525072039c245014201cc06283cd0a7206fc1698bf1283a043c2f3802d07361ec438e83a485a70b4c05041bf80e6028416980c5037e09141e6853900560e6c3d8871d208e32843d987e1187a02840cd86e70dea32fc3418cfb24f20a3416c8c8280e7140405083dd09f64b5a004c245014213ec27f83c100122da41ee80c5048a0f04039838520c240dc3d78619021d01ce37384fb09fe1bd43418b948013163416a8009092e0e8c06282450142066c087861900e61ecc0b987e1051a329465f82d91a0e4b3464243a38a0213f41d183f50032004c96280a0892f13fc27d8009074613c453843a381420e8c1ee824507820e8c0ff820d092e065418581d909fe0dd459d4497848a0f040cd84ff09e2051457743a382d603140878073848a14e442283c103361864502884d0f5d002612283c10b1a02840cd81d909fe1bd424b839315de01cc443800916020e8c9ea4497848a0f04050819b0dce13fc37a84970d0e1a2c1ee865315dd174e02391b2892f066c27f84970ba62b8a30dc2490f09174e18581d906e916360cd81d90dce13ec27f86f50a022bdc5c0858d0ca61a1c18583751689163627f850117050b5612283c105a9125e05086e70dea194c9238682872708340ff923e85ab09140cd820d09fe07fc27e83ff07c62d9c57e8b9105aa48fc49a42d589fe13f427d8b8d03362bf40ec86e70dea088432986831316)) (q (ReplayFast.packedGroup 6 0x84615d8210997b46f46b04cb994c645f452e434194ae277c5398aa706822ad265acaa5151225bc3ed8a9c9957237403189d499531c3c2fe8679103131b68a6805297b7175c5ed4987930e24aa1f4cf991d4e3ecc1f48f3495fb3b5c12f8d92931328a451184d712a922260f081e3006222224bfcc1713020d9c4c446c1898e13544ad460586b226022dfc4d318d909ee1a6836512fd073e2df85bd0c0a180c7fc8afd0d82141a037cf671c5e09f477f406b80d601bc7df827b03c206340c181cf0d152c6e50d8317163528064668a15062a2802642ca3d11a612445254a3f947e133c4ae4c6d89b22572020c60700813176405828d063224722b3c66d0acd0a3e124828e8abf176c2af4c599f323ecc79a91171d4d314e6d58d9b1ab2445c6c04c4984861b32611ced518463d82623c6e3022f0c1c18482d906610436086811708dd310e29583bc9847009c4554c1b917206ac60d4a1f9e521aec19748ab84be22aa12bc23f047a148c12b499d9c1609fc7134987863e2d024a8cc23133a26441ad89a88c3709fc70641b58d361b4c27681b48367283c8498a2280830a7430680410366199c38785ff07ca0d0c241c23f0a961a0a225ca0f22fa288a1a1c325125e0b841928653090506ce07a81b286830f8c30d41b3836608fc291823d0022096421880130a4a0fdc01c854b0682183407c80410e1e10e421b86890d060c2c37580fb0656064c3669069278e311c139cc8704ab327471e41b392a20b9c16c902b00820ca418583410c1a03e43878439086e10c434193f90dd6198c14e80fb127a09540d98343183609cc7d58f95081a38fa139cc1b0e520b1c643900506ea16e45bc41b3a09209cc8a283450366112a4a8c60d0e3e01023d6ca0f14461eb450443418c1a03e4020870f086e10c44a88c81076e0d04332854b18861a2a4a8c29d01f2010421b8431130e1c7c173934306822bfc1418bc686831c3c34186f706811ca651188c50922287a1dcca4b2126286a1a0c70f0d064fe462e4041887210dc21880f5053a03e4076860d0bfe183c07d8041068208fc11e85230a4a0044009803907720fdc39490dd0f091ca69a08768868303ec07680f901ea0d046298729207a2542618c67102d231b24a8c9510ed20d249528c3114fa3eac78382811c7d30c6856914292a329c462482d912a11ca6815803905be090429193250dd630dc1a18c1b18621ca2629d04918a6316481e8a710ed13166139902b00721ce4120852318b10d061a081690ce2314c640856518db0c1c16c805298a7314c1394341876e31e2020c0fb0c1e17fc30680f9053a03d421c8437086231b40208c85061640ac19682d905ce0d0264ccc991f69114e61584530481329e8a284ee994b39bc6a6825f1c0d3286141827f191634dc12f8df6993f326464e8e171c720fa45c64c9d880e402264ccf9b1d520fa479b4c959f3636a41e88fb099170a0c13f8e10876f0ed41db852325150d0664790dd032647d49cd804f068205646588c81188e29f4643846f2702302c23084e11861321e7718da904be3ec2642c0f918e1320e641828304fa3c02641cf6b05023bea640cbc710da0a0457f4c71832e2f7601c81450479010663680fb0c1e183407c80f5087210dc218832f0081211611f823d0a4a004c1fb434987e62f741fa40419212049c63880410dbe0d248a28c8105c230e41a083432082004c4224c8188e2327c0ce434985be0d0c1a493be98e308fc11e85250a96004c01c8cbb0dbd049e77f8f89050238ba020c90914e2010436f81271872004c1fb83f50b42333c88a8c6f9ed6389c2068f60824f11bc62082ea808329c486180390292010412085330a4a1b7c9a98c2b07e6115c88a8f6b268a3d8c0938f6498db03ec30785ff01da03e414e8273130e31b463782d905ce0b946384c79978e2bfc14188f898e30df486e91f5068a1a9c087846e98df3bbc4c34c6d8862412407a832f18693176375845498b314948384c5386fe05a433881bf067e0762627c0530aca3462624ca71268215940294c47941e288c4aa8c3d89aa0dd261ac9090dbd30c62dc8b7e984f05a433882b3061118ae315846e933b0d341b3899c98470d941b88359165d306e60d8b4306b62c9260ec70b0d99306e1b3834d1665305e1af836b06da26a2335c5bd0b7e02f43354b9f841207ec0ca4b93973e2e4a609c86100be2552508c87700be289a04bc09704f11a96461849114211a8635286a121ad303e2a085c4981711d424b846e980f1bcc372868697f715648d24bf78dee082c2454bf19ef236641e28f7e97df0ea42e14beb815e40c25f3d2b912890d26353834897c7148c1de4bdb8baa19049984bd780120ef2085c10b20b1094e00483ba809f013c129466b8cd607625e3cbc71a820f449b84bd19ba63f3c1e88ffc979f199c192887c979b1c241f24bcb847a08fc008903e829b4a540a64a07862a281a5e4c21104b12f1e7248e51079634fa5e1c2fd03b12d6617d81be96a32d445ac4bbf977e39241e38e50977f0f3472c4b51923e12445a84bbd806e455a5dac4290a51081e2ed83810b7e081a5d9c6a50a612bae5758d6502e6374a5cfce4f1a6605cc6a34b979d963ad41e88d64972b16dc5c78b8c9727393c69d4b8fa6963afa5c6cdeb1be60ffc6f64b87970e3acc6b183c51d712e1e5c383d10786) (ReplayFast.packedGroup 6 0xd0c21b89d68687010403587e513a901ae21c806a81d708bc0768784818f0574646874a80d701040358a95075a031c07586030bfa0d0a075c39f018f010403580c707aa29740c88a9706de03ac4b643ad808201ac54a804100d62a44063819107aa297421b8a89091e2a34075866512da0dbc1aa8a9714f60e7c654923886830acc99141138cb23072035c06b0322010408983ad0f860d048be887c868301ac1d687c30226031c117819100820d048be815d14c60d2c54080ed05a50eb6089806b018e08bc0208abf028a03e48be903d19a5095e13293468227044c03580c7045e010414e8437100e057c969825701f233848fa832d026a050c1bf8c6d0ce2416462d918b1f5e1e5423384650d3a0e4c2fc88a084af08bc0a280f923e9044e03583ad022601043468190822701ac06381910082095c3e1813f20a2044c967848282271314530811303560d5a3e1c3190519095e03580c7045e0644020829d191a04f4834903d19a645f452b8ac104ae0d4454081ab0d47039c8a243ad80d6064402083ad0d1b25ec1b48ac6875b01ac0638041086e201c0af813f075a3f52310c22f191a04f4834819280d701ac3018621203a192c60e4621818e0644020868d0a160f54310468d818e03ae09f80eb075b03bc7df8b1c80d701ac1cfced10c964ee437586631e7e30721a0c43103220a74020834122fa0c641898a588683298c1a58a8122460d02035c70f018e0644020843700d61d4c1cf83ac8c4329a4282c36912cd0eb628588e3075a2c5c1eac3290d450eb618583130d16199c53c439f80820644471822f091e1f2c083815f27f2119c5f9406b80d603ae09f90691fa901ae11780ef01d601aa1a1d01d183a083c0ff41418d3a3072063c60d00820a741d68431086e181c21c80f901ea183c06388dd14a62a245458a9100c60d0c11083d5073e2a543108a8c818f183c2ff8439086e10c41d6819100820a7434687c311ca031c0a088e70a0a229c1c984d50cca33241ba48e598462a7c4b784d527251f0e4718a550f8612543cbc31f22f91a3630784390c0e10dc21883ad00820a743cb909f153a031c3468141863e18840a088d5a2fa2afa346c8d511ce23844728707044e40e42639194818f1a3454c831f043e018c8be8a57154e2ab4063847a953b308c54f8a9d098e4e4a3cbc60f01f603d421c843708620eb40c8829d008229545528621199205044e180630f2d2a96346806315320c7c3cb4a99851e124c556468d8d1a239a52acc23153e461c55249c3a2fa239a44ac4d311d921f6531836112ed1f2643e8894875b0c2c1d6843708721f223cbd17d0f2d1f260a08041152a45f43e448db91da0d4446d48e3a6062b023cbc8e70f2e2b023e5c97306d22aca3e4c041157d14169b188a6875b0c2c0c8829d00821c3c21b83ad0a0a10c4303843901ea17fc07d8a9f1522295c4738aa704ae087c03180c70f2e11ec5608aad0cca07641c982130d36265c5408ab50f92349a3cbc3690e020d444bb8af30f2e2a023e1c8ed06d2229a3cbc11f228914161d6843706160a7402084310c0e03e407a917d15162a2446e8a531956031c110847b151a0f541ce93f91a3233321ead1d30f961f1c3e187f507aa433c282447b82a611ea346c2270e0e238c46a868d11bd1d4e552836912dd1a3640288e088f705fc23d87528a170d8c1b0897c875b10dc3878191008210e41d68a9f1522239c2498aad27ae192c329848395820d8c53143ad887210dc185829d00820a3c33293f906861c1c84682270f521ff407a80fb075a13149dc865306564b0c58990ef13850d0e8e38a88851f2a6c247849511c5095e1bf82bb049229ca0c8c1910082278c3878257032201041a1822f0872277c21b89d719be0a3a1a1c2570082064466a8cd7051f01040c8909313a9095e020819113c6095c020819113aa15fc33f86791952275c21c89d313be46443d08797051e336c24788bd13b60ca4193815f2406273c8c089d0851f180c9bf8fad041e3eac359850113c9095e020819113c6095c07c80410322275419483270872273c4e889df0d1a1c1c11387a90ffa10dc285934513ad095e1858041032222f4020819113aa10dc21c89d72486277a0c8c60d051e08bc07c8257090601041a18cd317ba06421a1c48301f20a3c0b5829d01b236447b48f6104be009c1e88ed5212a3d8c01f80650e661edc40e428f8c1a03e421b8c9c84af18343878483053a01042f380d9086e03e421c84310c0e03d42ff8a9914aa0a3c12b834307c93276241829d008210c430380f518de2a64611ca89063e237a54cca9911f1295652a8c231b4e096c7704c2384c209746b34a559ed23d846c885391845120e14e8041086210dc21c80f901f618342418a5502ba4b1a241c439086e120c185804102822a5492d8abe8283010421c8cc482670504099801e89070a74020870f086210dc21c80f90c1a120a54cd095190e114c64e88f6890729541928667090529569a1828f951229545378a9f051e2a6254dc8df153e124454d4b1794ba29a458b896699c3428c4034cdf891e276c873815f020e119c0ca4cd5808222f466a8cdb0afe275a66dc041092a335e21c89de99ab010421c92a10cca4802669ca95062629da664ca95063e23aa662d36b157d33064ea88bd062a274243ecffb0cc621f265ed33d1979))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121e3d3880318b912162428487090a1f2c4ef88db13ae22f424a8c5a8f97121450f88d714c6297c46d87ca943f287c24288db18b5287e24280eb0cca30b450f8c9d8c1a4a8250fc48501d6199491c8a1f098a27d434488db14c2170464e88e706ea237264ec49500c642d46cc4c2d890a287c46f831d153e13141ba8a88890b158c1468563090a2ad462d44858ac6121455a904f18ad12162b1892b0ac608f401c84850a160d7c558480b8ab240922b1c9f5209e1a22243ccc5185a316a242ca27101624aa0c5d059202e121424385630315287e4fa8a1e991b199c9504c6d8f560e2262ec5b50bdd316e09b823e98af315c1e983cf1eed315e6cb83cd1b2530b64f1880b11d52cce38782a895e7045416048db96662bcc46d4c238c1a0aa2596c5b72281142e2858b56943f420411e41179a8e368c13e8d7881ef1834344407b806632fc81589c1107e0a7c2938381165a0cbc08b807d18ae01ec68780f7186212bc122411781f22cb4197829f107e0b644e08525205600cc95a89bd17a60aa48838117143e034c2198c31186e47dc13c94011cb63062596c83f05b240ac65f83251659305e21a8c0388660aa2596c033205244ac4e085270a4a03e452b92f9053e26f45e982a901a64fe414d8279095e0d124cdc99b16592fae23784ab08e12cb65f58b2d06ba2d7a1b7cc0316860dbc4cf42a187020a7e150829e8d5319f423a86a898070d8c1b089b497e715042bc8aee8d531aa45b442a180820a8216dc2db07312fae4cd89a69033080440c44af88e212bc2374be58b322eb25e2c65308e12cae291914894ef0c5c53b4119805a453a08ac115023126664cc8b2b27152e3e02088c50b8d2e363888bc491830cc419587110def199c34146e991820c3446146858dee1ba43424aa5954a3dea5c0c3f70dbd0ebe18e83ae96972e345a3cb8f080e10347564b458b3a0fca4f7c9ef22fa27ca599ca5d11ae0c7c4e74b1b88de11c465d84ab25bd12be2578460962f16741fc49db88e2139c4ed89d895e70c7418c88dc92070c7418c830f120516762ce8b8091b74a3445e487d90fa48d446d8ade956b3174468932b14312ace5e6832a955b0f945e44aa78f7a244e4898491168904761b8836515d90446088811c954b2a947bb83c11ef913a6274935e954b0f1c1e68f6e953b37e40068ed2953713544da49dd93ba2d6a54cc6db23d52a067fc86d48ea71d4c544490b863e0c4c4854a09a802330a462d319089d0f9e1f38c0e86732314511895514520ce4504462b8c561a8a063c0c7198129e6474831f13c127e64fc8a4c94c314ac2928584818f031c536831711b9270e4e188dc94af1bac370868294ab41f482d4a5386d22c92503d1d5138d0f0e7b18f6907863d824f8c987144d27762b68a1893b714bc66e49d988e211bc26d846093a71c0467649cd8a7230b41cd481983f2076a35cc70f103118b61b2862c8b7b05748c542cd859a44ca224c433089109ee13d93268683305c1a0427b86be09ea103c5bd040d16560208b4687db00b435c43998a5e0e620f5c5dd07d9014602881ea8423091c10840878472021a275c36509d50f9e2ca83e68edf097c3b74117865e26f40199107143e045a4dec013205d247e3468a9491eb33244f145f588de0bac62092a52575024e04985f491cb11bc23884e308c1238e0098c02833f067c8f848db863e23d246cc6ff16bd225644a8a4891430ddc94848979222048c4cf489592820c7c5ab487da46a27c23f2c4ef095e11ba08cc119037d1f2e24a80631b291f264aa8a2906d2283a3cac70f0d090e1e4f8895514460e1c507474b9b2610346cc46a39636247a315ca0711a5066e202819a8c4324642498b4a8bfb22dc24989bc896b12d427745f982c612222d1c34f1665142e716891c8a0b407460e45018906350c1ff8d4c890710342008dc8887318ac238443793062b7c1b48af4886319c4879420da03a08321d6ca690a0a29721a8c35717c9044e34e81128687236c46e43418a164c4454b406b91ba239c46d806a866f3fe49dc429d8e161b42147c03905be08f2132ca9f22fa2a2212bc7c3152907d604c83f4832302bc058801e82cf3464075413d82ce2faa075ca9b051e2a6447340c7863e0c4c46c406b912a4ba2020c041053a064403589d504ca07d409e89e504ae031c07589cf03564cca0fac265008201ac4ea8191053a22f419b89e503ea095e4a5834f06c2274c4e7869d068216f408941f580d6010419b89e513aa0a744e68191087210c44ef89d903ea273c1a5831b13a6423490982570f4107d6020806b13aa0cdc4f2843913be1c1c10f826506fe07d41c5830b13c61f24333850083eb01ac020833713ca4c6421889d90e16275410f826506fe0a744e687a90f421f3c3c181f502a6276c33881d90d3640e44ee433784ca010403589d5053a06441b1836906a2273c4a589d3045606ac15985a31f950996020806b19ae01ac020819113aa099409e89e5066e252c1a7836113a6273c1be869d13c60ca40e7893c866f01ac020819113aa09944e8829d139a10c44ec8621139e0d2c18689d3211a448c3d4889713b904f6117836306d20d444e7894b13a604f41be81ab20d21a8a132c4390685039e0b180e683eb010414e806b139a064421889d923f607d41328337266d0d0e020806b13be274445e89d5062a) (ReplayFast.packedGroup 6 0x16244f3858304f209dc2ab8559280219642f6833f0552450c21584ef07ea046a2f6c65905c2500427d940b200e08048d28c18890f0cec150848508a219645d544518a8619d433d864d17dd0cee24290910676158c2a2856900b6026c0bb84870b121614244855908a242343d2877504c60f3c49487cb125911464888451123616d45f8448781ce016c04d848708e213141ba891c8b833a7c7b581bd0251158e7148f6105063de2243c0e7090a424419d81cd0a8a0bac2bc839921fa1b7a19dc4850a8a0cec22dc58914c22a042e0433b81ce1514150833b262e160c5d58557089e11c219dc54505421cb4603857915de166c19c829f143e0aa219cd127179a171a073c039208a12141628bfd21860b7c62b818101ce0af671b8d3b1c524e2470a418183020a0c22d41e79c6634ec12f8dfa839b320c4ce8e3481cf0524604405b8542121402d81cd057a072c0f38ab104fe0a0c73e8b93011e00dc8478c390a4a0bac492833b0552039c19c41e7889a079a15ec05b22b618da0e6c05b21222e4c2be805b21222e4c2a281cc80b7026c24a8177090a0b1486182df007240a412090450d12060422d827f05060af402d808f13d21b4c61b84870671016e69d8e371c52016c70a4115822a0b0a244c6d50e12193432d41a5855217b414f409b834a22540d2809b1281079e558908f05062e4a04dc09b0c7a072c0f381a5067212241ef83b1088203d42b18b92891316dc95c409b83ce315c31e848501360b7c86182c5216a116a15ecd6f1dfa3c0c779805b80b643e20c0cf611eda36449c48f26813700e4120848505be430c0f38c570c7a069415082c50da6060461b846508b60ce40c585f9091200640fc8209053e0a6c04d82bd0dbd116e6cc8f7908b63e3a31ec1a5112a06944a0915b208a00e431bcb930a9207322f6c0ed0535073668681cc87130e242e341e7834a079c8149091007218dc2f689408c6f2504311cb93039605e40b982831ab117b65c9857d8396158e1418ab08713196424243398b6e4b220f3cc0f034b12140d2871e839b158c73e41cb95d648920d2c1a50672250c49f85b50bea072c49385450b0a15640e681e6839717d424286530712069419c8943127e15a40bb83bf0afa12743f387d30ea21ecc0e5846f0bda115c49d85eb123224c49d089068bdb121432989430b6a0b14120908f002600540108b1b172a20a409489fb0156394a0e5c93f0ad2121408f8149116e0dc437e85b5015613640e5875f0ec2200c41d8b0f0bd90e260d28339128624fc2da84850ca617d46cc8389124e0f3c7bc4389877e12743e987b3071117d60d285c6890f11942fc445ba70e185c79541a5890a1b5433181a50b0a150461b41a5890a1b54375893d090a1b5433090d70b36069219cc177090a0ce42438a610b8242d422d8d9900c605c45bc8e9f029226c41b88f6a890f194c39686d50cc616142a0893c867312142be8339090e34340d244b98c7a145431b41a58daa19941ca8653034a17d2243c5790afa2d9a19cc4850b8e42d419c845b834a2baa19cc5c7216a0ce21c4cd991f1e34a47bc417782ee0e24468441198c204a21c4c38902ee29340ea937b090a12e452884870b6a171c208845b15d512e60ea937b0cb210446638960882316dc26a80db0156431c2e785d10fee28c44f587c5076213dc1f08410890f0e241108177149a121452885b50b8e42fc23c8d990fee1b6c0b887eb1d3e1afc22dc14912c10e260bb8a48867336640b88e9f034b052c8144177890a1c7c242848702ee06942b4862309720ce446486650daa234c62e882318da230a19cc485090e05dc0d2862314c2125439486650daa28a42e085b515d624140a4845b20ca0aac19c41a5919e124451c86650daa293c5018a17217a116c58990650712282c59a8a4105561e840d288388c4715a40bb84850c461aac36a86650b6e17bc41088230ffa1eac39a86a51f46031445247358442124486284d510e1188e2be856902ee121c2db85c70bde208c3d5862311a60e24461462397022baa0bbc4850e3e121c4668179148e12140bb8a611446124c51b86650daa292c2e085b5142a0d9c6d441778ad2121c4668177148e12142db85ef10461eac39a9377203e188a39aca4714961bf480a8a148c472f345004487890a1c7c24285690e6a121c25c8853119e232433286d511a6317441186231185214e24a8729144a199436a8a290f96283a243c7350ad2121451188cd148e124c51b86650daa292c2438a148e6b15a41eb80c3077e121462d885308561cd446788c718f6230a39ac485092221d451c86530cca1b548a085c70e6921d62488221090a16dc2f788210ffa431485f84d510e2199436a85c70ca61cd2438cc85018a2562429c87510a616dc11084910bde21c441086650ffa1b5485f887898b7233452385b70bde208c3d5881114291cd66cc8f7f1ef23e3c01f8734970300e4120456384fa2ac2242c563156a316c242823d21aa08fc00985250a9210a45c04ab98316115c55c84c706ea2a5262dc563156a316a660c42b0779303e4f38c0e98b7121411e90d5047e0aa400985250a9210ac5c04ad38f521ff485f46e984de0a7a1d7c3af0dd1121e10f848726e9240e1b1925a91e3240c56988f3062623c2569c31f062e2b4a616c42b0551287e06686dc91af4dcc86247cba11a)) (q (ReplayFast.packedGroup 6 0x121438f80d500de05dc01d820f090a11443968c070672121401d817700de03541078451180e15040d2810188b6166c5f940d58076035415a809b090a01bc08b80d5056a00ec848809a81ab00ec06a8127053e0404143857c824f01bc06a8485022f113484740d580de05dc01d8485022e0b0c244839917fa03547d58aeb11a60d9c46140d581aa48a208bcf89212241cc717406f85fe0ad416181270a9600ec08b9045007201bc243826111a201bc2b38116890f399c7d4827d1e390bfe16181270a9605dc01d848505fe121c2e083bf1b7a03b414f8909257e1ce41da93a9034a169c977852323550ed695f83b51962158418345c1890e121401d81770a96049c16182ff0b8215242fac5950349170648489f1257e1ce41ef92ef0856343400c8be28b4f343498a829a8acf2e4c565816f04fa3a122abc0ab0152218217fcd951f0e38bc76c8f730af20a1c14f412780760b0c17f803b0a960b0c83c81271ffa374c7e7927f1dd9049e01d82c320f205dc2db89f88203026c093828702021da217fc2b50135049e2b3812705fe0f442ab457d9ffa374c7e78e691dda15e60548b6a8acf3f34093873705fe158e2db876e8aaf39341418f9485ff351c1418da2824f399c1418fa881ab2e4c1418ae280b709bc15a805b024e098417f80d484df09bc9be42c381ea121a137c2c304de35aa2a5c177181e05dc2c49029002642444f3803b090e10ac1fb8768890f05dc15443998732121c1418dd304b63bb2243cda304b63b7a1cccd4704b6380a028c5e500a105de24281770677183438f42ff9cce0a0478e41778c0e05da161c25d04b63742137c26104b63baa0bbc1770c1a00ec137907913e22bdc5e88283268509be0bb803b013618341ef8177007609b6932876882ef1834020803b041e12148478137056e05dc4f88dbd0296468a0bbc485056e00ec3068041041e052c0e540d59ffa09846e9409b8136035478f827d1f55035614182811e0d026e7078e6904fe38fa02dcdd31a8e0a046bc405181aa0a6a01dc09b00b6121401d937b14e2142c028831f1212261c97e910d26890146242805100820a840bb805b007629c40a582b50c0e07320a5cc91211e00dc291929b04b2052c516847103ae08d201dc48502ee0ad4150809b00b6014402083df039644c4303901720ca0b7c13688950bf2419416f92fd007611c4262867284db419416f803b039a00dc05c8a2d03ae11c20bbc05b067629c495f890900a2181c04d8c5700b60cec53892bf02ee4dec0f38051008212140e685ff053e10f424382c503020b7c088839905860bfc137826d197613da243cc57039a079c162854b2186191c17f84f70ace43f223ec89b014a26c21c4c8b916510cee0bb809b00b60144020833b03aa228c05481e783ce34d4130825b1c090cee19d92bf00a2181c0bb805b1212073219dc09b07be4afc028860702ee016c9328c3485ff0bfc2b1431788de11f423842ff805617042be855682ef00dc0bb8050856f00dc0bbc0410bfe2ef405b808b02ed0ad6148829e83972ed41ef417785360a7a0a5c149029608d4516409b8c1a014202dc4850ca603dc028c0510676016c0bb84850ca6196404d8c9105c200ec96485c70b4e29c41ef85290856228c2db80a91a9a0984737409b890a014432c865303960cec02d81770af2026c64885c70c460e2204dc1770136016c24280510ca615e432c833b202e121c1ef83170be9072e8618051867605dc24286890c7a014417582b3056e0ad417f92bf259223942378471257613842db85c7190e072c48745f9a80605e40b981cb1aa609fc6ac42ff80a2121423884c508de0bac31e82ff056a0adc159833b0d12016c04d8177054227e433787150bf216dc0e58673a21a477c48e466f898a1a2427084ed08c24cfc2db90c522da1fec2e685cf1006113c9d681cb13e24e8449940518c7a0cec34484850cde4afc16f8a7106060c041ef8c2d00a119be31e833b0d12121416f906514e20f7c61685288c7b0cec344890900b518de2a48d0c87130e246b645f5871217d22fcc54917dd17d657f892a862f125418b8b1e88fb11f459b45ed83b2180433945a792120aa495f8303060229c4337816519820f7a243d289224a41121c4c5b512910cee1c4833b00b6121c2424579928a0c5c590448793ce242439c9029262e004c13c81a487130cec2a29120867712143298389180e069414f82a905262ff460390290026151419d8a610b0a156421d8cbb08490cee19d8bfd090a0bac81480150a8a12242b4809b0af211c41cc84c50a6210ac13782c3257e239499f895123be0a2c2db8aa687131214329833b0a8a156c2c29029002246cc14c8bfd1a06449c242872d05d60adc29882a90b4e2fac2158348867717d460740e7804e019202dc48719220e24243833b01ce016c0bb848518ae17b4329892a8bdb158c2e08c390042315c162855707bd170629c853d1f190e261c484878676016c3448c571256039c24282c502ee016c19d8c57090e1704847852705d60f7c08880f5181211041d888e48b831a242b18bb70b82155c1ef892a8b83009c0168d568aaf07341cd87b70ea2500c0f385c105062ca2243cc570d120a8449584850a920bac1ef85c708e211bc1cb84e125764c5423e85c88677039c242833b0a86121c814909105c2004c00a81cd0ca6) (ReplayFast.packedGroup 6 0x168e48685a314a60ccc1ae890c8bfb17f424a848f116519a680681e508d90d2e1a589928cbb1b0451f46478dc61b3a244cbad091119167a884011c490cf60df833d15e5190e38087448b47168c5a1462b8c564dd225ec1ad097918f605380de8c5745ec2f74623837a281a310c32300f517e609f90fe8b8310042068ff484af095c4f141d383a622a21e5cdc31fca3ef41e58fd88b4f4b9478445838b0625822cdc0a50b07269c189898e8afb397c1ff8e50890b0894888447d890a477c23e4567853e17fc14d454b817e481a2a1c0bd0d9912c657b84b11a960f3469f44b1879e0f4c72844a191721d4a0d1cafb034505460a88876839f073c32586848913107c0df4487942a0d8c5254485950e223a23fc8a7062a25a221bca9722fa2b021b7c36f086d11a643d917d10fd116e1418455837a25f2228c0d3037d103e146894106362d5a0c0c181081e102c2068f8a881f38d42048e3087f3307472593be876b25b4053887a875f38e41d2cf0505023e6a1c4d0f1254a07d2163c2c70673188424a848f12290c5e32286550a610bce237847f062d0af627393ba851f132c1ba420f894202d20c0cf791eea103c714415190ba0c7c44941278302289a02dc5fd1361013647883af117d00ee01d804d00b60aa4119838880b7181c026c05b0076049c0cb804d0d1211a49f7404d824e083c86c803b04621e1402681510317334c4f14151824e062c154803b046206647c982bd00b60134217828e824f0a8415e818b00b6013401d82a9024e1c445c690e10d1610bc07a80c70cba1994037845526a62a944eb8aa111be2a24537825f02a20bcc408412780b6062c15e82a9009a23d409380f500de4d4c1e98aa285c316cc57f42c38ada2b0a15ec03b086a0aa40c5c03b00b61c4c0c58197046214443e8803b009a062c0cb8231041e43643c282bd028a0e9215ec03b009a016c219818b046206642168f93051f32c45528aa2831700ec02d84330082013402a818b171a031c037822d0171062e0268041007610cc02a871311ea01bc84280b880df1d2c69d405b80760b0c388804d00b6183453082a9031610bc8bb80f5051e1b7c03780c711b6199c98f428f8e220a8482483f707e6069400c84b11559052e07a92ca809b01340a586890ca627d20fec6a3121618aa0a5c05b0076013482785450c1a29847fc931e80b7305c01d404d80b643640fe803b0462083c0df815b0f0a0a7c0a5804d0b8e1c3428886c3179215242d3404d8076016c107823121b21e140cb804d0076052c15482e1085e0ce20a5c03b00b6181c86c81fd0462083c0df82e1182e3e4c2168cb105861e140cb814b18f231520a5caa519ce0a3c8619079058a052c15e42e18076016c0cb80f504620aa438992cb0a210b0e01d8c170b55016e02d803b046601041c4805b007610bc21a82e112120e6402089f90b6e27c41618afe873315941da42e180b600ec11982e1085e010419c8389a3fe171a19cc1cd05ff412436f42e181ea016a161c05b0076010421a858880b700ec02d826f9a3a0aa202dc77d0076016c13782b389ce1b4a137c65913e9016e3be803b055210b402d8a1910ee29446658a3080b700ec1548c23017210b4219805b04de24244c390e320ca0bfc9a1405b984600ec154843301720b8402d826f156a24244c382eb056625449a1426f853e0734161829104dd0b8601d82a9184602e421988fd268627c4637405b80760aa461180b9085a10cc4fa82e100b60b0c484898720ca4d1417fc3b7074e02a45e342c3853e073462b829107110ade73f8de905023aa2138c3d31b59082e020843c83674e440d941fd83fa082c0cc424f849e0a7a107c1fb22a5062e6038543265d06063e18b408297315c0c04117a1861a22026c14500990406138829a807731c401d406f97fa065a01dc48500de1c7c08b810100de00ec47a814a82ef277c8be89d4829704dc120908f05523dcc09380131c5e10ac83c840119a23e02093cd951f0e3dcc1e88aa2822f01bc242871f020200ec662928513c62b0c154806f007623d4080842b01ea045c4758abf15562a5411085cf15724d9457e840d03cd045e9a98f771c6615242e284010b323e0a080c48500de1c7c080803b11ea04dc8478f731c5e181c83a410180de121438f8607007623d40378cc513c64a141508041090a10a4080818b0296115c1a486de82030adc9a981e715fa1d2c206825f1db50356053897a80df03542a084850542180c0808595181e1144037872d208a00442e38709155a0692080c0d50c060aa206ac1010c1a29842c48485191203b406a864320522ff42a280130b0a3fe42ad8559084a06941fc8279210619ec65d41018c1a30b406ac60d17fa424406a8569007604045c990791d5e2bac0b7840d1b65040647388e911c21c0c2e785f310421ff477a88dc81ab00ec242860d212240a45fe8545002603542c48a610aaa03ac2c28ff915022f142ad8559234a48740fc81a5194e09e206ac0d5205200540098bfd2122183401d8569090a194c5e284c507ae040458d86df169605cc47388e90552031c46e842b072a089c47088ed0b661ef2080c485178a194c237866508ae4f2c36a820103f24af206ad02900261514848860d0076279c94289e32242160c33492bf0ab248741fc86df14ee23aa037c451180e1504080403b80de))) (q (q (ReplayFast.packedGroup 6 0xb5c7ed411d868204721d6c3ad12de0d8454443e991fa278a1d6c35f06d6267a073c0e7004e42c20bac0f502e9047608e83ac877b1ad422d417581f205d401d42c393c60b0c551417581f240ac0ba41f5896607d21dcc3b90afa0d162e084071f850b6e53d835512d908be37186eb25ba48220bac22f008205d416d83df0a8a064c0ae815b22aa056486e91f5209e0ca44f3931708bd0b6e117819302ea10ac8fa815b077a148c295934d02ba45540ac90dd0082117a12ac255235905d6210822f0326056486e8c8f23ea0c2c0b58041053e120c19482e705b24f742388439068a13140ba91ff13b214344ed8c0b052a0b6c1fc83e885b70fcc4cd8639193105d60ba911507d105d61f982db02ea4e32241c23f047a27d429380131636276427b843a884308bc0c9815b21ba323c8fa80412346094c21085230a56064c0ac90dd23ea117e11f81a504820b9c16c801308722f82228c53f25d50fa647c83e887f31f9c1fc840d1c2239c41668e2087f33c8c7378ecb20063d7401493a487e72f1c1f988f885b716240e582db08962f1c1f9c623170d0ee681385c11cdd0d4e1a9860486ff1aec392819485f31a341b3836513950abe15081be8397072c8be82ae85b70b6c52442f393622cfc41a8b6e85b7496c50c42af93ba2d020e5c1cb0de90a5e78e8fff059a3d4a11bd17d1491034606883b924b616cc50b417582ea28ec5d281cb8ada2dda0bacb7b0ada0dd45a0416182c2476c26589be82c32dc42478b90822717a435640d1948e16cc525406b80d6339c035877d08e2044c3858e4b09da18342ff829724a2302c0b08237090205ac2ff80b90e1610a43be83bf053e0cb4068867107260b040ba41618bfe044c385806b0c1a4944605877d1c9611bc23080150479044e2388429086601ac306811309de072c928883f02c1044e2ff860f0c1a11bc2388429086601ac271829724a2044c15783de8227044c14f42af88e211bc25681d908ae15841de801104790a5e03581cb8c160cc2089c381022506e684182f928010586114940f23721cdc086852d11c903461bf8b4507ea0fcc17e80d080d71834307806a81ab149c472406b80d6051406a8229064617fc14f82a102c208dca07914700da01c43b9416185420514605822911ca4a747e040d58c1e0352089c18f030e01c40b040d580d605142378471064610cc3be80d508ae13bc0898c410efa044c05c832902d610a41df834902e9043e53d8a8b1fe62a3a06ac77d00d60514238846f065205ac21983bf0bfe0a7c15080d5031e061c03881611c96044c16d810f0faa02e40bac829222a327a0b0c7e508be114206ac14508de0c8c19491b907be072c14d87530bda044c34c90eb087101ae306860f02c218841ef837f01aa0524237842908661df41df85ff092e05d40b4829f0c420dfc0a4847109c613b40db830b05b20d246189403052e1de447f806b01362d2c41488b3193e22dc3528171090501ae0358769169620a40b8883907da1f120bac3df08e2138c23781cb11ca19d49a441618c1e03540a48429065e12044c587f300f619841ef934911c90356172877d03720bcc31083df0866044c23885ff098a1c2c3558429077e1b341fc86eb0d3205840ba8533064a0bb405c82c506160b64618940301aa2d2c41482af015202ac39a837510c90abe15788b310ea0d6441940d581722d2c88a82af01aa220a0b0c1cb02c10bce0dc839f065d06e6214843303720dfc31083df05ca0bca45cd04911710bce11a847108de1f94179845f001210e41de860f0c0106e61728433046a10a423887e5065e262c922807b07be00240dc48b9a50a1da245bce1707da38e2459c8b304fa0a0c77b83ed1e2522ce43a83ed0c37186c72948759c1209fc71148718dfe2b1a25bc4b707e921a61f68f4e8ea7302c3a942af855e00b471c485d84e6214e650885304fa3292429cf231d9e097c6be47a18f42390a428cf130106394a41dcd65081a34ca3f3c7e71f3120e66dc8d831b36208e1668d728ffb377c2048dd88fd736342048d888fcf3f647a28f11059a3f5a3e5c40907fe3aea3e2c4831a711f0e6dc8daf0f7b101c69f433d8172075c454416186fe076421c81610679047608e897e83a702e401a81d28f4334f412f8dfc8ee71dcc00f478594ba298c8c38a688ee70074049872e85b711bc27082db022211822f6c4970bd91d4e17984710ea611ba3afcb0509222c423a5c851115913ee1218ff909f5121e24389f28b7f16fc3a589628ea713bc25685ec8e971354525466b8e221a2a1c4c37f0cd50d5e8248388859b09fc16640dd892603720a3c14706ad0406380901481a3034408043fb81320fea3a2c4c5023506d634e81b488f7124c23d466b8e1619aa229c41b08a50db63848c4886a70dac13d83531321051e1af835306da2cba09cc1470272007a39bcc8f0e511cd605580a910d11ca686e83df23ea2f5a302c27b15ae181452e46fd8e0a20d237acba522fa2d6a2fec06d003d016e2fe805b135a1244457406982e201a236ac23103251b3e58087731f291afe7a083c51e951a9675081711b351a8e4cf84cf167910464778acf15a101a620880688d0b2584053887684cf0cd413346758a5a4aec37a467395b22b7c1a789828cdf131c26a89ae83b7080c0fd81da867b0444184420585ee0be419e8205037d) (ReplayFast.packedGroup 6 0xcde21989788547173c86d424da07225d2121c42d12e1021e4bd824d0bfe021c0ba843f010e17940ba85ff0545072e4b7815580c2252a043c1550ad217fc4bc808712ee1b940e58233085e45dc8ff840512e1072e0aa88a70bfe09344b7886300fa017c21f80b90bee107427b41558bfe25e40438977049a25bc37286f3039617744b8868b0d060c2c31893b902a9072e5c185e112e2148c2ff8979010e25dc126896f0dca1bcc3458683061618c419b815592fa05548bb81ca82ab136c3488974810f09344b78503010e229c0ba8863044a0dec262815512f217642ea85db0bae25c44b2824312fa1bfc4028b8312e64b4c7ee42438bae175437c86ed0de6090c28393ce82ab1bcc1fd923902a90fee2818087114e05d44318225049a25bc2e6830b07d325b45a6894a82ab140c04388a70b9a05d4431822502a90dee2818087114e05d4431824d12de17341bd897922ba15b44a5437b86f61c1c4b6437b8a06021c453817510c617644b880c10bb62594112824d12de1734379880519e225cc1ce90f281c34d943d487430f9e4a04070424d92f62f6c4bd897906f615a41f489790dca0fec4b8824d1632143c202c4db12fa17ac4ba437b92f60dec4bc897b114e021c21a8863043a1bcc335830b0b9a4ee44be85b326ca25b21f4c8a7010e0fa4213897087d3229c4a58087086a218c02e821d0ad2173406088410e761d0c3e38821082e17bc8e480b907fe1ef2126c087114e05d443180c112ee25e438185cd049a0dec2b485f319ea20843e78405082d0dee0ba85e30545093604388a7129625dc381817510c608942e690c522ba426c2b485e312c9021e4bb83e912f225ec110837b10c6021c126897287d325dc4bd80410bb22f6c1f4437b86f625ea1fdc5d90bca109c4bb897b0e32218c0ba837b114d021e248808687d3140c21e437b808225e438182210b9a1bcc1bd897309223edc3fd88030be615a49dc815486f701044bc824d8e061734379847912fa4ee4826856912ea17cc8b5918482ab11e44be408784421c0c2e68849108e197c9b387f50ff620043c185cb100617cc1f4808712ca17944b89197080e48aa043c535044213cc1bd80bf101243242d780e3007a15442c880230106017c2ba880d0f120ddc043824d02aa1c8a1f4c7fb0b96017484d884112ca17944b843cb80ae00ea1a0c6ab04620d044b6865112ed0ef62c8826a876f196472543af9cca0bee17d93051f9d0d0e03e803a85f7102c2048e6885871a0430485888567136c22b90430a221bac979427784f209dc069847685330b3c85942978c6e01043be4295991e49ca140c3dd27ba01f203cc015003601e20e5c96d13fa218a0dfc3cf037d07168c98444837f0f046df41b9842e029c0e240d18b72120a067c0cf01ea078c27680cf01ea06e4274829f228606b40d4881903b608ac8a28fc1036e05d416c82970532010438a830b23ee0bf458b80d1077e0a52068c04101a206fc0e58295084209520dfc1bf0c52322c14040d180822cb406881be852f033c07a81db228606b40dc829f09d20b640d48819045645147e08175052e0a6615a8c5f186212ba14bc17500821c548fb82fd162e09542998342852b095441488b3169506fe7378fb104fa3c8a068c17500824dec16140cf853e0b640df80d1263206e407a80cd02ea0acc99f86d3098a0c2c02080fb052a0a5c215829904aa265c067859713310a6682481f516b2069214bc04108760a6420d90ed1a320a5a14ad0fb223e1a7410082b5188e1b320dfc0d1263206e407a80cd0da60acc185817505b203ec14a842b037e014c45c829a837f010417d8c69037e4e5c0fa8299a22a095214ac17504e733141a941b982ea0cba068c2d905660c2c0ba8041065e1c5414f80f501da03ec14383b708560a6402983bd01a206e48248853075e321c20687a083732174139811b052a25440dc84ee81a305d402081d507d203447d88da91c8a3b8c2bc8f9a877b05d4942835285330a7c020871502ea0cbc17d8299037e0fec25a811a876f03d40208175061617b422587e885670acc07a8175065e0bb421a842f00820b64295845500a60edc5e38b8715fe0f2c1de88f888ab31a42b283a5178e2e1c57f83cb08aa23e2295c52b0c723aa47d88fb517723cda14bc175008229c42258fa9052e3ff2302cdab1f3a0f447d9435986b223ec10f8ae68c031c0c56145eda6ae29c22f4ca63161a2b9c4c286fd160d169e59f836513610be617c8b5f06e2269a241c5b716b90d66110822711e50d4e46a8a9485174c4c54940cf8906033c4ca834d1341033e1ac8365164d032e0ba80410515032606580cf18860322086c47108de043427188ff02c6118216dc27b06a60b6c30245338a661da22bec1bd1ca514ce27b8171169512ce69c800d1b19112e0e584b308950b0e16181cb09661eb2295ca7d09421a7438686cc8a1b1c348bb45018c020eea1fcc67306970fe41b0834a89ef14043e144b393ba072c11b44558d6a115224bc09907ed120e5458971069e29fa187c319061e29b222fd31903490e9622f88f88503325447b82810b4e0e9222fc86d04fa2f1a14cc299178505d607c80f5241a05d222dcbb708b63f6429d8fd688b714d429b8fda884310841e683cf1af6376c6ee82cd1b1510863f383d3107236ea1f9c3f31d690fe69aa899e87e7)) (q (ReplayFast.packedGroup 6 0x456c6fa437d8a923adc1be84010b8a166476043e788ba13021bec6071d9a3adc206834d1be90d6e2068df486a30104049827900f601b40c78187102902b6847852301ea2f7c02391b5015a005c05c434d806e03d49f98ec122b63b341ff8eb68577024401b9062848b091426c84d31361091654d8b7880ef01dc9368043008a23fa0efc0b9029243520b2c1650601074e3878686834f159c154419384be40cc64b4147a26e492a06bc14701ae064a046c22903be078c86e808d034e00bc2fe419395da29a41a68adc81af1aac1a8835b06ce2b5a06ac22902ea0df40d5813f01aa074c0c98477032a091433c80bf0afe1ae42ec85db11c6035a0e9c0d5027e074c0cb8ca9017d074e09f81d3030e1cb40c381750fb20fa490a41d381aa04fc0d5837d045205d433f8197228a00bc8ab92150d42110a06ac0d50d12438490a80bf2542198c374864081ab04fc0d58b1d01aa05d4114818708ee0df40e940d5827e50340ac940f065208fc4fa80d4848f061401d421182ea0cc20f2c53f0c75034e10881e502ae091c15d80d28423055c0f286c30d8e08441f392f9179a49ba1f3c247057605d41f388c506610f9e0ba82fd065d07960ab81e500821524686845e83cb05d45ec804107ce1b1c0f2441d8afa3ad2137c17504dd10663268504880b43841448aac83a708240e988a9005e46e217ac2d905ea2f2a1fdc30b007504a60e0812887df0d0483743e9805e455a1ccc047183d01d60db8c08801b01d441f800c870b00cc82f407580ea0036006803a80eb03e469783851c4a0e647af8f39050600cc00683e9220e01d402283011e5a1c7c62243e9801a21321c2c0f5070a0e66006837ba56a00ea069c04107cd00361bd8f3905ca3a5c00692b51b1e456c71281bd052e3be413e80d303c63d243be914317ca19121bdd1a9001b00341bd90d4801b00347af437b9e920b9474b8f39073238940de8f5f058a0dec6c7853d1eae0e7e0b883cf24090e6607a83859ebe3d2401b80b701220ffc7a84381893201ea1bdcf5f0066324c00680ef016e0d0645a89bc801b0034712433f88ee01ea19bc3051bba36ec1e68dd4860b0c141e783d11ffd0c167ec83d31fa10bc6349835d07dd0ab65fc8cd885572b5c8dd8ae485471b8c32d42958d3a1b4213dc6270f963ac42018eac849b3a441ff8e8e81e300bc0788442827307840d48138849324bc365413d827a402a105cfdd14ad00c60188194840f02ac02d41f3952202ac4d141e582ea0cc437b832a83970d841af8086830b05d4195415781f200ea0aac5270a4633da0a1c0f9026b00cc9e0406b808201aa083cba300750336105843a817f05d41544087819a229c0ba82a91296050c4b680d3019a229c0ba8863020e25dc61f80bf12ca25ec1c0896d020e25dc1ba84c5010e04d44ba918712fa1c2c34d81d90c96198c10387b8828725b406688a70632259c1ea897a826b25b4083927512ed041e4b680d3019a229c0ba88630a1e10b44be89d312e1034e4bd80cd114e05d4431896d0446041c4bb850f12fa015c06993ef2812136c4a5811d12ea018490c896f0b660cda083c0cd114e015c06981970616041c4b9817512f60c9ca04896912da259c84687a50f1e2e644b582a91952461c1cf897c81a7041c4b980cd114e021c0a281350286259c1e5830b02aa25dc4bd8327129625a44b68375211a13143d2878f05e21f7c5cc8157055625944b582470702034c14d9401030a0cfc3f78aba82ab0334453817510c6072c06688a702ea300a083c97b02aa25bc06688a702be015c0ba88632796079433281071cc20e744be920312e225d40f98979175e1f1c3fa86bd12ee4fbc23286d483e70334453815512de07944be815f1cc2041c332911300ae12049ea857f0ca6119c1858967052a0d043944155819a229c0ba815510c5079606688a7020e1994043870918fa2ffc1f281d912ce07944b4837d12da25ac13d82ad18e903361248979019a25dc0f9897d0dfe08844a5896d15a60932124c249019a25dc0f9897d230e25b20b6c6ff22fe05b482a4249819a25dc4bd82a312e60c2c785896f092a0922151c0cd12ee124412441f3819a25dc0f9824992961e5c4b641f3929603344bb8087092212544bd897312de1c2463e866507ca07644b48381057609244b241ed8c2e040c4dd416d83e207b40f9816c849b0c7c1c5424382a6124c8fc4205818211ea066c20510c625b4066897302a6252c18f824d12de124c8fc84c30eae25e42e58cad04850936102915f066d08164b6821f019a25cc020897912960c7c40887a50eaa081421a896e840b054c249938e819b0c144bc80cd12de10d4431842712e203044b6870507f503364bd837b10c60c144bc842f12e208cc1df816b12da087c0668965040a0c2c23f83991a310816382838b05461ea44be87cf09ba0932066c96d085e25c42e78233077e021c1c080cd040a11fc1f442058e223464627856507320e141028c2727b50dee061830592f61994388816b0082218c10e843312de017c216897101820c141bd851112da07e49e5839d10821cec3e384190db20fee3ee894a860b0104431808703b20c145fb896512da0e74284437b808202e421680870866199438886f10c660dec31785230b9201f427b437b8d1e13140208863085a25c422384ad12ea0f8c25187bb0fd9) (ReplayFast.packedGroup 6 0x442e2859505ca0a840d28573075201041cb85c6805711444fd40279d92219a001c003004e0a5c2a4904500220a7c192877d0c0e03b42ca829b250e0962013c2e705ca0d3401382d91d2a185c001832900f6359402582c51d6a2e5c9c340238a6e023a001c023006e0904291802b05ca009c1738c2f0096000c06793f301062ef4126c2092096069a05dc25f0df5020e19e827a8047009c01582e51be60b6405d8023056e2d1a011c2e50056000c0258027172e35941738ecb05b20b141a68eb5004627ec1a685371d16020c754827d1d2a1ebc3d8877702421c741338519050e30a415340bb85ca00ac001804b004e0b9c61780ce805715243be859505b210f40ba804105420a5c8ad800300960b9c172834d058a171c0d2832f0d560bf45c781e3222a00aa047c6b704d100ae7468d591d423a9c30b853904d1000e025802705ce0b941a682d9058a4ad47628e951d523b2c75a845b0c2e0f349259019104a000c0158787056237cc81683331d1601fe5be908e8097012c1a3804b0c0615141928297224e17d43be404b804e0b9c172834d05b20b147628e950c2e01fc75a808f0652012c8b38d64811f16ac03fc2e700d60b94013807f0502359203fc02705ca0efc173834d05b23a5430b82c5270e3ad2013c0bb081a0b9416c80271bca0b9c1a6807f011e0b346f1408f85b20adc04740bb8176023c03f82e705ca0d3416c824d056f330ca0090ec849b0b3474040bb85ca0b64747408f804e0b942d48b4a804f424415d803705ce0b941a6807f0d6a009c29d82d9058a013c126823b0c2e0adc0478bbd211e02ec0208525036e2494199858b06e627944258ac50f3a16b42b542b78c2e1ad429d82c5056e3a04787912885a3209431a42b787fe0b3474141218eee1e1c30b8120821300dc8c1407f85ca01fc084829385763a8a125c5a514122492084c2e507fe3a82077c7650a9a161203fc2e51d420b94084402785ce0b941a682d9058a03bc74686171d42009c7538d2f1ab23a94025c3cf270d009e17280ef05ce0d3460a804b004e35644e08525049601fc492424b85ca03bc7508109881a37a2013c2b51cf23a8429d802701b22ef40548de881df012c17382e5069a14ec16c82c505061ad415082b501de39ec6f58e8f164642448478617050e3acc292892500fe356c12587210ee103be02582b505420a0c17382e5069a14ec16c80ef0c2e0422077c04b056a0a8417382e5069a0a0c29d82d901de04266f28e771646424484782871d261494492807f1aaa0f442b140ef85ce0b941a686b50a760b14077810904d318ec89e881c82130b9c172834d058a102402586b50a7609a4848908f1d8e149449283330c7620943c3810907fe3b0c84c8ebc84d30b9414180ef05ce0d3435a853b058a18ec41587b51a5237ba077c28300960b9413480ef1a5e424469940ef85420b946b18df101de0d04847807f25c109a602582b505ce0b941a686b505060b141348de10aa208ec1c6853b0c7620942d8876484d3012c15a82a105ce0b941a686b50a760b14847808f0a4a09e403f8d510aa209a42c782bb1abd09a611d838d05a101fe591829301de01fc0d583811162075c30c404b85ca0adc173834d05b20b148488269009609fc7508e8d063a356440e87b30fc214ec925431d982a0c72025c2e5056e30340258d53063b03bc1f742d18a421f840f2404b85ce0b941a68e81056e423c291909104d214ec14f8409050e3a1c2db80f507a230343b78e752096012c47f80b8804f009c1e885b711550ade2d482b704fe0a0c6f142699d4e09fc74442399b3609fc6b9420f9aca36346ef83ed1b71077e07c83fa82df09f4043415ba09e164a075ccc50cca03aa0a5c531017a0ea43684077807e0f241d5404f809e0ffc20180771fa5028e0818617160501de027840707fe394403b8eb301ea077a03bc04f07fe101c7288c91009e0ffc2038e511f3201dc0518bbd1e2209fc01b82751fb21ad419e8209029636dc05681a6829702e47bb811f00ae05bc276819711d9028e01b8c3b1f322ef4788827f1fb203c40518f4481e30b5c08186170ef501de1ff840701ea3942027c04f1cbe16a41a2404f9a023f0c1c6853d08123fc40a58ebd005a01dc0ba8feb006e2ef478d8591063a056c0788dc721ba49643d78777041e07e435d815d010209a41438239009e3ba211cc239007a0ddc08180a31e99083e0ba80371a020cf2078c03702ea05ac6808cbf030e063c7fb820f1f4a06dc0e882d701e20efc902415b82ea052c75e816b0a7a065c7c183db032a056c05c81b71f4a0b4490283bf07090f6e0ba80371a0207e419e41058bfe111203bc0f5017203d47e184091fe2052c75e853d1a0206dc0e881d71f4a3fac03b8ff705ae0e7c30c8dc680ef3e9403b84631fd101de680810507b6371c03b8cbf077e3e0c168811887b70f3c0b88c64863b09fc7d240d38d92034a140c0f90501041e62581068097012c64d4099813212da0a1c3db0285066e262819a82fb0c740be443d808218dc820911f0b85039e29e938301cd08ce11984db027510ee11884db0a21105e09f8746837303040d083e303721d6c3e387e3082e1b6c27a44218aae021c053886e87d3085410b821910ad05ee10f8361273a05ea1becb770e0e2d021adc13323c90d361a6837d1d9a0d6c75b437d86fa)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc5de80e7212201042c583370c7101960488001058a185c29d86b505a20244000807b0096000c3c3876b05320ccc03f80b51a7e32cc0328db0816b10341ff8d431986093424f90571a890246000807b0096000c1738ddf1b5236e405a8d7d0122478c3ff86b70e92375c3c3876b05320ccc03f84f71986093424f90571b9902d6173804b00f6377c0018db90002185c6d482c5066a033c14c8d4d0f1a1e1c01b874f104a1ffc0f281b706e203c48c18dc88017000403d804b00060b9c1df800b1bbe36a405a8d7d066a0a643c687b50dde36e205ac04b00f6002c6d483bf00060b6417382e5041e02460db81bd01ce3532014cd11226e49da005c2e700f6002c1df82d905ca0b14629400b877e000403d8003058a002c30b853b0d6a00ac014800d1a7d019612684f680530b1400183bf0016000430b86b5005601ec01481b700c900ae016802a80cb039c6b9823901e204246d7402980160efc000800307da001e35a853b000201ec025800305b20b141668d732122092c003400b8016000c000807b05ce00a401b8dbb00ca06dc0e08dd907fe372c04884ab07ea10ac05a40e7806e33e2032cdbb0a7a0efc08182c5023100a66a7840d1b75003601481bd03d9002e1df800b05ce01ec16c861d00060004081804b058a116c00686b51b7600b41cd81190f5e0d74869400d85ce01ec16c861d0006000408182c5001a36ec6e7802d07361ebc3c3876b0562301419a849f1afe0ffc6618dca801b0b9c03d82d90c3a000400182c5059a18ec419882b06661ed43778db11ae632cc03f8d3e80170b9c03d82d90c3a0efc00182c5001a1ad4005400d80060004081807b05ce0b146dd853d023206f48488d4e801714ec31d882b0f6a1bbc6d88cb3212234fa000c07b05b20004025800b212212ca000c2d905ce003403280010096002c2a283bf01ce09ac35a82c302261afc2ac85870b0a150c194804110f2018c42f41138002017c030800b077e0b64173804b0a8a019407382c3001a1ad408985590d7d044e2c385430652234a073c3bf079e0f244058f3a80030004032800b05b2424469540018006009416c82e7001a019429d839b0f661f4c00080e71e6205c424d40e7858a000c16c82e7001a0cbc0324001801600042ac83d70ecd000616c82e7001a000c01280650a760e6c3db875100160b140898171073e20bc073914b000203f409482752122385a13ac40d00c904a606c847305b20b9c006800300ca14ec1cd87af206e0b1435a81c1037a00ac28d86110252387470f8e1b08c20eac26d8413019a01ac220426b85b23cc2126c4ab198504a6848800a8227000c03282d905ce0034162832f1e61019616c804b1eaa012c16c8f4705b20b9c006853f000601ec02582d91b1a002c162839f212209da005c2d905ce003403d804b00060b1408981291eba363429b80251e8e0f4440e87af0f6e1ecc3bb87510e661f843e98f5502e20e7c4179277227e0004032849d04ee0bc41b8800b0a3a03645de826b1ded04a616c82e7001a044c35a807b00060b140948d8b1e8a44fc1e78f5282530b641738113025201ec025800305ca0b1412684b301ea00dc6c1802d1776003435a853b07fe361404880b5036e04346968d86821b075c04884ab21321f54297810c849b0cfc16c8d2b01ea09d40948037177a423c19e852304990cfe08982d905ce003400182c507a20cbe35a913e82270b64173800d00f6012c00182c51e6e31dc79a8d8118e63cbc1978f3107a2009429d839b0f661f4c3f086af02e20e7c93b849d0a36184c8f389cd02261fd2197c00300f60b646c082e7001a3cd4162834082530b6402581291e6e3ccc2048f2e82530b64173800d009604a435b86b51eb504a616282d90006012c03d82e7001a0cbc19f83411e8604a47a0434187a244fa19fc7eb1b050cbe7ac8f5d1b163d4c29d81c1073e3d12094c6b702e212e489b8128863b05c401280a285fb0bb480b42a797aa0a6214bc7870531022613f833501120ef2143c10324f50a06199807e84ef3cdc0de8e2284cf099c16286b303da3cbc70c8283010d001e11d91e303da185c00380250c7636e46d78db70fc20b342c78d730a42154415a8d6884d3185c8ac42678052099a0c3c1871c7d099e012802d1a7d063e29d853f1f35061e73586b51cd1033e0de80290206185c19a90c10259025e16680f11f89024e29f81030c2e304203dc07b04ce00cc12085250c4244ac02582d905ce05d41948187031e0a840478097019e09dc89c809304f209a4a00833f0282068c65a4277811e0a7c2ed872f00d601e2067c08f05ce01ac0674269854244e41a84097853e176c0ba8033054222a41208525225634bc1df93c111c601e4221872f012e0adc13b8141123e0e9c3b483b901524bd2133c0331a5e0b9c134807b02ea0ca4133808f00d62a8a134c621225634bc019804b00060b6417382e5058a09a413dc0f904cd09a6134845b005a0e6c3d987e1050209ec62c4281805a3ecc7728fb50aa216dc4e6427b805a49e493b84b91e6e146c2da89cc84d3116c7cd8edd1f323e74797855124f2209c38e85b70add099e1df93c10d9d096630b906a819f010401982410a4a1884895804b05ce417c03e8043054222c40d380970282306a047c2a902ea01ea041cdab1b360fb46c0404b8efa0a5c0208549208a) (ReplayFast.packedGroup 6 0xa4c6f4400b80164ad46ac400b9d42015c005803a80eb0eb452f8adf06ca260a034c0831e4a09f4739400b801646a2032c21d0eb247e202cccaf1945012e2a88192807f26cc91189c4807b0fa4985874a8057411c1e68b0880530e8c345400d8592492a003c03d000e0032012c02b005206ac01287792056000486a823f03b6450c0aa81a68053000486a8e531f360004001902b009601647a38837007e3f6c7e486151d6a00a47eb4059809600947898f9b00020cd486a8a5b04fa394a015d02b004a3c4c7cd8001005500fe000803e809740ac75a8f9b00020b2c1f98f47007f30ec00a92d880574354729841d02dd00967e7800121aa3e6c0018fd7056a20fc815823d13ea3b9c6dc8eb5083a00841f9803d04be0f4c0344023800220fa006c3d317e9001e87b80ba8007413c000c2c505ce000c02580010206001c0328077004600ac00681bd06ba0a643c6874f105e42440c3400d8016003403b8003000e0094000804b007e3eec7e78171253e033c0868e52807f008c8488007007e0e3c005800d0006009400081030476012c16c82c50ae2394c4288085056e3f12015c00b001a008c03b80650006001c0128001020608ec02582d905ca0b14848841d1ca600ac15b82b51f8a3b9c1c88085007a15c2015cf13066a0a9c13e90910c35002e00680230a8a01dc0328003000e0094000807b00960b1429f80590056010400580a300be018c43c841910ed002e025807b0046151400682c500060004003802500ca01dc02c802b00820efc081800b0f1a1d3c3ff812b06e205ac02a400b80ca01dc16280030002001c012853f02060a641ae800a80b314fc610402b877e16142ac81e8801b008c2a2800100ee185c032823b00060b1429d86b5001a179c03a882500b20e3401583bf0b5a03ba03ac2c50002019403b853b04b1003603b806500020b14006827f0b220484044400d858a000c000800700ee14ec03286b5063a008c30b804b00b200ac00683c52122383c1368e5680b30b140018001000e01dc29d80650d6a0c7401190910a7602447264023800201dc0328003000e0094162802300b214ec35a807503d901fe0208175119d0166011803700ee0004025800305ce116c04b8059010201fc14c878d0e9e2a1203fc023000201dc30b8065000e012c00182c506660cd403f8f2307a202d41ae83ec80b301dc0018065000e009400081030476012c16280e7012600f402c87870dce0a64176833505023c6480b8ece80b300943a487af025601643774093871a040c11d83770e2e1d24412878b0125039e1c6803f078a228204bc00300ee000401180cf05321e1c02582e708b6019400382c5012d033e032800100960ccc19a807f1e25025e01b8617004a040c3a48825025a18ec0db837101ce3c4c8c180968047000403b861700ca000c0038025020608ec03d804b05ce0b1422d80f1004606f40848fd7019e04b47898749206e04347dd838f007e153c65b85710eca104c1f590491f8904360018065037a01dc00380250002040c11d804b058a033c134812d1e260bb43a69265202e3f147738391010a00f438b4109804606f40818119019e2bfc1e885c124ca3c8a011c617004a040c7378e5307a2008c08c839b016a06ec3d786b103920a5a078c04b05ce116c00080770c2e0194003807b00060b1435a8091096200ac72682871ca102d61e8802a81231ad40064089902e16ea041c27f0506384a03bc2e700ee3f44001800702e2020c03b8065004a0004081804b05b20b9c1628091006e0aec07a8fc722ae02e478a81b701122c540924091820639540de81250e921ddc81d8f15056e20a2041c07700960b9c7ed407780ca000c00380250002040c02582e7058a020c8008171079e281409585150a26116c3a490370f0e0ac419a8f25212220a48249265082601dc7f34083800e01ec1738083077e0f3c1828fe10a8a202a041c2e7000600040038065058a14f40128103023228141cd81b7037a05c43d78e6b0eee00dc0738f210112460c7f74065800e000c000810300f6012c17382c500ca3ed47ce853d0106181438d8fac8107012c17380651f6a3e74848840d1c8d019616280030002001c025818f004a02440418003000e019420681711f29020e003804b00060b6417382e51f563e6c0b883cf1931019602580650002185c001807b058a3e6c0418c9526c1020e025806521223912032c00300ca001c05a8171010502d629d80010006001c01282c50123040c0a3812a8107424471f40658002000c03d82c500ca4d0c88b4065858a000c00080071f320a1c7ca400b828e04b2003c07b05b202440038d9b0016103469e824b07fe367a005c091000e01ec6b885910016366c1738dab000600042048da50096063c16c840d07fe34f46cf803700ca36848c18dab1b360e3430b8bc1047606dc0eb81d101061ffc3a4876b0eca49342a684730742094c6ce4065806e01ec0038d9b01220b9c2048da517820b940868108800f0244001800100f60b9c00380651b760ffc6e5840d0576353a032c2c50a761ad441191e3059a00340db8d37006e0ffc8c18d76800f0244001800100f6012c16c82e705ca019405a853b0d6a03c48f180071b6a078c13340f1836e039c0e140b58ffa36ea032c09100f60b9c0328dbb016a10346a740b580f60b9c048800b05b2)) (q (ReplayFast.packedGroup 6 0x4362062c0c512c2278c26a9089143103160c98a1913c60314528819d86ce440a062c15710ee031452189e314321c1c01d8057098e4082062c503033a01040ba80c511a2070480d92f6833b09ac15441938a060c2c50c81c1230e0dd452884c5098e290c0d691a72036075409f81dd09ca4fd485b419186ca278a0c1ca4d14a228644b08369043213642d9826682ef199482641738e12093c32584e718fa1b2a0a1d0cb062d04ce2c5804102d60502081cbbf27cd03f645d831b134d028632484fa813b0f9c2524095812a04ca022c1830089024e1bd81cc807f073401f9256803f1bfc1628093041a007a049c2c5041a088424a850301263edc3fd88030b664eb40bb4093920600ae549804110f5007e24a80931fc500360918086801713dc02783d30ed1001672185371c4e18c41628005001605cc0068d3d006638e401683cd13f648140158191227e1ecc0db8dfd01fa1aac3e98047018e007c24e82b5173e097c28184d7013a0674720400d8016389c0b986310d12390c02b8261032e2342002ce43058a389c16f800d1c2e34f430b83d3000a37f4721826107a605e493b80a1105a153c3938e3b05fa0c82006ce391c4e0ba472382df1c2e0b1429f800d104e1c740818dfd208e31fc72183c1028638ea081c1452239038640381450e8d003e0cb87d9005e221a003c3d3000d001612d817905de0c843c887930f0e1cc4002800e818f03e4883405b80da01c40d74059814e07a201fc05900b61b2434484ed018e00fc0d180b91c4e2a8c4d98365168100fe06384ed0d920164344813700b605d427384e106fa3314285803f05e60d943cd40c78c0e031a069caf919d22c3202cc60300b2031e06982a880b31b1c36180e10a82016c26285810c06139c222825902ea040c3328137212e016416387c109da0dd40c982070b4e2e2c713405b89ce181c1df8445026e05d402d83bf198a142c276803f06ca02ac6048e2680b7031c27684e70d8e0efc364813721ce1a1c301844502ea03e4075805b06720d9459d425984b20412063c6c90d11016627380d3018e1b2402083fd00b2040c0ba80eb026d031e364804107fa016438486c307ca05d406341378796365409b89c0812f136c04b427f845204fc8fa427d82be42e213bc7091c9509d649c848f128509a6167826884e32acc198425185f2247a127c4350ef9092647e907a839f21dc44983131115064629c92608297052c1bd8e9e82973a6c2068de71d360aec1ff8e9c8273185c167936081231c1c46c4035818a183418580350c96031402081cf0121031618581570551024627687090d96092480e82a8806b13b455a8139018a0c2c0c8829f05521c2c2ed80b50d2e00d4369816b0cae0c0c128814a806b064438585db016a0e240488251006a402a0c8d209046e191a09cc4ed02724eec55a41398616031411b84ed0c8e04e40088019049e3fb209cc22b2416064409c81e2818b031456a426d89da181c9dd426b8e1644b411b909e84cf47ac36d91c084c7051421c425f83ee1f5a072cd2f0075001e12f8006809305d40af90a321be065402488e301c90966020855484a7094c86a4257a7f22392059c0cd00fa238c13780b284a71834125c0010e3d08ee11d83cf079a376a11dcfd707a636e20c9c6eb0cca064a11ccf3f0d95053e07c83df01f603b42158009029e0aba0b5c65505521c2c276829502d64eec92f416b89da0aa4385829505c624d427c86252412052c325823902d608a4198809084730b74048c091060d08de8ad86c90d89069619582510349084e5ab891d041f12445a74045808a4792106c8db04ae0834044830f13aa0c344e8420d939e297446d82570626022452c41ff912211f48448b43111e479c24287f703de2b6a0f6cb79113626c459f8a9f0e02046631681ef09d500d63758041253a02e429192e702320e4c9f0872f053600d449a409785661b8c370809683d302a40434073879a01ca0f2c71121cd076602483d90709075e496831f16850726169816a809f013c61941bf9b7a07241e681be839307241e483c71b6d07261388fb88127017c10e87f90ff61d542e5817f03e2024a0e1c447094d020e2b682628063057c11480830062428a0a3c0b50d36051a0cfc355033d070611b8a1880530a84014414b8542052a08ac2a102290256150809483770a84202413d854204f20c9c2a10a01063e1508488830f0a8447f416f85421aa20b5c2a115e50556150859c828f0a845a2412d85422ab2095c2a1041904a61508c0a824b0a84129412185422da208cc2a10b910026150800882270a8430f410d85421632084c2a109fd040e150844e81e70a8427e40f1854213c2077c2a108e9039e150844281c30a841d140cf8542084a05dc2a103fd02d615081d8814700048d44097a406115c25f4093843a4782044c3d5184a44bc19381750126022417180a30cf6065c1ee82a100f20b04278855f0a2d024e04b83270cce05d404987950551024e612866702ea446c0494097a25e0ae461283270c9e028c2ad80970a623e142cf916f0ba64362051c3270cce05d495082a8812f0a842ad8bb303fd024e35c82a88123094414f40898cce0c9c0ba81d30551021611185cf0182038466c4083854208a4079401782ba005a040c665240501ee389843a80ef0004175400b9d42002c75483ff081a) (ReplayFast.packedGroup 6 0x4fc27c408f80d22fb200fc9df117a273c4f2801f13ad01fe1548a170186055c03f830b086a291c032837480ff0c2c03f842f145e023c3f88711045a45d4119895f149e1e64520407f944a01fc5238495061645f4523408f80fe087c3d5838b211a1c045238923149d01c65a083691365007601d8071003a15fc953803a803b00ec0448b3300da023c144872f053600740fd837e811f45940dd40818146055a031c17500822f9a02ccac300b20c2c04781b7017e23a4549831b062a299453a86530cce48dc0404059812e018c02c888112462b0a02cc063011e02fc4748059155e027c55081731585027e02f82430eae172c31e4063958a018c04f8aa1086a0aa204fc0bf11d2023c10a8059155e124c8d787550f4a3e5c549406393c202fc474805d00c6220421a8aa0812f023c0db8081957a1354040408f952602fc53c8ac3010e025c0478ac4812f021c05f88e900b22abc8c98abd092245f2047d187045a2af2040ca9300b22abc05f88e90922442c04f837480b3020447481751102023c55e826f010e143c04b8ac5156e2a4c02c87da811f0204474808f01ca020447480dd02ea220404380ef09c22adc02c81a1021a1994300883101fe047c3fd85cb0c7a015c05e8196821b021c04088e902ea220406e80ef0a06138455b80e5044a057c245839d03262aa4836844481df021c06e80ef156e039404088e90a0605d40af81b9088a11048368e6107621b8c37586010a3e03fc22387f50fc6191c36886950caa19643348d0d223e2a0a077c08111d24c1c22b86e30de619b425d846b08da03bc11740e5810223a404784d5010d023e0af813f045209fc047819481bb02044748ac501ba131426b84c9010e06bc55b40dd81ba2a4c14591de81bb037405ec30b0179037604088e90452105a040cac301ca199404086830ca64f8a040c66527722b1406e8abd01021b846678a93156e13241ba830b06361c7c53240dd810208b45614081810e085406e8ac515260a2c0408a75062a2fa455e812b1f2e1ea43cf87db09a247a420391a081030374562808715263e5c3d4879f02d22b0c040810c8257025c55b410da0b2070c55b40dd810e03745618a9314ca1934384810d157a05dc8738ab706160a3a086ca670551037606e8abd010e2a4c18d837509962adc0bb8ac281bb021c10a8a67182e2a4c4408aa10636072c1c1805f0f5205ec3a190aa817b0dd4549409f9526072c532899905162a4c04f8201017e23a418a8ac3054a29d204fca9325e229d418a88e907aa2b0a042d1670075019604f80f5098a0214032409f80ca13140ee808583c64d7c6734065813e16fc03280bd099a1364042895a817b027c2df806512c6133c52280858466030a032c09f0b7e13140328963099a02144ad4065813e16fc26284d9099e21e411b8a45042e029c06193ef11a6286c124806513ee07a405e81fd21e902164a980dd114a030c042831b062a25340f4894e810b2184111849f047204344af8811010a1e944ab8755084e090c4aa410d893e08e44308433085a2554609820512ad03769f780c280cb286c24f823710f20c6c0328a3301ba319c5148433149d02f643c80c1146602f40f480c2817b234c0fe806582a6286c43c8427085a28a4527849300c9027e04f84c5049e197204fc4c50a1a131404f84cf182e0aa405e869b0e1a13740fb93290186192c0ea810c817b21cc0538873144202f42168a411426143c465805f055a030c1858315072a27fa05ec8731442143c4658a2b087e037451a80c30c9607949fc85fb0255027e061825912ba027c0b98954813f09644ae84c5027607e44a9892310c2192c28788a5077e017c03e825b12b207949fb8665279611641858bfb021a02f480e8c2b12be027c156425b892602e42108d4684b31b04262824f8ec6030a11cc959012e256a11bca45012e28f2104cf970f464682103c0cf0d3a0e4c2eb836c83d3199c3298325246d07360e6817503bb022c15441d58cc608e20e6c13f163a437401187d8837311049d08444835f06b413e40059c8e001471f419b8bb61cba056c0010075022e86a8001006f010401b80b70116455c0d380ad0075064e1f181a10326314425486d90fda1f3420a41938dae1b6c98680fe81431c2405040298cc600a209ec1f902790646325827682d708dc0b540e5800603920b0c50302c1060e26781b882f70c6c0bd413d841204f204fc09f0335045608a807681df03bc2a34101907e00ea062c059110602ac43540c39432030c0628a492326258408081911431040650c80c51492464c0c98101149a060c43b868518ce109c5184193839a064c0628a49039a464c4b0870d14320d841a7828d141a1a7463581af039b2864061ca5101860d9c4f141c19532466a0c9ca19020229340628a49232625848ce87a90e86143c468818310ee284431e4183818a299c52440c39432040452680c5149229440c1826f11a2087c2d9919b0b9e030c518842f10ed04060628a49032625848c98a5104de234450c804110ee088c4f180a902021ea43a184331422037a0c9c19313c506be06284e71491064e50c8041036e02e40c98a5110ee02940628a4909ce143c468843300fa284460080df1a921b6439d8607085a1f1c6a68a31080646220c9c04110ee088c08087a9014a0d9426c907e80a32d84028405b80b6))) (q (q (ReplayFast.packedGroup 6 0xdd403384d5138d0166020817b174900960298059085600840bd8063004a01a42db93c3171101a60bd8abe804b018c0298059085605ec55f8021035e05ec0ba80410b6e0d7c1ac802480c7014c02c842b0042007c04081af06ea06e426a806700c60d5c16d40678102014c01083750372131402c842b045642b407a81e080c7089c043908b136d014e010801f035e05ec0ba8035081e03f4029879a80b301640e0813680b307040bd80cd004202040d7817500c6331414685b706be01648078f6a80b329c49a090590836118c409405383960a32010c17b02ea008448c81af00a6048c0208b55152202040f985b700b200e601c8053803e02040ef84ed01ea01a4029405981ea37ca010c05902ea008446e8041123616dc381801f010206bc03381df09da03d4034d02b0301019e08f88f311ba22b40a6836b09aa02ac73683f126a101660ba802111ba010448d85b7035e23cc02988ad06d6135405590c70fee1e041424053901e007a010c0f500a606bc033898114ba01045748221010205ec07c80210b6e036c26a80ab0b9e06dc7298d4d15c209840bc83d1085606ca010c053035e019c4c08a5d044201040d78ae9010205ec07c85b701b6135405585cf1ca635345708059079e0082033c041035e014c5748221003e02040ef80f509da0604033811b15ca330c1f084c7230a484c41e82aa80cf02040d781910421016602081af15d205ec2db81b70aa62b844f7842b0ada2b7a029c05900a6007c32586670e121bdc001868680a701045ad805900a608840338e2d041e10ac5898b4916a6173c2db8d2480cf08847db87f70eba014c00f81af02ea01a40d781750662019a034c035260203f2033cfb70ff6200c04080f901b216dc31f8d991ef217bc5b580f501fe04ec395809280b306bc07c824680a706bc0298a6d06222a5402c8185026d016600f81af02ea12445468665065648e2029c29f003e2a5402c81af041a014a02cc667092a12445448a8d1a320f5c9dc405380a62a24020805904423edc3fc877502ea2754655808280a7010402c82211f6e1fd43f18a950cce007c384808108562a2c2e792b70ad2014c5e681470d361a740dc810e80a71bb42ef80a1108500e607681af01f605d401c8108809704740d580d6804b034c57340218856318a00fc1570082008402c830b010206bc0bd80f902ea03d4195801f00960334033804f004a014c20d82e1086d019e0d7904e809706bc1df904f004b007c07a8081004a013a00fc175035e0084185817b0f0a03d40208059010215a400f8025205627d45a5882905ae095200fc3bf0ada007a012c02102ea06bc19580f5010205ec02583af00a610ac824802480a7033420d8166804b05d40d7832b053e03b407c842b07be00940a78099092e019c095402580820a7c0d781750049012e0ba81af0656010414f830b02f603e4262939308560f7c82481f5029e00962ae81a4804303ec076804102f6026c85a8081035e03e40ba8003065601fc11f852700420bdc17a81c9023a321a010c1af047a00840ba832b05da27d4040804102f6026c85a8025205603d407c804b1a9a12cc6ef883b015609a2025c1af047a004c11f85250a4601040bd809b216a020400189f508b607040ba832b0cce0bb4012902b01f603d407c80690612014c10080b1015e400c0258ef081630efc0928afe80d306bc11e8013047e14944fa8081008205ec04d90b5004a000c81580f501f231a403480af077e0e941e88453009d02be04080af1be604e471140af81021004055840b015e10ac1fb8869169502be0d7817b02ea01044938b3f16f22dd49e3817280ff06bc0bd81750082121c50a88cd149601940b9807e813703d404d80af01020eba04dc0c9016202bc04084e301ea06ec661809a815f0324058810709c602ba058c04101a202040d7811d01ea3914055819d135102be083804101920344731817b02ea02bc5a882c7019610ac48985cf0be211e441082210436245a057c17b09de04bc07680af045602040d7825501ae0b4c0b48184815f03a405880af02c6061a097c17b09de08ac0d78175047e0cac1a4852502d2063a083d02b020e11c2064c1c1061606bc0bd817522fa0dd48c384c5098e065c064835f023a2c2c09e817681930c2c1ba84d5098e02040dc84c522fa461c11381c101f2054c09793c30c5617342b4823b019206845c2842b16e50686332813d243a106c4dc40c982f603e40ba80dd08560f7c0d090490a52032414d415382f601040a9419782f601042db8153832e054c5d0813d8cca04f490141c1835e08420ddc0f50ed106e607a8744836f16dc46b419d82ea05ec99f8041033a254c4d285b508f242fc2e787fb1342200c21593ad133d054e0208059033a01044e481530f3506be07c80ac834305ec0ba819703424d9410f8227128506862e785d11599065e0ba8041128e2e6c2488ba6832725245ce8ba882f705d40ab8c4b0002000c46041778ebe24020b9c21f0381054e020805913920d945ae41239346048c573413b9bf63b6c2068ed68257169436e40fd81fa0a32086c01900264b1207fc0f50dbd03be0008330819f482406740e589a6408206ed23104ea2db442740bf838a02f6325860d0c0e13b452b87b8813f128412281ed272607fc1ba899e811f080c8e84069811e01a472340979faa) (ReplayFast.packedGroup 6 0xd2a03bc60700de01b415e8330808f0034039806d007a01bc4338047113a21641858667064a22141b083830f521d842ff827107261a6c4468899099e067a023c85910ce1c4c44f8f9709b21ea40238761113222743338325110a067c44685ff210501b6037800d064e227403b850f00e601dc037832306de0c2c11183830f5210b4193874300d901ce039826f00ef00d4037832716ed01ce01a8d1d1446003444d892700ba216c037830b00ee0cc457880bd16f201cc91d4077806a3474037832516ed01ce3d4874301be02a454f40718c7a26c2034c0691242017450e406f80e600340378c9d113901be039803500de32745bb406f80de01c42169193045a014e02c805280df088c039803500de01dc02c8b77136610b403680530bfe172c1c987a716620d3c1c1407780e63272037cc9d00dd01ce01a8667010a01be0ae806f16ed01c60ae807080df08c4024819880a70034061889d16fe443c4e98b62806b01bc01a815d00e2014a037c085006b00d4037860d1a4501be0378375098a00d4303800d00e601dc65e870b016a1a6c33740778e16181c09985ff00ee4eec1984077816a1a5c0ae832304523f5403c80f10b7a4aac1cc888880e701bc1ba84c5006a181c904405380de45f41ba84c5006a181c9048053098a1c2c30391b7239601dc0399369016a1a6c0b08431189a19549c040778c0e4da41c94073898a042c0b0848d1c9501be185805900a718346464035806a014c0ae806f061601c600b85f880a70034383802900a601648c340538e1e199c037830b10fa18344f64035801a1c1c01491ef0a0600d40298071115e0c7c8c34053801a1c1c014850300a501c62818035001a1c1c01491ef00de01c418c81b11306477c53585a280e301bc1858253001a1c1c01491ef0a0601dc039866700e101de185813f002e42a2039c03506262632038c70f0d16074c2bd85770bf61a7c05d406f801a1c1c8c380298052227a036c9b300d22d8a014cb7f1452088c014892d03ae01743ee838b19da07c43d287a916ca1d543a1842d02fe18f403680dd136a2dcc3328457243a138c20d84bc80532dfc514806f06160c64014916115e901be5bf825304460e2c3d4874300de2de4036837516e63454122406f885a09bc5b28069136901b693a8b7880cf181c276829c8073089410e8039167e09bc488404d801a0aa2023c2190fb608241b4840723d100d65118a0f13121f248ef4017802e20fa012cab5009a43841f240178676009400b8049157d005e012833b0082220c012833b002e00d40c58067045204fc564403580920cec0338229004a00c60708352802f009419d80170082181c2f38057085200c409f8229173e0234564818b098a13b41ba802b034e41247b84031804a0cec00b804900ae00c495f9285026e00d45558871220900c6012833b00ae31145558a95044a206c4204025853e010400d8025006226f45e98017257e0cec4848607085200cc0cd80b705fd00c609f806d006100960e68049002e0cec023821300de01040a4802517a626f45d18b1a804b0cec02486070082015c08d86df0e8a13b4012406f8082228c0179157253a066c13684110a96064a023c137006a0cec02486070082015c04582fb0049005e0638047053e005c895402591ea0544012889480a72d040298b7680874eac0de83c280372d84020801b005b0e144e0883f0032010c292873904f2069a00dc03300ce022c306802d0082006c09f90c30d12016409a81cf0b060294081401b8116019c00d8229228a076c120823d1746149c08a401b811618340168607008201bc5d18385138220fc2ff860f03b2006c03b80f302820e9c2508249089a166c081406f8c1a00b44e0883f03b21b3c2268058805b3414038806700de06240fd8049019a1764209802900f60104212809305aa04dc0a58aa5034638ac7148e330e5600b40398a551bf501be03780670082097c01980e680f7019c09f87d880e3010409a406f97ba019a014c60d0052019c02482530082041406692a107661f445cf84250fb201ba014c11700921c3c03390e100521a243bf8041019a097c03c864f013901be03784ab21c21c3c014868900de07ac320406f99fe13ba033c04100f901265d180f705aa0104219842d016601f407b883f04de08c4471860700de0fdc02486df00ce040c038818b0b0602940e7407180822b241ad804705be0592024c041086601f4118842d08924aa42b0804880df14944e0402b80562a5c06f82250e8247ca034c0a709bd019e4f8817500b20aa2031d2f114f9016609389f1028a31540ae830b00c6015c02c837d00822d0444e8195045226cc6008aa280c72d044f88c5502ba0c2c2fc89b300b20df4020889d00c613545bb406382322a8a02ccc5513e20574093830b028a505a029c071239e26ca01fc07b167900e610b8223133d00c65cf8030804b024481040218cee19f4852815502dd007e44b8ade801b077c012800d205604da006c021003e02040d7817b02ea010401c814b01ea03fc0c084ed09c217a4661803f001a239a01cc1af030a0844333801f0e12056a012c025003e06bc01c847108de014c0c282110e12000c37b4053804202040bd80f902ea052c07a86df00de09340b8803f11cd00860128021003e02041ba84c50da5009600f864b00a60084020802500b2)) (q (ReplayFast.packedGroup 5 0x1c3c017804704de17fc09480cd04ae19dc01084630242437c21290cd24c50026000802f027e08a40258051004e0744004805302b2057c1dd852d16562392029c04b00a209bc066802f0846061a028c00f2419012e196826f019a176409f822900962c747e081db0352023c21285a100ce0de468c8b1a8097057413780cd005e2ec40c3402f827e078c013860d000200bc0258d0a805f04fc0f18097005e09ec12980288093181c0264029803e0cb2006c00d0051011e00680be803b003400e4045801a0312021c00d034d010600681a2807f00341da403d801a11a201cc00d00a900de006887e8063003442a402d801a21ea00dc11d006d003e8b3883f001a0aa40188001001a238c0078001003634bc01c803320be003409a8b61005a49ac043818b1546010c0a540399a5e092a018c18d031200340228b61218634bc344883f05520b7c00d80490602062c01840379b3600dc69e803b014610346d44037806e0aec6cf83ff1b3500de8ad8da8806b00ec3038659183a1a640a082bd053e00d402088e3019a09e402840358082196430382bd054630749de83d9006600d411a8bd3137a06d40894035a1e6098c088884c804f009c020924e804f00dc02080b90c0e1b4c14e869d019e2494020816b04a60a7c9dd81430659007e0068027006a00f403e842d1672283c447891100ba030401c80e30e76011c3f185ff003e2d0c5448607015216e40458d4c803f464c4cf803f003e09c40c1869b1679011e0068027006a00f41a1403f8e26181c32c83b702822cf43518ff3164900f6216888f167200e4137899f014e137c39d87e30a1e09bc4cf8b430f3200fa01ac03d006a022402c403d801a00d41858342806b00d4013800d141e223c59f8a89007a244402e8b41017a2d0c37f80e4807b009c0448b40806b009c59f899f006a00f42e587fb1682009c8f3876d168500f6013899f001a00f402b8035167e223c05385af03de02241be8831103e047c023832300e9011e01a9109001a027c0318074807b003431e888e806b0034013899f111e283c488805d0c7a009c488899f167e00344478a0f0e7e1cf42e587550eba1fec8f38b431682199c3068bcf15be01ec0be81c7058e413459e4027801a00d4037830b00e601b401e80271446226c49389b100ba01c42e587a707060e2c1b0837d064a2bc2013c00d00e601b401e806f061610b40238077004e172c3d3838306de0c940294027801a01a40138841135501de023842d001a01cc036803d00de0c2c03b8667064a01e403d83830f521d0c034c0690c7901ee303820707f101e6006803d0c0e009c4d589831082172c3d38383040e) (q (ReplayFast.packedGroup 4 0x10dc0108a910c8629ca00dc0eb24e100260018005085210b400c841b003e0c2c1958009010e006c1c38a5f153e04c4544401b803200142148003085a106c00f832b001200bc007801b010e179c4ea802d152200fc26a802700c200aa00dc08700361e6c0138ac08037021c35591ef0036277c0308036803f0c2c193801f007200c40b38027138632e421b802115221efc1b181f11e2d0066002842d061610a40018273000600142148009010e10b41858a95187a2afa002c00500022112002c03b108a0d245d18033048214941fb8019021a02545f54003800a000c01d80138c1a2e8c34440058006004c04580350c1a02b45d18017008a094400240138202000e020808b0c0e008c0008003047e08f4292801307ee10a420d841f1902007c5e580428083011c824842921da330c35393b124ca183c306803d0092048437b804100020caa020c00f001206fc020404981de00240224047a092011c214800f07f5011e02390490852003c661808b0c1a1cac0f3902b18962faa023c065209210a4216938d209210a40079265011618345e3403d801e00ea006cb4316f21c1c0064031806e00c424a803c805f0474013c64b009224dc34b869904160132010c05f02d9002609f800904a620647ea813f0012094c58e860d035a076c1148fc101aa) (ReplayFast.packedGroup 3 0x1340028001000a002430680030116181c027860f0bfe40ac11f823d0046312c5a585270022005427b800b105249f4003800d0dee295c09682bf15390036002806b00510026001808b0c0e1da2002c03b0012031c00485ff0c1e003c1ee80170006022c30386df000a1c7c0124009853e003c1ee801700060024148801300090026007801700060074045860704aa4454128805b21e1001604586070dbe013c061804504ba380470383ff1bfd000e0028429007a00640048329064a0014306870f085a0c2c214800300362a7c9c9826509a603ac9bc800c803700c4013801b1386)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29940 : (runProg 6 (evenMask 217) (s29940,get4 s29940 0) p29940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h60 h82 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R Z7848 u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),(R Z5243 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1931 38),Z6094,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u104 Z2897 104),Z6924,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z194,(R Z4796 u86 86),Z194,Z194⟩,⟨Z1086,(R Z5359 u86 86),Z1086,Z1086⟩,⟨Z2231,(R Z6412 u98 98),Z2231,Z2231⟩,⟨Z3115,(R Z7072 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z411 1),Z4978,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1388,Z5574,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6618,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z7432,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z591,(R Z5104 u96 96),Z591,Z591⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5824,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2694,(R Z6807 u94 94),Z2694,Z2694⟩,⟨Z3528,(R Z7662 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3831,Z35,Z35⟩,⟨(R u15 Z765 15),(R Z5272 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2009 104),Z6146,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2943 113),Z6968,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z249,(R Z4892 u60 60),Z249,Z249⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5379 u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2300,Z6460,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R Z7118 u94 94) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z460,Z5013,Z460,Z460⟩,⟨(R Z1418 u60 60),(R Z5650 u60 60),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u49 Z2524 49),(R Z6688 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7482 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z622 15),(R Z5140 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1773,Z5867,Z1773,Z1773⟩,⟨(R u113 Z2743 113),(R Z6833 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,(R Z7702 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5304 u84 84),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6250 u94 94),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u106 Z2994 106),(R Z6988 u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4924 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1286 u81 81),(R Z5414 u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2345,(R Z6504 u94 94),Z2345,Z2345⟩,⟨Z3208,Z7151,Z3208,Z3208⟩⟩,⟨⟨Z499,(R Z5052 u60 60),Z499,Z499⟩,⟨(R Z1494 u94 94),(R (R Z5715 u60 60) u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2568 113),Z6722,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3395,(R (R Z7592 u98 98) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z690,Z5182,Z690,Z690⟩,⟨Z1820,(R Z5986 u94 94),Z1820,Z1820⟩,⟨(R Z2800 u102 102),Z6854,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3651,(R Z7744 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z160,(R Z4751 u84 84),Z160,Z160⟩,⟨Z990,(R Z5335 u86 86),Z990,Z990⟩,⟨Z2135,(R Z6312 u98 98),Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z7014,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4944 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u82 Z1323 82),(R Z5534 u96 96),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u106 Z2380 106),(R (R Z6552 u98 98) u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3248 127),(R Z7350 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5071 u60 60) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1512,Z5762,Z1512,Z1512⟩,⟨(R u113 Z2634 113),Z6744,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R (R Z7633 u94 94) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5205 u84 84) u86 86),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1871,Z6044,Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z6885,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3726,(R Z7790 u108 108),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R Z5248 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1941 38),Z6106,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u104 Z2902 104),Z6933,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4824 u60 60),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1141,(R (R Z5363 u86 86) u96 96),Z1141,Z1141⟩,⟨(R Z2238 u108 108),(R Z6430 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3121 u108 108),Z7079,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4989 u60 60),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,(R Z5579 u60 60),Z1393,Z1393⟩,⟨(R Z2478 u40 40),(R Z6656 u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3291 127),(R Z7441 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z602,Z5114,Z602,Z602⟩,⟨(R Z1630 u24 24),(R Z5833 u60 60),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2698 u84 84),Z6814,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3557,(R Z7680 u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z785 79),(R Z5276 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2062 104),Z6156,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2953 113),(R Z6972 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4907,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5394 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2319,Z6472,Z2319,Z2319⟩,⟨Z3175,(R Z7126 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R Z482 u42 42),Z5018,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1436,(R Z5659 u96 96),Z1436,Z1436⟩,⟨(R u113 Z2528 113),Z6704,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R Z7568 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z646 79),(R Z5147 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1787,(R Z5871 u60 60),Z1787,Z1787⟩,⟨Z2753,(R Z6837 u94 94),Z2753,Z2753⟩,⟨Z3618,(R (R Z7724 u94 94) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4127 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z922,(R (R Z5308 u60 60) u84 84),Z922,Z922⟩,⟨Z2096,Z6260,Z2096,Z2096⟩,⟨Z3002,(R Z6992 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z328 79),(R Z4931 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1292,(R Z5429 u60 60),Z1292,Z1292⟩,⟨Z2351,(R (R Z6516 u94 94) u108 108),Z2351,Z2351⟩,⟨Z3220,Z7168,Z3220,Z3220⟩⟩,⟨⟨(R u106 Z504 106),(R Z5056 u60 60),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1499,(R (R Z5730 u60 60) u96 96),Z1499,Z1499⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6727,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3412,(R Z7596 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z695,Z5191,Z695,Z695⟩,⟨Z1827,Z5996,Z1827,Z1827⟩,⟨(R (R Z2804 u86 86) u102 102),Z6861,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3682,(R Z7757 u98 98),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z165,Z4764,Z165,Z165⟩,⟨Z1046,(R Z5339 u86 86),Z1046,Z1046⟩,⟨(R u106 Z2181 106),Z6338,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3056 127),(R Z7029 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4949 u86 86),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u82 Z1334 82),(R Z5539 u96 96),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u106 Z2387 106),(R Z6562 u98 98),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3252 127),Z7374,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5075 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,Z5775,Z1516,Z1516⟩,⟨Z2647,(R Z6769 u98 98),Z2647,Z2647⟩,⟨Z3464,(R Z7640 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5211 u84 84) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,(R Z6058 u94 94),Z1886,Z1886⟩,⟨Z2860,(R Z6890 u94 94),Z2860,Z2860⟩,⟨Z3733,Z7805,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3797,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R (R Z5262 u84 84) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6122,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2912,Z6943,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z227 65),(R Z4855 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R (R Z5369 u86 86) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2249,Z6444,Z2249,Z2249⟩,⟨(R u63 Z3127 63),Z7099,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5002 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,Z5583,Z1397,Z1397⟩,⟨(R Z2503 u108 108),Z6666,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3296 127),(R Z7450 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z612,(R Z5127 u96 96),Z612,Z612⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5855 u60 60),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6818 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3581,(R (R Z7688 u94 94) u98 98),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z791 79),(R (R Z5290 u60 60) u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2066 104),Z6164,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2965,Z6978,Z2965,Z2965⟩⟩,⟨⟨Z284,Z4913,Z284,Z284⟩,⟨Z1260,(R (R Z5406 u60 60) u86 86),Z1260,Z1260⟩,⟨Z2329,Z6484,Z2329,Z2329⟩,⟨Z3190,(R Z7133 u98 98),Z3190,Z3190⟩⟩,⟨⟨Z486,Z5032,Z486,Z486⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5670 u60 60),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6712,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3357,(R (R Z7583 u94 94) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z658 79),Z5153,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1796,(R Z5934 u108 108),Z1796,Z1796⟩,⟨(R u38 Z2763 38),(R Z6842 u98 98),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3633,(R Z7730 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z961,(R (R Z5312 u60 60) u84 84),Z961,Z961⟩,⟨(R Z2105 u42 42),Z6280,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3006,(R Z6998 u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4935 u60 60) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1300,(R Z5504 u60 60),Z1300,Z1300⟩,⟨Z2358,(R Z6526 u94 94),Z2358,Z2358⟩,⟨(R Z3227 u94 94),(R Z7322 u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5061 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,(R Z5742 u96 96),Z1504,Z1504⟩,⟨(R u49 Z2598 49),Z6732,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,Z7611,Z3420,Z3420⟩⟩,⟨⟨Z706,(R (R Z5195 u84 84) u86 86),Z706,Z706⟩,⟨Z1834,Z6016,Z1834,Z1834⟩,⟨(R u63 Z2815 63),(R Z6875 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3688,(R (R Z7762 u98 98) u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z182,(R Z4778 u84 84),Z182,Z182⟩,⟨Z1065,(R Z5346 u86 86),Z1065,Z1065⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6404,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u127 Z3063 127),Z7035,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4966,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1364,Z5547,Z1364,Z1364⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z7397,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z580,(R Z5080 u86 86),Z580,Z580⟩,⟨Z1520,(R Z5781 u60 60),Z1520,Z1520⟩,⟨(R Z2669 u60 60),(R Z6782 u94 94),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3503,(R Z7644 u98 98),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z735 15),(R Z5225 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1917,Z6068,Z1917,Z1917⟩,⟨(R (R Z2883 u24 24) u40 40),Z6898,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3741,Z7812,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R (R (R Z5266 u60 60) u84 84) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2002 u40 40),(R Z6130 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2926 49),(R Z6961 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4863,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R Z5374 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2264 u42 42),(R Z6452 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3152 127),(R Z7107 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5008 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1405,(R (R Z5606 u60 60) u96 96),Z1405,Z1405⟩,⟨(R u49 Z2514 49),(R Z6676 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7459,Z3318,Z3318⟩⟩,⟨⟨(R Z616 u108 108),Z5135,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5860 u60 60),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),Z6827,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3591,(R (R Z7694 u94 94) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3875,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5300 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2076 104),Z6242,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2989 u42 42) u60 60),(R (R Z6982 u94 94) u98 98),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4918,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1274,(R (R Z5410 u60 60) u86 86),Z1274,Z1274⟩,⟨Z2341,Z6492,Z2341,Z2341⟩,⟨Z3197,Z7142,Z3197,Z3197⟩⟩,⟨⟨(R u106 Z492 106),Z5046,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1470,(R Z5709 u96 96),Z1470,Z1470⟩,⟨(R u49 Z2544 49),Z6718,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R Z7587 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z682,Z5171,Z682,Z682⟩,⟨Z1814,Z5968,Z1814,Z1814⟩,⟨(R u38 Z2773 38),(R Z6846 u98 98),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3642,(R Z7738 u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z150,Z4741,Z150,Z150⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5327 u86 86),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u106 Z2112 106),Z6292,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3010 106),Z7006,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z353,(R Z4939 u86 86),Z353,Z353⟩,⟨(R u82 Z1316 82),Z5522,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u38 Z2368 38),(R Z6538 u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3234 63),(R Z7338 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z5067 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1508,(R Z5749 u96 96),Z1508,Z1508⟩,⟨(R u113 Z2623 113),(R Z6737 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,Z7627,Z3437,Z3437⟩⟩,⟨⟨Z715,(R (R Z5200 u84 84) u86 86),Z715,Z715⟩,⟨(R u104 Z1851 104),Z6030,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2840 127),Z6880,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3704,(R Z7767 u98 98),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4783 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5351 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2204,(R Z6408 u94 94),Z2204,Z2204⟩,⟨Z3106,(R Z7057 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4973,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1371,Z5562,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6596,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z7422,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z585,(R Z5085 u86 86),Z585,Z585⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5785,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2681,(R Z6788 u108 108),Z2681,Z2681⟩,⟨Z3519,(R Z7650 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z743 79),(R Z5235 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),(R Z6082 u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2889 88),Z6919,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3760,Z7817,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,Z7852,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z5244 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1932 38),Z6096,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u88 Z2898 88),(R Z6927 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4797 u60 60) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,(R Z5360 u86 86),Z1096,Z1096⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨(R Z3118 u108 108),Z7074,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4980 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R Z5575 u60 60),Z1389,Z1389⟩,⟨Z2454,Z6620,Z2454,Z2454⟩,⟨(R u63 Z3272 63),Z7433,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z593,Z5105,Z593,Z593⟩,⟨(R Z1627 u24 24),(R Z5826 u60 60),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2695 u84 84),(R Z6808 u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3536,Z7664,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R Z5273 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2010 104),Z6148,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2946 113),Z6969,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4899 u60 60),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5380 u60 60) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2316,Z6462,Z2316,Z2316⟩,⟨(R u127 Z3164 127),(R Z7120 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z471,Z5015,Z471,Z471⟩,⟨Z1423,(R Z5652 u60 60),Z1423,Z1423⟩,⟨(R u113 Z2525 113),Z6692,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,Z7486,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z630 15),(R Z5144 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1782,(R Z5868 u60 60),Z1782,Z1782⟩,⟨(R u113 Z2744 113),(R (R Z6834 u94 94) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,(R Z7708 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4081,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z5305 u60 60) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u104 Z2081 104),(R Z6252 u94 94),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2995,(R Z6989 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4926 u84 84) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1287 u81 81),(R (R Z5415 u60 60) u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2347,(R Z6510 u94 94),Z2347,Z2347⟩,⟨Z3211,Z7160,Z3211,Z3211⟩⟩,⟨⟨(R u106 Z500 106),Z5053,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1495 u94 94),(R Z5716 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2569 113),Z6723,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3397,(R Z7593 u98 98),Z3397,Z3397⟩⟩,⟨⟨Z691,Z5186,Z691,Z691⟩,⟨Z1821,(R Z5988 u94 94),Z1821,Z1821⟩,⟨(R Z2801 u86 86),Z6855,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3654,(R Z7745 u98 98),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z161,(R Z4752 u86 86),Z161,Z161⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5336 u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u106 Z2168 106),Z6326,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3049 127),Z7015,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4946 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1324,(R Z5536 u96 96),Z1324,Z1324⟩,⟨(R u106 Z2381 106),(R Z6556 u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3249 127),(R Z7351 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5072 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1513,(R Z5766 u60 60),Z1513,Z1513⟩,⟨(R u113 Z2635 113),Z6745,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R Z7634 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z5206 u60 60) u84 84) u86 86),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u38 Z1873 38),Z6052,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2850 127),Z6886,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3729,Z7794,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z752 79),(R Z5255 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1942 38),Z6108,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u88 Z2903 88),Z6934,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4836 u60 60),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1142,(R (R Z5365 u86 86) u96 96),Z1142,Z1142⟩,⟨(R Z2240 u108 108),(R Z6432 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3122 u108 108),Z7080,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z429,Z4990,Z429,Z429⟩,⟨Z1394,Z5580,Z1394,Z1394⟩,⟨(R Z2479 u40 40),Z6660,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3292 127),(R Z7443 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z603,Z5115,Z603,Z603⟩,⟨(R Z1631 u24 24),(R Z5837 u60 60),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2699 u84 84),Z6815,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3559,Z7683,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z786 79),(R Z5287 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2063 104),Z6158,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2955 113),Z6973,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4909,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1235,(R (R Z5395 u60 60) u86 86),Z1235,Z1235⟩,⟨Z2326,(R Z6474 u108 108),Z2326,Z2326⟩,⟨Z3177,(R Z7128 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R Z483 u42 42),(R Z5019 u60 60),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5660 u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2530 113),Z6706,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,Z7576,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z647 79),Z5149,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1788,(R Z5872 u60 60),Z1788,Z1788⟩,⟨Z2755,(R Z6838 u94 94),Z2755,Z2755⟩,⟨Z3619,(R (R Z7725 u94 94) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4311 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z940,(R Z5309 u84 84),Z940,Z940⟩,⟨Z2099,Z6264,Z2099,Z2099⟩,⟨(R u106 Z3003 106),(R Z6993 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4932 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1294,Z5469,Z1294,Z1294⟩,⟨Z2352,(R Z6520 u94 94),Z2352,Z2352⟩,⟨Z3224,Z7170,Z3224,Z3224⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z5057 u84 84) u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1501,(R Z5739 u96 96),Z1501,Z1501⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6728,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3413,(R Z7600 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z696,(R Z5192 u60 60),Z696,Z696⟩,⟨Z1828,Z6000,Z1828,Z1828⟩,⟨(R (R Z2805 u86 86) u102 102),Z6862,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3683,(R (R Z7759 u98 98) u108 108),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z172,(R Z4766 u60 60),Z172,Z172⟩,⟨Z1048,(R Z5340 u86 86),Z1048,Z1048⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z6340,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3057 127),(R Z7030 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4950 u60 60) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1337 u94 94),(R (R Z5540 u60 60) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2390,(R Z6564 u98 98),Z2390,Z2390⟩,⟨(R u127 Z3253 127),(R Z7389 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z565,(R Z5076 u86 86),Z565,Z565⟩,⟨Z1517,(R Z5777 u60 60),Z1517,Z1517⟩,⟨Z2654,(R Z6774 u108 108),Z2654,Z2654⟩,⟨Z3465,(R Z7641 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5220 u60 60) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1887,(R Z6060 u94 94),Z1887,Z1887⟩,⟨(R Z2880 u40 40),(R Z6891 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3735,(R Z7809 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R (R Z5263 u84 84) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,Z6124,Z1977,Z1977⟩,⟨(R u49 Z2914 49),Z6945,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4857 u60 60) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R (R Z5370 u86 86) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2251,Z6446,Z2251,Z2251⟩,⟨(R u63 Z3128 63),Z7104,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5004 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1399,(R Z5584 u60 60),Z1399,Z1399⟩,⟨(R u49 Z2509 49),Z6668,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),(R Z7451 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z613 u108 108),Z5128,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5856,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6819 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3586,(R (R Z7689 u94 94) u98 98),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3866,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z793 79),(R Z5291 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2073 104),Z6166,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2986 u42 42) u60 60),Z6979,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R Z294 u86 86),Z4915,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1262,(R Z5407 u86 86),Z1262,Z1262⟩,⟨Z2330,Z6486,Z2330,Z2330⟩,⟨Z3194,(R Z7134 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z488,(R Z5034 u60 60),Z488,Z488⟩,⟨Z1447,Z5671,Z1447,Z1447⟩,⟨Z2541,Z6713,Z2541,Z2541⟩,⟨Z3359,(R Z7584 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z660 79),(R Z5155 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1799,Z5956,Z1799,Z1799⟩,⟨(R u38 Z2767 38),(R (R Z6843 u98 98) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3637,(R Z7731 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4734 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5316 u86 86) u96 96),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2107 u42 42),Z6286,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3007 106),(R Z6999 u98 98),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4936 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,(R Z5510 u96 96),Z1301,Z1301⟩,⟨(R u38 Z2362 38),(R Z6528 u94 94),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3228 u94 94),Z7330,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5062 u84 84) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1505,(R (R Z5745 u60 60) u96 96),Z1505,Z1505⟩,⟨(R u49 Z2610 49),Z6733,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R Z7624 u108 108),Z3432,Z3432⟩⟩,⟨⟨Z708,(R (R Z5196 u84 84) u86 86),Z708,Z708⟩,⟨Z1838,Z6020,Z1838,Z1838⟩,⟨(R u63 Z2826 63),(R Z6876 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3697,(R Z7763 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z185,(R Z4779 u84 84),Z185,Z185⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5348 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2189,(R Z6405 u94 94),Z2189,Z2189⟩,⟨Z3068,Z7036,Z3068,Z3068⟩⟩,⟨⟨(R u88 Z393 88),(R Z4968 u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1366,(R Z5549 u60 60),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6584 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z7411,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z581,(R Z5082 u86 86),Z581,Z581⟩,⟨Z1525,Z5782,Z1525,Z1525⟩,⟨Z2670,(R Z6783 u98 98),Z2670,Z2670⟩,⟨Z3505,(R (R Z7647 u98 98) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z736 15),(R Z5231 u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1918 u102 102),Z6072,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6899,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3756,Z7813,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R (R Z5267 u84 84) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2004 104),(R Z6132 u98 98),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2929 49),Z6962,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,(R Z5376 u86 86),Z1181,Z1181⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6454 u98 98),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u127 Z3153 127),(R Z7108 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5009 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1406,(R Z5607 u96 96),Z1406,Z1406⟩,⟨(R u49 Z2515 49),(R Z6680 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,Z7465,Z3319,Z3319⟩⟩,⟨⟨(R Z617 u108 108),(R Z5136 u60 60),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1736 u42 42),Z5861,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2733 113),(R (R Z6829 u94 94) u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,(R (R Z7695 u94 94) u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5301 u60 60) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6244,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z2990 u42 42),(R Z6983 u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4919 u60 60),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1282 u81 81),(R Z5411 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2342,(R (R Z6494 u94 94) u98 98),Z2342,Z2342⟩,⟨Z3198,Z7148,Z3198,Z3198⟩⟩,⟨⟨Z496,Z5047,Z496,Z496⟩,⟨Z1490,(R Z5711 u96 96),Z1490,Z1490⟩,⟨(R u49 Z2546 49),Z6719,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R Z7588 u98 98),Z3392,Z3392⟩⟩,⟨⟨Z683,Z5178,Z683,Z683⟩,⟨Z1815,Z5978,Z1815,Z1815⟩,⟨Z2775,(R Z6847 u98 98),Z2775,Z2775⟩,⟨Z3644,(R Z7739 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z155,Z4747,Z155,Z155⟩,⟨Z978,(R Z5328 u86 86),Z978,Z978⟩,⟨(R u106 Z2113 106),Z6302,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3013,(R Z7011 u108 108),Z3013,Z3013⟩⟩,⟨⟨Z364,(R Z4940 u86 86),Z364,Z364⟩,⟨Z1317,(R Z5530 u60 60),Z1317,Z1317⟩,⟨(R u106 Z2375 106),(R Z6540 u98 98),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3238 63),Z7341,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z5068 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1509,(R (R Z5750 u60 60) u96 96),Z1509,Z1509⟩,⟨(R u113 Z2624 113),(R Z6738 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,Z7628,Z3451,Z3451⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5202 u84 84) u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1854,Z6032,Z1854,Z1854⟩,⟨(R u127 Z2841 127),Z6881,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3706,(R Z7768 u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4788 u86 86) u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1075 u81 81),(R (R Z5352 u86 86) u96 96),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2214,(R Z6409 u98 98),Z2214,Z2214⟩,⟨Z3108,(R Z7058 u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4975,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1375,(R Z5564 u60 60),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6600,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7423 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z586,(R (R Z5086 u60 60) u86 86),Z586,Z586⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5786 u60 60),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2684,Z6790,Z2684,Z2684⟩,⟨Z3521,(R Z7655 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5236 u84 84) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R Z6084 u108 108),Z1923,Z1923⟩,⟨(R u104 Z2891 104),Z6920,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3761,(R Z7844 u108 108),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3767,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z749 79),(R (R Z5245 u60 60) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1933 38),Z6098,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u88 Z2900 88),Z6929,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z201 1),Z4816,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5361 u60 60) u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2236 u108 108),Z6420,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3119,(R Z7077 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z415 1),Z4981,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,Z5576,Z1390,Z1390⟩,⟨(R Z2476 u40 40),Z6624,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3273 63),(R (R Z7434 u94 94) u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z594,Z5111,Z594,Z594⟩,⟨(R Z1628 u24 24),Z5831,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2696 u84 84),Z6810,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3542,Z7665,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R Z5274 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,(R Z6150 u108 108),Z2029,Z2029⟩,⟨(R u113 Z2947 113),Z6970,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z261,(R Z4904 u84 84),Z261,Z261⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5381 u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2317,Z6464,Z2317,Z2317⟩,⟨(R u127 Z3165 127),(R (R Z7123 u94 94) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z480,Z5016,Z480,Z480⟩,⟨Z1424,(R Z5653 u96 96),Z1424,Z1424⟩,⟨(R u113 Z2526 113),Z6696,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,Z7488,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z634 15),(R Z5145 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,(R Z5869 u60 60),Z1783,Z1783⟩,⟨(R u113 Z2745 113),(R Z6835 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,(R Z7709 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4116 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5306 u84 84),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6254 u98 98),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u106 Z2997 106),(R Z6990 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4927 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1288,(R Z5416 u86 86),Z1288,Z1288⟩,⟨Z2348,(R Z6512 u94 94),Z2348,Z2348⟩,⟨Z3214,(R Z7165 u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u106 Z501 106),(R Z5054 u60 60),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1496 u94 94),(R Z5726 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6725,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3399,(R Z7594 u98 98),Z3399,Z3399⟩⟩,⟨⟨Z693,(R Z5188 u60 60),Z693,Z693⟩,⟨Z1822,(R Z5990 u98 98),Z1822,Z1822⟩,⟨(R (R Z2802 u86 86) u102 102),Z6859,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3672,(R Z7746 u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z163,(R Z4757 u96 96),Z163,Z163⟩,⟨Z1023,(R Z5337 u86 86),Z1023,Z1023⟩,⟨(R u106 Z2169 106),(R Z6330 u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3050 127),(R Z7027 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4947 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u82 Z1328 82),(R Z5537 u96 96),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2384,(R Z6558 u98 98),Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R Z7352 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5073 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1514,Z5767,Z1514,Z1514⟩,⟨(R u113 Z2636 113),Z6746,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R Z7637 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5207 u84 84) u86 86),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u38 Z1880 38),Z6054,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2852 127),Z6888,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3730,Z7795,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z753 79),(R (R Z5256 u60 60) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1943 38),Z6110,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6936 u98 98),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z225 65),Z4839,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R (R Z5367 u86 86) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,Z6436,Z2241,Z2241⟩,⟨(R Z3123 u108 108),(R Z7096 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4991 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z5581,Z1395,Z1395⟩,⟨(R u104 Z2494 104),Z6662,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3293 127),(R Z7444 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z605,Z5117,Z605,Z605⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5853,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z6816,Z2700,Z2700⟩,⟨Z3560,Z7685,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z788 79),(R Z5288 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2064 104),Z6160,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2956 113),Z6974,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z268,(R Z4910 u96 96),Z268,Z268⟩,⟨Z1236,(R Z5404 u86 86),Z1236,Z1236⟩,⟨Z2327,(R Z6476 u108 108),Z2327,Z2327⟩,⟨Z3182,(R Z7129 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R Z484 u42 42),Z5020,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5661 u60 60) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2531 113),Z6708,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3353,Z7577,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z648 79),Z5151,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1789,Z5874,Z1789,Z1789⟩,⟨(R u38 Z2756 38),(R Z6839 u98 98),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3620,(R (R Z7726 u94 94) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4685 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z941,(R (R Z5310 u60 60) u84 84),Z941,Z941⟩,⟨Z2102,Z6272,Z2102,Z2102⟩,⟨Z3004,(R (R Z6996 u98 98) u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z334 79),(R Z4933 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1295,Z5487,Z1295,Z1295⟩,⟨(R u38 Z2356 38),(R Z6522 u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3225 u94 94),Z7172,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z506,(R Z5059 u84 84),Z506,Z506⟩,⟨Z1502,(R Z5740 u96 96),Z1502,Z1502⟩,⟨Z2594,Z6729,Z2594,Z2594⟩,⟨Z3417,Z7609,Z3417,Z3417⟩⟩,⟨⟨Z697,(R (R Z5193 u84 84) u86 86),Z697,Z697⟩,⟨Z1832,Z6008,Z1832,Z1832⟩,⟨Z2806,Z6872,Z2806,Z2806⟩,⟨Z3684,(R (R Z7760 u98 98) u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z176,Z4767,Z176,Z176⟩,⟨Z1063,(R (R Z5341 u86 86) u96 96),Z1063,Z1063⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6344,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3061 127),Z7032,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4951 u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1341,(R Z5541 u96 96),Z1341,Z1341⟩,⟨(R u106 Z2393 106),(R Z6566 u98 98),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3254 127),(R Z7390 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z569,(R (R Z5077 u86 86) u96 96),Z569,Z569⟩,⟨Z1518,Z5778,Z1518,Z1518⟩,⟨Z2666,Z6777,Z2666,Z2666⟩,⟨Z3467,(R Z7642 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z731 15),(R Z5222 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,(R Z6062 u98 98),Z1911,Z1911⟩,⟨(R Z2881 u24 24),Z6893,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3738,(R Z7810 u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R (R Z5264 u84 84) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1998 u40 40),(R Z6126 u94 94),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2920 49),Z6959,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4858 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5371 u60 60) u86 86) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2260,Z6448,Z2260,Z2260⟩,⟨(R u63 Z3140 63),Z7105,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5006 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R Z5586 u60 60),Z1400,Z1400⟩,⟨(R u49 Z2511 49),Z6670,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3316 u96 96),(R Z7452 u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z614 u108 108),Z5130,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5858 u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6824 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3587,(R (R (R Z7692 u94 94) u98 98) u108 108),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z810 u96 96),(R Z5298 u84 84),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u104 Z2074 104),Z6168,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2987 u60 60),Z6980,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R Z295 u102 102),Z4916,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1264,(R Z5408 u86 86),Z1264,Z1264⟩,⟨Z2331,Z6488,Z2331,Z2331⟩,⟨Z3195,(R Z7135 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u106 Z489 106),Z5042,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1452,Z5699,Z1452,Z1452⟩,⟨(R u49 Z2542 49),Z6715,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,(R Z7585 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z669,Z5156,Z669,Z669⟩,⟨Z1812,Z5960,Z1812,Z1812⟩,⟨Z2768,(R Z6844 u98 98),Z2768,Z2768⟩,⟨Z3639,(R Z7732 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,(R Z4735 u86 86),Z139,Z139⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5317 u86 86),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2108 u42 42),Z6288,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3008 106),(R Z7000 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4937 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1304,(R Z5519 u60 60),Z1304,Z1304⟩,⟨(R u38 Z2363 38),(R Z6532 u94 94),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3229 u94 94),(R Z7332 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z524 15),(R Z5063 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1506,(R Z5747 u96 96),Z1506,Z1506⟩,⟨(R u113 Z2621 113),Z6735,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,(R Z7625 u108 108),Z3434,Z3434⟩⟩,⟨⟨Z710,(R (R (R Z5197 u84 84) u86 86) u96 96),Z710,Z710⟩,⟨(R Z1840 u40 40),Z6026,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u127 Z2834 127),(R Z6877 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3699,(R Z7764 u98 98),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4781 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5349 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2191,(R Z6406 u94 94),Z2191,Z2191⟩,⟨Z3099,Z7053,Z3099,Z3099⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4969,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1369,Z5550,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6588,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7413 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z583,(R Z5083 u86 86),Z583,Z583⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5783,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2671 u60 60),Z6784,(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3510,(R Z7648 u98 98),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5233 u60 60) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1919 u102 102),Z6078,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6900,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3758,Z7815,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R Z5269 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2006 104),Z6136,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2932 49),Z6965,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,(R Z4866 u60 60),Z244,Z244⟩,⟨(R u88 Z1218 88),(R Z5377 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6456 u98 98),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u127 Z3154 127),Z7110,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5010 u60 60) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1408,Z5613,Z1408,Z1408⟩,⟨(R u49 Z2518 49),(R Z6682 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z7480 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z618,Z5137,Z618,Z618⟩,⟨Z1765,(R Z5862 u60 60),Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R Z6830 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3598,(R (R Z7696 u94 94) u98 98),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5302 u84 84),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6246,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z2991 u42 42) u60 60),(R Z6984 u94 94),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4921 u84 84) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1283 u81 81),(R Z5412 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2343,(R (R Z6496 u94 94) u98 98),Z2343,Z2343⟩,⟨Z3200,Z7149,Z3200,Z3200⟩⟩,⟨⟨Z497,(R Z5049 u60 60),Z497,Z497⟩,⟨Z1492,(R Z5712 u96 96),Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R Z6720 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,(R Z7589 u98 98),Z3393,Z3393⟩⟩,⟨⟨Z688,Z5179,Z688,Z688⟩,⟨Z1817,Z5980,Z1817,Z1817⟩,⟨Z2781,(R Z6851 u108 108),Z2781,Z2781⟩,⟨Z3647,(R Z7740 u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z158,(R Z4749 u60 60),Z158,Z158⟩,⟨Z979,(R (R Z5329 u86 86) u96 96),Z979,Z979⟩,⟨(R u106 Z2115 106),(R Z6308 u94 94),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3018,Z7012,Z3018,Z3018⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4941 u86 86) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1318,Z5531,Z1318,Z1318⟩,⟨Z2377,(R Z6546 u98 98),Z2377,Z2377⟩,⟨(R u63 Z3241 63),(R (R Z7343 u94 94) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z5069 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1510,(R Z5751 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2632 113),Z6739,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z7630,Z3452,Z3452⟩⟩,⟨⟨Z719,(R (R Z5203 u84 84) u86 86),Z719,Z719⟩,⟨(R u104 Z1863 104),Z6038,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2846 127),Z6882,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,(R Z7788 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4789 u86 86),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1084,(R Z5353 u86 86),Z1084,Z1084⟩,⟨Z2229,(R Z6410 u98 98),Z2229,Z2229⟩,⟨Z3110,Z7070,Z3110,Z3110⟩⟩,⟨⟨Z406,Z4976,Z406,Z406⟩,⟨Z1376,Z5572,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6612 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7424 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z589,(R Z5087 u86 86),Z589,Z589⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5787,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2687,Z6791,Z2687,Z2687⟩,⟨Z3524,Z7657,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z745 79),(R Z5237 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1929 38),Z6088,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u88 Z2892 88),(R Z6921 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3762,(R Z7846 u108 108),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3771,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z750 79),(R Z5246 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1934 38),Z6100,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6930,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z211 1),Z4820,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1129,(R Z5362 u86 86),Z1129,Z1129⟩,⟨(R Z2237 u108 108),Z6428,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3120 u108 108),Z7078,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),Z4987,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1392,Z5577,Z1392,Z1392⟩,⟨Z2477,Z6628,Z2477,Z2477⟩,⟨(R u63 Z3274 63),(R (R Z7439 u94 94) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z599,(R Z5113 u60 60),Z599,Z599⟩,⟨Z1629,Z5832,Z1629,Z1629⟩,⟨(R Z2697 u84 84),Z6812,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3553,(R Z7679 u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z768 15),(R (R Z5275 u60 60) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2061 104),(R Z6152 u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2952 113),(R Z6971 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4905 u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5393 u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2318,Z6470,Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7125 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z481 u42 42),Z5017,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1430,(R Z5655 u96 96),Z1430,Z1430⟩,⟨(R u113 Z2527 113),Z6700,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R Z7567 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5146 u60 60) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1786,Z5870,Z1786,Z1786⟩,⟨Z2750,(R Z6836 u94 94),Z2750,Z2750⟩,⟨Z3617,(R Z7710 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4125 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z917,(R Z5307 u84 84),Z917,Z917⟩,⟨Z2083,(R Z6256 u98 98),Z2083,Z2083⟩,⟨(R u106 Z3001 106),(R Z6991 u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4929 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1291,(R (R Z5417 u60 60) u86 86),Z1291,Z1291⟩,⟨(R u38 Z2350 38),(R (R Z6514 u94 94) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3217,Z7167,Z3217,Z3217⟩⟩,⟨⟨(R u106 Z503 106),Z5055,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1497 u94 94),(R Z5728 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2572 113),(R Z6726 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3405,(R Z7595 u98 98),Z3405,Z3405⟩⟩,⟨⟨Z694,(R Z5190 u60 60),Z694,Z694⟩,⟨Z1826,(R Z5992 u98 98),Z1826,Z1826⟩,⟨(R (R Z2803 u86 86) u102 102),Z6860,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3680,(R Z7747 u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z164,Z4758,Z164,Z164⟩,⟨Z1044,(R (R Z5338 u60 60) u86 86),Z1044,Z1044⟩,⟨(R u106 Z2172 106),Z6336,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3051 127),(R Z7028 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4948 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u82 Z1329 82),(R Z5538 u96 96),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u106 Z2386 106),(R Z6560 u98 98),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3251 127),(R Z7360 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5074 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1515,Z5774,Z1515,Z1515⟩,⟨Z2645,(R Z6768 u94 94),Z2645,Z2645⟩,⟨Z3462,(R (R Z7638 u94 94) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z726 15),(R Z5210 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨Z2859,Z6889,Z2859,Z2859⟩,⟨Z3732,Z7796,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z754 79),(R (R Z5258 u84 84) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1944 38),Z6120,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6941 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4849 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R (R Z5368 u86 86) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2247,Z6440,Z2247,Z2247⟩,⟨Z3124,(R Z7097 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),(R Z5000 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1396,(R Z5582 u60 60),Z1396,Z1396⟩,⟨(R u104 Z2495 104),Z6664,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3295 127),(R Z7445 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z608,(R Z5125 u60 60),Z608,Z608⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5854,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),Z6817,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,Z7687,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z789 79),(R Z5289 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2065 104),Z6162,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2958 113),(R Z6977 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z275,Z4911,Z275,Z275⟩,⟨Z1259,(R Z5405 u86 86),Z1259,Z1259⟩,⟨Z2328,Z6480,Z2328,Z2328⟩,⟨Z3188,(R (R Z7132 u98 98) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R Z485 u42 42),Z5030,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5662 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2534 113),Z6710,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3355,(R (R Z7578 u94 94) u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z656 79),Z5152,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1791,Z5930,Z1791,Z1791⟩,⟨(R u38 Z2761 38),(R Z6840 u98 98),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3632,(R Z7728 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4713 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,(R Z5311 u84 84),Z960,Z960⟩,⟨(R Z2104 u42 42),(R Z6276 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3005 106),(R Z6997 u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4934 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1298,(R Z5497 u60 60),Z1298,Z1298⟩,⟨(R u38 Z2357 38),(R Z6524 u94 94),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3226 u94 94),Z7305,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z512,(R Z5060 u84 84),Z512,Z512⟩,⟨Z1503,(R (R Z5741 u60 60) u96 96),Z1503,Z1503⟩,⟨(R u49 Z2597 49),Z6730,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,Z7610,Z3418,Z3418⟩⟩,⟨⟨Z704,(R (R Z5194 u84 84) u86 86),Z704,Z704⟩,⟨Z1833,(R Z6012 u108 108),Z1833,Z1833⟩,⟨(R u63 Z2814 63),Z6873,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,(R (R Z7761 u98 98) u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4768 u84 84) u86 86),Z178,Z178⟩,⟨Z1064,(R Z5342 u86 86),Z1064,Z1064⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6348,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3062 127),Z7034,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4964 u60 60),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1343,Z5545,Z1343,Z1343⟩,⟨(R Z2398 u102 102),(R Z6568 u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3255 127),Z7395,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z579,(R Z5078 u86 86),Z579,Z579⟩,⟨Z1519,Z5779,Z1519,Z1519⟩,⟨(R Z2668 u60 60),Z6781,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3498,(R Z7643 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5224 u84 84) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,(R Z6064 u98 98),Z1912,Z1912⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6896 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3739,(R Z7811 u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R (R Z5265 u84 84) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),(R Z6128 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),(R Z6960 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4862,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R (R Z5372 u86 86) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z6450 u94 94),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u127 Z3151 127),Z7106,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5007 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,(R Z5598 u96 96),Z1402,Z1402⟩,⟨(R u49 Z2513 49),Z6672,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3317,Z7458,Z3317,Z3317⟩⟩,⟨⟨(R Z615 u108 108),Z5134,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5859,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z6826,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3589,(R (R Z7693 u94 94) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3874,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5299 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2075 104),Z6234,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2988 u42 42) u60 60),Z6981,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4917,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1265,(R Z5409 u86 86),Z1265,Z1265⟩,⟨Z2339,Z6490,Z2339,Z2339⟩,⟨Z3196,(R Z7136 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z491,(R Z5045 u60 60),Z491,Z491⟩,⟨Z1455,(R Z5707 u60 60),Z1455,Z1455⟩,⟨(R u49 Z2543 49),Z6716,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,(R Z7586 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z671,(R Z5170 u60 60),Z671,Z671⟩,⟨Z1813,Z5966,Z1813,Z1813⟩,⟨(R u38 Z2769 38),(R Z6845 u98 98),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3641,(R (R Z7736 u98 98) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,(R Z4740 u96 96),Z141,Z141⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5323 u86 86),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u106 Z2110 106),Z6290,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3009,(R Z7004 u108 108),Z3009,Z3009⟩⟩,⟨⟨Z349,(R Z4938 u86 86),Z349,Z349⟩,⟨Z1307,(R Z5521 u96 96),Z1307,Z1307⟩,⟨Z2364,(R Z6536 u98 98),Z2364,Z2364⟩,⟨(R u63 Z3232 63),(R Z7333 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5065 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,(R (R Z5748 u60 60) u96 96),Z1507,Z1507⟩,⟨(R u113 Z2622 113),Z6736,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3436,(R Z7626 u108 108),Z3436,Z3436⟩⟩,⟨⟨Z712,(R (R Z5198 u84 84) u86 86),Z712,Z712⟩,⟨(R u104 Z1850 104),Z6028,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2837 127),Z6879,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3703,(R Z7766 u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4782 u60 60) u84 84),Z189,Z189⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5350 u60 60) u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2198,(R Z6407 u94 94),Z2198,Z2198⟩,⟨Z3101,Z7055,Z3101,Z3101⟩⟩,⟨⟨(R u88 Z396 88),Z4971,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1370,Z5560,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6592,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z7421,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z584,(R Z5084 u86 86),Z584,Z584⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5784 u60 60),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2678,Z6785,Z2678,Z2678⟩,⟨Z3517,(R Z7649 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z742 79),(R Z5234 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1920 u102 102),Z6080,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2886,Z6917,Z2886,Z2886⟩,⟨Z3759,Z7816,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3830,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z764 15),(R Z5271 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2007 104),Z6140,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2940 113),Z6967,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,Z4867,Z247,Z247⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5378 u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2295,Z6458,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z7116,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R Z5011 u96 96),Z459,Z459⟩,⟨Z1411,(R Z5615 u60 60),Z1411,Z1411⟩,⟨(R u49 Z2522 49),(R Z6684 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3323,(R Z7481 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z621 15),(R Z5138 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1770,(R Z5864 u60 60),Z1770,Z1770⟩,⟨(R u113 Z2739 113),(R Z6831 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3613,(R (R Z7700 u94 94) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z5303 u84 84),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6248,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2992,(R (R Z6987 u94 94) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),(R Z4923 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1285 u81 81),(R (R Z5413 u60 60) u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2344,(R Z6500 u94 94),Z2344,Z2344⟩,⟨Z3201,Z7150,Z3201,Z3201⟩⟩,⟨⟨(R u106 Z498 106),Z5051,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1493,(R Z5713 u96 96),Z1493,Z1493⟩,⟨(R u49 Z2549 49),(R Z6721 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,(R Z7591 u98 98),Z3394,Z3394⟩⟩,⟨⟨Z689,(R Z5181 u60 60),Z689,Z689⟩,⟨Z1818,Z5984,Z1818,Z1818⟩,⟨Z2790,Z6853,Z2790,Z2790⟩,⟨Z3649,(R (R Z7743 u98 98) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z159,Z4750,Z159,Z159⟩,⟨Z980,(R Z5330 u86 86),Z980,Z980⟩,⟨(R u106 Z2116 106),(R Z6310 u98 98),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3037 63),Z7013,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4942 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u82 Z1322 82),(R Z5532 u96 96),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2378,(R Z6548 u98 98),Z2378,Z2378⟩,⟨(R u63 Z3247 63),(R (R Z7348 u94 94) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z5070 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1511,(R (R Z5752 u60 60) u96 96),Z1511,Z1511⟩,⟨(R u113 Z2633 113),Z6740,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,Z7632,Z3455,Z3455⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5204 u84 84) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6040,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u127 Z2847 127),Z6883,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3725,(R Z7789 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z4795 u86 86),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1085,(R Z5355 u86 86),Z1085,Z1085⟩,⟨Z2230,(R Z6411 u98 98),Z2230,Z2230⟩,⟨Z3112,(R Z7071 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z408 1),(R Z4977 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,Z5573,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6616,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7429 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z590,Z5103,Z590,Z590⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5788 u60 60),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2690,Z6792,Z2690,Z2690⟩,⟨Z3525,Z7658,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z746 79),(R Z5242 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1930 38),Z6092,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6922 u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3763,(R Z7847 u108 108),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29940 ok29940)
