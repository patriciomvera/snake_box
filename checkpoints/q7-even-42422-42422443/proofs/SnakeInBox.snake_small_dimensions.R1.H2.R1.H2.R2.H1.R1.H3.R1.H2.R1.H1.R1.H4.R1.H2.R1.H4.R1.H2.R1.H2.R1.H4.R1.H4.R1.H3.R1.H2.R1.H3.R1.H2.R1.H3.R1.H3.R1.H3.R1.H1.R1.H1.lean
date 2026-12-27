import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s28967 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 1044926379994726438) (lf 90117)) (node (lf 2214797329) (lf 9298077831044803428376) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020455122562727954) (lf 1044940126038065160) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515448) (lf 972858892499451912) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 684626317392527492) (lf 112163272884264) (lf 909824986230341682) (lf 684626317392527492)) (node (lf 16040452239) (lf 100062001020968) (lf 16040452239) (lf 16040452239)) (node (lf 138553297830044) (lf 1044940126843371540) (lf 138553297830044) (lf 138553297830044)) (node (lf 115457138689183988937637950) (lf 8560199052099731406856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10134659219) (lf 927848738507571264) (lf 1044956072983199812) (lf 10134659219)) (node (lf 136351858475160) (lf 12885590080) (lf 136351858475160) (lf 136351858475160)) (node (lf 1908841) (lf 122610311905330) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 1098989367538040844) (lf 3490077) (lf 3490077))) (node (node (lf 6789122479188201341064) (lf 79171279978512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7046995977) (lf 8855401037858544992332) (lf 7046995977) (lf 7046995977)) (node (lf 1657395039200706664) (lf 1044946171204460618) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3440975) (lf 1044953870738718740) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1204363) (lf 107212047712272) (lf 7748515307749944885286) (lf 1204363)) (node (lf 352291) (lf 85767544438812) (lf 352291) (lf 352291)) (node (lf 1761367) (lf 105014500835340) (lf 1761367) (lf 1761367)) (node (lf 141303956185305) (lf 1098953083654012936) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 42333143932939) (lf 927848737299611694) (lf 7748515317645549535288) (lf 42333143932939)) (node (lf 11289668611578869858322) (lf 117653516222504) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 942181) (lf 14497079332) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 9003056017858387312648) (lf 8658067553) (lf 8658067553))) (node (node (lf 83418980732527781374738436) (lf 1080976073842098252) (lf 127557845188678) (lf 83418980732527781374738436)) (node (lf 2072769) (lf 14362083414) (lf 2072769) (lf 2072769)) (node (lf 136355080093924) (lf 105015709368376) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162411) (lf 81368558370836) (lf 3162411) (lf 3162411))) (node (node (lf 14698127515) (lf 819734303461523472) (lf 14698127515) (lf 14698127515)) (node (lf 120410282221707) (lf 131948912312404) (lf 120410282221707) (lf 120410282221707)) (node (lf 7718199347) (lf 14967079128) (lf 7718199347) (lf 7718199347)) (node (lf 3391835) (lf 91266713174052) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 1135014318145765392) (lf 1044956070969933862) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 864776896805077020) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 136354006220952) (lf 14497079308) (lf 136354006220952) (lf 136354006220952)) (node (lf 16980599019) (lf 1044909887320309768) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301985295) (lf 13691805772) (lf 972892980581646392) (lf 5301985295)) (node (lf 101717107957911) (lf 131953073193006) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925283) (lf 860288695038050342) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 14764245004) (lf 3219847) (lf 3219847))) (node (node (lf 10268893319) (lf 138551552344148) (lf 120959835930698) (lf 10268893319)) (node (lf 11806492703664705568800) (lf 963870382258569270) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68726792429645) (lf 1044957722250641476) (lf 68726792429645) (lf 68726792429645)) (node (lf 3359035) (lf 81371108556820) (lf 3359035) (lf 3359035))) (node (node (lf 14832378013) (lf 963849491537641488) (lf 14832378013) (lf 14832378013)) (node (lf 13758980293) (lf 127556167467103) (lf 13758980293) (lf 13758980293)) (node (lf 68727329300565) (lf 134155385667700) (lf 68727329300565) (lf 68727329300565)) (node (lf 3309923) (lf 107756837699620) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208351879) (lf 878301993364799516) (lf 127550328717354) (lf 11208351879)) (node (lf 57728185999397) (lf 95663954444328) (lf 57728185999397) (lf 57728185999397)) (node (lf 138003407855771) (lf 1004403881905946644) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599005) (lf 9002839845076273135624) (lf 16980599005) (lf 16980599005))) (node (node (lf 1224996691971784712) (lf 918841538581725238) (lf 118760409710660) (lf 1224996691971784712)) (node (lf 66524816023607) (lf 1116988373153349678) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443580645) (lf 105015708942378) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 120958627545100) (lf 3408145) (lf 3408145))) (node (node (lf 84122774184073) (lf 83572547584016) (lf 134155184308340) (lf 84122774184073)) (node (lf 6778691653) (lf 963875879145603136) (lf 6778691653) (lf 6778691653)) (node (lf 16175194319) (lf 14967078982) (lf 16175194319) (lf 16175194319)) (node (lf 3342661) (lf 972885281584218132) (lf 3342661) (lf 3342661))) (node (node (lf 1564833) (lf 783709903683698712) (lf 1564833) (lf 1564833)) (node (lf 16107815116) (lf 882780300131205128) (lf 16107815116) (lf 16107815116)) (node (lf 8121147447) (lf 909801896485683208) (lf 8121147447) (lf 8121147447)) (node (lf 3539313) (lf 111057922768932) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 155659) (lf 3506557) (lf 7748434242956652068902) (lf 155659)) (node (lf 6509830161) (lf 1080947480969510936) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970954113218) (lf 74774039224328) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554793) (lf 9002677715489687502856) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 83572548509828) (lf 119859854393384) (lf 8560199075189475590194) (lf 83572548509828)) (node (lf 1433745) (lf 105558753935400) (lf 1433745) (lf 1433745)) (node (lf 778327) (lf 122605479493652) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 990907375869902856) (lf 2105567) (lf 2105567))) (node (node (lf 12013723795) (lf 1080969474624847936) (lf 9003056050843736145988) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 131954281152576) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047274537) (lf 882806688410271800) (lf 7047274537) (lf 7047274537)) (node (lf 3440927) (lf 127557845188620) (lf 3440927) (lf 3440927))) (node (node (lf 7969822190145161576584) (lf 7084333429808762830864) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1663051) (lf 1135019264605683788) (lf 1663051) (lf 1663051)) (node (lf 17248952553) (lf 1098989367538212938) (lf 17248952553) (lf 17248952553)) (node (lf 3195219) (lf 1098999265290518548) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1597587) (lf 13087408144) (lf 945847186716409894) (lf 1597587)) (node (lf 1315073083908046852) (lf 7527055294175667142684) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12618104422856248672278) (lf 105015708942348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302812360920) (lf 747672309632122888) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 9887580933094851559428) (lf 1080971124630487086) (lf 882806689282687032) (lf 9887580933094851559428)) (node (lf 1089973376620322978) (lf 117654187327528) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 106994141370981130044981282) (lf 14764728356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 828743699054886924) (lf 8658034753) (lf 8658034753))) (node (node (lf 86321931657349) (lf 963883583041880142) (lf 14764834886) (lf 86321931657349)) (node (lf 1564735) (lf 16643981408) (lf 1564735) (lf 1564735)) (node (lf 7449976939) (lf 122608700407876) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 1044916484390027284) (lf 3506479) (lf 3506479))) (node (node (lf 8043618171440365453450) (lf 7600923328666862616592) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129206509461643) (lf 1080981565830070358) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662515) (lf 14497079404) (lf 16443662515) (lf 16443662515)) (node (lf 3318163) (lf 127550328487972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 107762072748165) (lf 878301993096364056) (lf 1098969576329019430) (lf 107762072748165)) (node (lf 819750800901554310) (lf 8855355975473992138780) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1794139) (lf 14967078924) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 7748434226463977652232) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892722831) (lf 1597524) (lf 120960776077368) (lf 13892722831)) (node (lf 100617327796375) (lf 7600896323561772761134) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929278100447367282850) (lf 1004410480183771174) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 828753594659684364) (lf 3293443) (lf 3293443))) (node (node (lf 14429642899) (lf 1135024766928781398) (lf 120960776290386) (lf 14429642899)) (node (lf 12953526433) (lf 1135007169977778230) (lf 12953526433) (lf 12953526433)) (node (lf 13429788191944845590604) (lf 1098986074036666436) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3350935) (lf 7748434233061047418900) (lf 3350935) (lf 3350935))) (node (node (lf 270351) (lf 702645107438092312) (lf 270351) (lf 270351)) (node (lf 120960038027460) (lf 860268901815189512) (lf 120960038027460) (lf 120960038027460)) (node (lf 13724936101522781798484) (lf 1099005865245966440) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3228009) (lf 120959432949796) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1140924423) (lf 963877533110681628) (lf 1099005860212703274) (lf 1140924423)) (node (lf 10920940888539839889416) (lf 13690830888) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 9224371956933029675162) (lf 81368558592020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549853) (lf 990899679288393736) (lf 16980549853) (lf 16980549853))) (node (node (lf 10805715081) (lf 107214598307894) (lf 1098986069003124804) (lf 10805715081)) (node (lf 35737953443865) (lf 112162400469046) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892455) (lf 14965850154) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 118760409694220) (lf 3522833) (lf 3522833))) (node (node (lf 119307280507017) (lf 684626314640162832) (lf 127558113656936) (lf 119307280507017)) (node (lf 112163408068740) (lf 8855401031261475225664) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040911055) (lf 14966161478) (lf 16040911055) (lf 16040911055)) (node (lf 3293511) (lf 909808493555925012) (lf 3293511) (lf 3293511))) (node (node (lf 1564827) (lf 10201235480) (lf 1564827) (lf 1564827)) (node (lf 16107815056) (lf 909832137216704520) (lf 16107815056) (lf 16107815056)) (node (lf 16712130791) (lf 1044909887320064008) (lf 16712130791) (lf 16712130791)) (node (lf 3309941) (lf 14765719588) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 828753595599355942) (lf 1138821)) (node (lf 12953329821) (lf 981868288093667352) (lf 12953329821) (lf 12953329821)) (node (lf 8929206034056095482002) (lf 1098953083654496264) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 882780298319003656) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5033271307) (lf 138551552344104) (lf 9002956961756329164850) (lf 5033271307)) (node (lf 1581201) (lf 1116998268757737512) (lf 1581201) (lf 1581201)) (node (lf 1827023) (lf 107764957872164) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 120960775684104) (lf 2056383) (lf 2056383))) (node (node (lf 14161436819) (lf 112155823800355) (lf 1044946171204288582) (lf 14161436819)) (node (lf 16845856923) (lf 13690994764) (lf 16845856923) (lf 16845856923)) (node (lf 7584161833) (lf 122607895101496) (lf 7584161833) (lf 7584161833)) (node (lf 3195173) (lf 14764834828) (lf 3195173) (lf 3195173))) (node (node (lf 1946378251) (lf 9664364560) (lf 1946378251) (lf 1946378251)) (node (lf 99740291233317385855918146) (lf 963883576398102606) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1990771) (lf 120960372695122) (lf 1990771) (lf 1990771)) (node (lf 3424597) (lf 91262283989028) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 918823943845543952) (lf 8560199068592405823526) (lf 1409359877)) (node (lf 1315106069256880132) (lf 10469670940) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1108007568621101266) (lf 107758515421196) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302006923448) (lf 8560036922513145774088) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 9887797112474035109892) (lf 12214362166) (lf 118759604404280) (lf 9887797112474035109892)) (node (lf 1499191) (lf 138546787385384) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 127558314950692) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 1044916484389896204) (lf 17249050873) (lf 17249050873))) (node (node (lf 83572884127876) (lf 1080977173353726030) (lf 134148204101702) (lf 83572884127876)) (node (lf 516143) (lf 138555109113976) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 945863680263340100) (lf 7181262891) (lf 7181262891)) (node (lf 3309875) (lf 6567788569145960087572) (lf 3309875) (lf 3309875))) (node (node (lf 10477894764999764770828) (lf 9150449830861283524624) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8634058123378647646346) (lf 1117024657037197408) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315699) (lf 127558114336872) (lf 16846315699) (lf 16846315699)) (node (lf 3473761) (lf 882806686598234148) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2617319431) (lf 963877532842246168) (lf 882806686598234154) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 1134992876326518812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510733439179) (lf 7248535564) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 7231952413996934955016) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892706439) (lf 1597536) (lf 1044956072177893432) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 918829987938271278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258181) (lf 122610311807014) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 1098969576328445964) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 131952334995552) (lf 1044956073922723922) (lf 1253401)) (node (lf 581699) (lf 8043699256020504772672) (lf 581699) (lf 581699)) (node (lf 7584211047) (lf 122609103093830) (lf 7584211047) (lf 7584211047)) (node (lf 3473729) (lf 828743699994705940) (lf 3473729) (lf 3473729))) (node (node (lf 778267) (lf 702645111196188696) (lf 778267) (lf 778267)) (node (lf 16040714443) (lf 122604673597448) (lf 16040714443) (lf 16040714443)) (node (lf 1135043461982863588) (lf 666607512983797768) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3309933) (lf 115454224416804) (lf 3309933) (lf 3309933)))) (node (node (node (lf 22541666230281) (lf 107214061027368) (lf 9002839868166017318962) (lf 22541666230281)) (node (lf 10994736874783047434250) (lf 14630469672) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510733389981) (lf 909808494965243924) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056879) (lf 909801896486158344) (lf 1056879) (lf 1056879))) (node (node (lf 1204243) (lf 927848738104918074) (lf 9002920942854914785348) (lf 1204243)) (node (lf 11511308765289750265880) (lf 131953610063926) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7047274535) (lf 14967078954) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 115454224416780) (lf 3326229) (lf 3326229))) (node (node (lf 119307817394325) (lf 702640712344371216) (lf 119307817394325) (lf 119307817394325)) (node (lf 5839118407) (lf 927853679062138956) (lf 5839118407) (lf 5839118407)) (node (lf 1974385) (lf 134155384815686) (lf 1974385) (lf 1974385)) (node (lf 3162443) (lf 81371108786196) (lf 3162443) (lf 3162443))) (node (node (lf 1826967) (lf 819738700702728216) (lf 1826967) (lf 1826967)) (node (lf 63227757764691) (lf 945830694914506760) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880247) (lf 6124985639985762959368) (lf 16577880247) (lf 16577880247)) (node (lf 3424633) (lf 127558113624100) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138823) (lf 13086556195) (lf 828753598149492774) (lf 1138823)) (node (lf 864779649611399312) (lf 10469310492) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 64327135043605) (lf 122605478772748) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 118756382900232) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13624369291) (lf 13087653934) (lf 9003056040948131495986) (lf 13624369291)) (node (lf 131954281660560) (lf 1080976068271767592) (lf 131954281660560) (lf 131954281660560)) (node (lf 1585337444088922144) (lf 6375915556) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1958079) (lf 1044956068956667912) (lf 1958079) (lf 1958079))) (node (node (lf 46731190509587) (lf 981896874993221667) (lf 1044950569250865222) (lf 46731190509587)) (node (lf 1532061) (lf 14630469716) (lf 1532061) (lf 1532061)) (node (lf 136905372803301) (lf 120958627602488) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326245) (lf 747678904554389524) (lf 3326245) (lf 3326245))) (node (node (lf 6107389979) (lf 131951059927056) (lf 6107389979) (lf 6107389979)) (node (lf 120410416455883) (lf 981902372551442516) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986896979) (lf 1044957723190165586) (lf 7986896979) (lf 7986896979)) (node (lf 3473751) (lf 945847186716147748) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483134469) (lf 981891930814890000) (lf 9002956955159259398182) (lf 2483134469)) (node (lf 56628003282983) (lf 7084369465202851627036) (lf 56628003282983) (lf 56628003282983)) (node (lf 1108007568553951382) (lf 14965850124) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 882780298319052808) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140973575) (lf 12885426211) (lf 1098979471933358136) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 105564793733166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892547) (lf 134148203995172) (lf 1892547) (lf 1892547)) (node (lf 1157563659344281792) (lf 107756703219724) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 3691192343) (lf 13087014996) (lf 1044953874362597450) (lf 3691192343)) (node (lf 1564847) (lf 918834385984782390) (lf 1564847) (lf 1564847)) (node (lf 68727060930667) (lf 120959433171012) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506487) (lf 8560036929110215540756) (lf 3506487) (lf 3506487))) (node (node (lf 121506572230805) (lf 7896134284241535614992) (lf 121506572230805) (lf 121506572230805)) (node (lf 42336231399437) (lf 14965850175) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528306159701) (lf 14764834911) (lf 66528306159701) (lf 66528306159701)) (node (lf 3162467) (lf 120958627545124) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4765048839) (lf 107212853018652) (lf 107756837699626) (lf 4765048839)) (node (lf 31338833174537) (lf 11677319208) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510733373595) (lf 81370236092436) (lf 121510733373595) (lf 121510733373595)) (node (lf 1711436586065756268) (lf 972878683709046792) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 9346855575561) (lf 16912769148) (lf 9003056044246666379320) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 927837187193028654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693605) (lf 91266713640998) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 882806686598234124) (lf 3244301) (lf 3244301))) (node (node (lf 31337759285257) (lf 138551552344160) (lf 9003056058540317540434) (lf 31337759285257)) (node (lf 1663171) (lf 9298077853035035983936) (lf 1663171) (lf 1663171)) (node (lf 7449927727) (lf 14496292934) (lf 7449927727) (lf 7449927727)) (node (lf 3178821) (lf 990893083023835156) (lf 3178821) (lf 3178821))) (node (node (lf 86441664369572614215221262) (lf 918817891967893528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16174932173) (lf 860285394489851912) (lf 16174932173) (lf 16174932173)) (node (lf 138555110105316) (lf 801715503818178568) (lf 138555110105316) (lf 138555110105316)) (node (lf 3441009) (lf 134148203790372) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79790579942186610048679940) (lf 1597480) (lf 972885283597484082) (lf 79790579942186610048679940)) (node (lf 11142328850567594852366) (lf 16912449576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510666272924) (lf 120959098060820) (lf 121510666272924) (lf 121510666272924)) (node (lf 1007711) (lf 1044909887320539144) (lf 1007711) (lf 1007711))) (node (node (lf 5570207763) (lf 1116999922454822970) (lf 120960776175684) (lf 5570207763)) (node (lf 136902151184537) (lf 12483035194) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638257831) (lf 1004410480989077554) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 134148203790348) (lf 3490073) (lf 3490073))) (node (node (lf 101715631349897) (lf 819734300642836496) (lf 101715631349897) (lf 101715631349897)) (node (lf 98531217821735768159698950) (lf 112156629172300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577380161132323242088) (lf 120959836610634) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342667) (lf 972892978165727252) (lf 3342667) (lf 3342667))) (node (node (lf 2214830105) (lf 864774697781821464) (lf 2214830105) (lf 2214830105)) (node (lf 50033618214931) (lf 122610043125768) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 7231790284410349322248) (lf 2039929) (lf 2039929)) (node (lf 3539321) (lf 134148204101668) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 1098969576328478758) (lf 155653)) (node (lf 4362346521) (lf 7896134288639582126104) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020456222074355730) (lf 1044909887320743944) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872496543863466164280) (lf 990873291008933896) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 79174032212100) (lf 113262784528424) (lf 945853783786176562) (lf 79174032212100)) (node (lf 131403384938639) (lf 1080963973643681832) (lf 131403384938639) (lf 131403384938639)) (node (lf 1826911) (lf 1044916484390510612) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 909801898767892488) (lf 2105595) (lf 2105595))) (node (node (lf 10403094675) (lf 963875884313002048) (lf 120959433277508) (lf 10403094675)) (node (lf 1116998273120780440) (lf 117660629778496) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66528037642343) (lf 1044940128856637490) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522845) (lf 120960372588556) (lf 3522845) (lf 3522845))) (node (node (lf 7969714099905612644488) (lf 1116971880478474256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 180326886850628) (lf 981896875395989580) (lf 180326886850628) (lf 180326886850628)) (node (lf 16175194345) (lf 1044957722653294666) (lf 16175194345) (lf 16175194345)) (node (lf 3457359) (lf 118757188796436) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335435) (lf 878297594512916496) (lf 972885282792177702) (lf 1335435)) (node (lf 417827) (lf 85768349745180) (lf 417827) (lf 417827)) (node (lf 65426781003847) (lf 122606686879756) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956185273) (lf 747672307753074696) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15944059559941) (lf 107214061338670) (lf 972885284000137272) (lf 15944059559941)) (node (lf 11289920813158002606098) (lf 6443139112) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 876647) (lf 14496292900) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 1098953083654602760) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182981044251920580612) (lf 1117004868713644108) (lf 14496399430) (lf 10182981044251920580612)) (node (lf 16980123805) (lf 131955757547606) (lf 16980123805) (lf 16980123805)) (node (lf 136355549880550) (lf 1098983324787834936) (lf 136355549880550) (lf 136355549880550)) (node (lf 3309867) (lf 945837291111481364) (lf 3309867) (lf 3309867))) (node (node (lf 12550627475) (lf 9150404794865009737744) (lf 12550627475) (lf 12550627475)) (node (lf 129206375243915) (lf 138546787385428) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577896691) (lf 127557845901416) (lf 16577896691) (lf 16577896691)) (node (lf 3473755) (lf 1098969576328445988) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000343173) (lf 107212584583192) (lf 1098999266498478118) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 9150449837458353291292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 136354006220952) (lf 14496292876) (lf 136354006220952) (lf 136354006220952)) (node (lf 16980599003) (lf 6789203534629336137736) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956875) (lf 13826023502) (lf 990907379091128376) (lf 9731956875)) (node (lf 135802102669491) (lf 136351119769646) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990851) (lf 1004403883113906214) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 127550328438796) (lf 3227907) (lf 3227907))) (node (node (lf 12282175639) (lf 981902379597906006) (lf 1044946171472969802) (lf 12282175639)) (node (lf 1441222253865320480) (lf 981884780768084022) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13429788193594314408036) (lf 107764958199876) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391803) (lf 1098959680723828756) (lf 3391803) (lf 3391803))) (node (node (lf 14832345237) (lf 981863890047156240) (lf 14832345237) (lf 14832345237)) (node (lf 14832738507) (lf 105012487356424) (lf 14832738507) (lf 14832738507)) (node (lf 13724936103172250681444) (lf 127556167499880) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3342691) (lf 909834881834975268) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208417415) (lf 878304192388087836) (lf 118760812396586) (lf 11208417415)) (node (lf 57727112224777) (lf 12214255656) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003407790235) (lf 882810540257738772) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719069) (lf 7453367386077380771848) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1224996691971768328) (lf 927848737836482614) (lf 120959432966212) (lf 1224996691971768328)) (node (lf 31339772715033) (lf 1135002771931267118) (lf 31339772715033) (lf 31339772715033)) (node (lf 15638241477) (lf 107764957872170) (lf 15638241477) (lf 15638241477)) (node (lf 3440913) (lf 1044936275599491084) (lf 3440913) (lf 3440913))) (node (node (lf 101715094462613) (lf 7084234350616960499728) (lf 127557845221480) (lf 101715094462613)) (node (lf 97926681115943859833552900) (lf 1080969471202066496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175194287) (lf 127556167467078) (lf 16175194287) (lf 16175194287)) (node (lf 3162439) (lf 990899680093700116) (lf 3162439) (lf 3162439))) (node (node (lf 1826977) (lf 100065759117336) (lf 1826977) (lf 1826977)) (node (lf 13826097296) (lf 1004410478170505224) (lf 13826097296) (lf 13826097296)) (node (lf 7986798647) (lf 945830694041518088) (lf 7986798647) (lf 7986798647)) (node (lf 3178869) (lf 120960372588580) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 548883) (lf 3539325) (lf 801732000385220646) (lf 548883)) (node (lf 6510092321) (lf 1134990677303263256) (lf 6510092321) (lf 6510092321)) (node (lf 981902380672499858) (lf 122604674187272) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554777) (lf 747672307484622856) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1006739467) (lf 13087014952) (lf 9002920932959310135346) (lf 1006739467)) (node (lf 1974447) (lf 963875879145439272) (lf 1974447) (lf 1974447)) (node (lf 778319) (lf 105014500835364) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 8560235080896750436360) (lf 2105535) (lf 2105535))) (node (node (lf 14161207443) (lf 1080971125838446656) (lf 1098986069003436100) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 136352327729216) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66528037642341) (lf 1004410481391730744) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 14496399372) (lf 3490079) (lf 3490079))) (node (node (lf 7969822190145161560200) (lf 100065222246416) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 50033081294923) (lf 9150666036628746534988) (lf 50033081294923) (lf 50033081294923)) (node (lf 17248952553) (lf 1099000918181838922) (lf 17248952553) (lf 17248952553)) (node (lf 3277139) (lf 1044916484659019796) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7158066364012550996100) (lf 878301992559493136) (lf 118758396444710) (lf 7158066364012550996100)) (node (lf 1315106069458231330) (lf 783712103512260636) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12618104422856248573974) (lf 101161445556236) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445854497302812360888) (lf 7748380183268449107976) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 81000833945388945089052676) (lf 1116999921649516590) (lf 9002893914660080746552) (lf 81000833945388945089052676)) (node (lf 1089971177395601554) (lf 119853210615848) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892581) (lf 14967078948) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 882786895388639244) (lf 8657969249) (lf 8657969249))) (node (node (lf 702645114753925252) (lf 981897981551394894) (lf 134155183489094) (lf 702645114753925252)) (node (lf 532543) (lf 16912449632) (lf 532543) (lf 532543)) (node (lf 8255283307) (lf 909834883244310596) (lf 8255283307) (lf 8255283307)) (node (lf 3162419) (lf 81371108507668) (lf 3162419) (lf 3162419))) (node (node (lf 1286173) (lf 864770298930003984) (lf 1286173) (lf 1286173)) (node (lf 8634058124478226456770) (lf 1135024762163822678) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 14496399455) (lf 16577880275) (lf 16577880275)) (node (lf 3375457) (lf 882803388063301668) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1105927) (lf 864780748853870616) (lf 828760191729549354) (lf 1105927)) (node (lf 1035927981531652258) (lf 927827291588378652) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 67626072694859) (lf 127556167467020) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 990889783683596296) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 14362632278) (lf 1044953873154637880) (lf 11745222795)) (node (lf 135801968418983) (lf 7527136368864564609070) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876069) (lf 122606687141926) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 91264163037196) (lf 3318163) (lf 3318163))) (node (node (lf 12282159239) (lf 119857706958938) (lf 1044953874899468370) (lf 12282159239)) (node (lf 17248559289) (lf 1080966172667183162) (lf 17248559289) (lf 17248559289)) (node (lf 13429788193594314358860) (lf 1098986069003329604) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3375425) (lf 8560090972305744085012) (lf 3375425) (lf 3375425))) (node (node (lf 778273) (lf 7084252369413516525592) (lf 778273) (lf 778273)) (node (lf 1695823) (lf 1004384089891045384) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566740) (lf 1099005860212703327) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3342697) (lf 1044942872669356068) (lf 3342697) (lf 3342697)))) (node (node (node (lf 22541666164743) (lf 85768349704220) (lf 134148204101674) (lf 22541666164743)) (node (lf 10920940896786378440712) (lf 13825065000) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 9224371956933029609626) (lf 105013293137940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 8560172030501967134728) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10805715081) (lf 1080971125167358006) (lf 972888583340376132) (lf 10805715081)) (node (lf 66524816023593) (lf 113261912113206) (lf 66524816023593) (lf 66524816023593)) (node (lf 7449944167) (lf 111063492804650) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 120959432949772) (lf 3178773) (lf 3178773))) (node (node (lf 119309428007063) (lf 85771570872336) (lf 1099005867192123496) (lf 119309428007063)) (node (lf 1026932878448541828) (lf 1080969471202164800) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911023) (lf 134148203790399) (lf 16040911023) (lf 16040911023)) (node (lf 3342663) (lf 118757188485140) (lf 3342663) (lf 3342663))) (node (node (lf 1826971) (lf 10201333784) (lf 1826971) (lf 1826971)) (node (lf 16107798672) (lf 909801897895477256) (lf 16107798672) (lf 16107798672)) (node (lf 16712130775) (lf 74774038544392) (lf 16712130775) (lf 16712130775)) (node (lf 3342709) (lf 127557845188644) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 972878685722312742) (lf 1204357)) (node (lf 10805780625) (lf 1080947480969609240) (lf 10805780625) (lf 10805780625)) (node (lf 64327135158341) (lf 1099000913752653832) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775325369) (lf 74771488604168) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5033287691) (lf 11677319203) (lf 1098997068280528946) (lf 5033287691)) (node (lf 1974465) (lf 112155823800360) (lf 1974465) (lf 1974465)) (node (lf 193522637217886) (lf 107758515421220) (lf 193522637217886) (lf 193522637217886)) (node (lf 2023663) (lf 1044953869933412360) (lf 2023663) (lf 2023663))) (node (node (lf 7748434236364146507923) (lf 112163272949836) (lf 1098989367538040902) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 13825114190) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8121032745) (lf 1004413779926663224) (lf 8121032745) (lf 8121032745)) (node (lf 3227941) (lf 127550597431308) (lf 3227941) (lf 3227941))) (node (node (lf 3959660571) (lf 117657408552976) (lf 3959660571) (lf 3959660571)) (node (lf 99739700883462732043010058) (lf 981897974907617358) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986913395) (lf 122610312167506) (lf 7986913395) (lf 7986913395)) (node (lf 3359063) (lf 801731996492808228) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 927848735286345744) (lf 909818391442309158) (lf 2483101701)) (node (lf 1368103) (lf 10469769244) (lf 1368103) (lf 1368103)) (node (lf 999917878962176150) (lf 122608700391436) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9445854496202495295672) (lf 747672312182259720) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 9887797112474236461060) (lf 13087719478) (lf 120958627659832) (lf 9887797112474236461060)) (node (lf 31339772796967) (lf 1117024657037197352) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876131) (lf 12818677796) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 1098959680723648524) (lf 17249050865) (lf 17249050865))) (node (node (lf 85771907383428) (lf 1135020368882270286) (lf 990907380299087946) (lf 85771907383428)) (node (lf 1581247) (lf 7527136373262611120182) (lf 1581247) (lf 1581247)) (node (lf 16040943819) (lf 1004418178778546244) (lf 16040943819) (lf 16040943819)) (node (lf 3326259) (lf 7231871355800711905300) (lf 3326259) (lf 3326259))) (node (node (lf 1279039888305635348) (lf 918813494458548240) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8634058124478159274122) (lf 1135039055815114848) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 127558113624159) (lf 16309182643) (lf 16309182643)) (node (lf 3490145) (lf 101159767834660) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764803079) (lf 89620398997528) (lf 945857082320945194) (lf 4764803079)) (node (lf 31338833174565) (lf 963856088607408156) (lf 31338833174565) (lf 31338833174565)) (node (lf 138003542139091) (lf 134153237331980) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 828737102924939272) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892968591) (lf 16107044899) (lf 120958627971128) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 927837186387722286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258149) (lf 1044940128051331110) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 4697964556) (lf 3293449) (lf 3293449))) (node (node (lf 13745439023113) (lf 131954482479200) (lf 120960372801618) (lf 13745439023113)) (node (lf 614467) (lf 918839883542921280) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 115461539381318) (lf 7584211023) (lf 7584211023)) (node (lf 3506497) (lf 7453313349478921994260) (lf 3506497) (lf 3506497))) (node (node (lf 188431) (lf 10200875032) (lf 188431) (lf 188431)) (node (lf 13893197967) (lf 860278797419986952) (lf 13893197967) (lf 13893197967)) (node (lf 138555110105330) (lf 74769206706184) (lf 138555110105330) (lf 138555110105330)) (node (lf 3342701) (lf 14496088100) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1677860873) (lf 327715) (lf 882803388197666866) (lf 1677860873)) (node (lf 10994736881380117200906) (lf 786472) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 139103053766813) (lf 945837291984273428) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 945830694041993224) (lf 1056863) (lf 1056863))) (node (node (lf 1543675923) (lf 107214866645050) (lf 972892981386952772) (lf 1543675923)) (node (lf 11511308769138242289688) (lf 136351656640566) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6912794663) (lf 127556167467050) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 14496088076) (lf 3408153) (lf 3408153))) (node (node (lf 101715094446217) (lf 702640713149677584) (lf 101715094446217) (lf 101715094446217)) (node (lf 6912925767) (lf 927853679867445324) (lf 6912925767) (lf 6912925767)) (node (lf 62129856946281) (lf 945866978798223434) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244363) (lf 1098959680724058132) (lf 3244363) (lf 3244363))) (node (node (lf 1564815) (lf 7527136356769936703512) (lf 1564815) (lf 1564815)) (node (lf 47834460741651) (lf 1004418174752014344) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577781975) (lf 666607514460258312) (lf 16577781975) (lf 16577781975)) (node (lf 3449251) (lf 14764834852) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 1335363) (lf 9002839861568947552294) (lf 1204359)) (node (lf 1335331) (lf 819740897712603164) (lf 1335331) (lf 1335331)) (node (lf 1531287650685304900) (lf 12818087948) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 136905641238745) (lf 120955406155784) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 111061010333835) (lf 878301994572759086) (lf 1098976173398786098) (lf 111061010333835)) (node (lf 1466419) (lf 1117004865827602472) (lf 1466419) (lf 1466419)) (node (lf 1585337444088922144) (lf 14965850148) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445859000902036996286) (lf 120955406745608) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 46731190542357) (lf 981896882039767116) (lf 115455969345606) (lf 46731190542357)) (node (lf 2072763) (lf 786516) (lf 2072763) (lf 2072763)) (node (lf 1117024664621465828) (lf 120959098355768) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162407) (lf 801722100888141844) (lf 3162407) (lf 3162407))) (node (node (lf 10537361555) (lf 136349106503696) (lf 10537361555) (lf 10537361555)) (node (lf 129206509478091) (lf 117654187327572) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986896947) (lf 115455969452114) (lf 7986896947) (lf 7986896947)) (node (lf 3490135) (lf 118758396182564) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 89619862126608) (lf 120960775929894) (lf 4630618117)) (node (lf 56628540153895) (lf 819740900531290140) (lf 56628540153895) (lf 56628540153895)) (node (lf 136903762043033) (lf 111057050353676) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389615675) (lf 74771488653320) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154255887) (lf 12886237248) (lf 972888582535069752) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 113261375242286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892515) (lf 134155384815652) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 4697915404) (lf 3162371) (lf 3162371))) (node (node (lf 5838675991) (lf 131948912214051) (lf 118760812675146) (lf 5838675991)) (node (lf 1581121) (lf 9150503894947532996662) (lf 1581121) (lf 1581121)) (node (lf 68726792478797) (lf 122610312052804) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178809) (lf 747678909252026388) (lf 3178809) (lf 3178809))) (node (node (lf 14832345243) (lf 79171280338960) (lf 14832345243) (lf 14832345243)) (node (lf 59928551710733) (lf 14497079391) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329415253) (lf 14967079020) (lf 68727329415253) (lf 68727329415253)) (node (lf 3195235) (lf 1044936275599491108) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9597689991) (lf 878297595318222876) (lf 120959432949802) (lf 9597689991)) (node (lf 57728185999399) (lf 864786790262095912) (lf 57728185999399) (lf 57728185999399)) (node (lf 138003542139035) (lf 122605478903828) (lf 138003542139035) (lf 138003542139035)) (node (lf 1711438235534524524) (lf 990893082218528776) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 18143082815497) (lf 16912449603) (lf 1098979471933669432) (lf 18143082815497)) (node (lf 1515577) (lf 95663954755630) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 1098983323579875366) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 101159767834636) (lf 3293453) (lf 3293453))) (node (node (lf 10330320810210796666888) (lf 1117024662070427760) (lf 1098993765584830546) (lf 10330320810210796666888)) (node (lf 1728707) (lf 927847081992372288) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 14967046214) (lf 7449731119) (lf 7449731119)) (node (lf 3227973) (lf 8560117993903508357140) (lf 3227973) (lf 3227973))) (node (node (lf 1319067) (lf 83568521183256) (lf 1319067) (lf 1319067)) (node (lf 13893214353) (lf 860288693024784392) (lf 13893214353) (lf 13893214353)) (node (lf 2023543) (lf 828737101985054728) (lf 2023543) (lf 2023543)) (node (lf 3457393) (lf 118760812396580) (lf 3457393) (lf 3457393)))) (node (node (node (lf 84122371432583) (lf 107214597963816) (lf 990899682106966066) (lf 84122371432583)) (node (lf 11142328850567594819598) (lf 864791188308672552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138553297944732) (lf 120956211945492) (lf 138553297944732) (lf 138553297944732)) (node (lf 974959) (lf 74774039019528) (lf 974959) (lf 974959))) (node (node (lf 5570224147) (lf 1135014320964337722) (lf 1044953873959944260) (lf 5570224147)) (node (lf 105565532897432) (lf 131953878499386) (lf 105565532897432) (lf 105565532897432)) (node (lf 16040911015) (lf 122607492448306) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 118760812396556) (lf 3391773) (lf 3391773))) (node (node (lf 119307817394313) (lf 864770297587630096) (lf 119307817394313) (lf 119307817394313)) (node (lf 7047012421) (lf 1080976068271833164) (lf 7047012421) (lf 7047012421)) (node (lf 1657386792662171752) (lf 120959835824202) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3391821) (lf 990907376675209236) (lf 3391821) (lf 3391821))) (node (node (lf 2214830097) (lf 918817893310365720) (lf 2214830097) (lf 2214830097)) (node (lf 102158438020456222141603906) (lf 120959097962504) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926621122665) (lf 666607516339306504) (lf 70926621122665) (lf 70926621122665)) (node (lf 3187075) (lf 801731996492840998) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 6789203551122010554406) (lf 90119)) (node (lf 6509830169) (lf 927825092565123096) (lf 6509830169) (lf 6509830169)) (node (lf 133605361377491) (lf 1044957718224109576) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259417144) (lf 8559955857719852957704) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 83572078723204) (lf 13086916648) (lf 120958225006642) (lf 83572078723204)) (node (lf 1071961176664227982) (lf 918839882200645672) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794719) (lf 1044957719029415956) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 9002920909869565952008) (lf 2105591) (lf 2105591))) (node (node (lf 12013707411) (lf 105564055797824) (lf 1098999268511744068) (lf 12013707411)) (node (lf 136352328261784) (lf 119859653066816) (lf 136352328261784) (lf 136352328261784)) (node (lf 7584161895) (lf 97863783407666) (lf 7584161895) (lf 7584161895)) (node (lf 3359007) (lf 1044950569250865164) (lf 3359007) (lf 3359007))) (node (node (lf 7969822190145161576596) (lf 95667175669776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 180324605132808) (lf 1080976068271931468) (lf 180324605132808) (lf 180324605132808)) (node (lf 16175194345) (lf 111057922941002) (lf 16175194345) (lf 16175194345)) (node (lf 3490127) (lf 1098997066267262996) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597579) (lf 10939924496) (lf 8560172046994641551398) (lf 1597579)) (node (lf 1368227) (lf 1116978477548240924) (lf 1368227) (lf 1368227)) (node (lf 47834326425623) (lf 12818137100) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956054201) (lf 6789149491433807593480) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 42332338626565) (lf 963877534318641198) (lf 990899682509619256) (lf 42332338626565)) (node (lf 11289920815357025861650) (lf 136347495596072) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942183) (lf 14967046180) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 81366276538380) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182981046450943836164) (lf 1135019269370642508) (lf 134154915053638) (lf 10182981046450943836164)) (node (lf 2072733) (lf 14630518874) (lf 2072733) (lf 2072733)) (node (lf 136355549880548) (lf 107764957888580) (lf 136355549880548) (lf 136355549880548)) (node (lf 3359023) (lf 118757188206612) (lf 3359023) (lf 3359023))) (node (node (lf 14698111123) (lf 837748701971038224) (lf 14698111123) (lf 14698111123)) (node (lf 129207314800843) (lf 1135039055815114836) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 127557845188703) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 101158828195876) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 878297595049787416) (lf 1044926380263669798) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 918820091528314908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 136354006220952) (lf 14765514764) (lf 136354006220952) (lf 136354006220952)) (node (lf 16980598971) (lf 7231925392399170682888) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956871) (lf 688163) (lf 8560235107285029503032) (lf 9731956871)) (node (lf 101717107859607) (lf 138550143057966) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990819) (lf 882810541465698342) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 7248052236) (lf 3260675) (lf 3260675))) (node (node (lf 14429659287) (lf 117660831187030) (lf 9003056054142271029322) (lf 14429659287)) (node (lf 1581241) (lf 1080963973644025910) (lf 1581241) (lf 1581241)) (node (lf 13429734148749317144652) (lf 107759388057668) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3506491) (lf 7231925398996240449556) (lf 3506491) (lf 3506491))) (node (node (lf 990879889489084564) (lf 1116971880478933008) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 121509793849541) (lf 74773166129160) (lf 121509793849541) (lf 121509793849541)) (node (lf 13724936103172250681428) (lf 127550597431391) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3178857) (lf 945863679390810148) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1122313) (lf 927848736091652124) (lf 1044946171204288554) (lf 1122313)) (node (lf 57728185999369) (lf 12482723880) (lf 57728185999369) (lf 57728185999369)) (node (lf 9224371956933029675210) (lf 882786897200971796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050869) (lf 7748515291257270468616) (lf 17249050869) (lf 17249050869))) (node (node (lf 9731956873) (lf 107214598209590) (lf 1044942872669372484) (lf 9731956873)) (node (lf 66524279136297) (lf 102266795671606) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443547845) (lf 122608700391466) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 101162317971468) (lf 3457297) (lf 3457297))) (node (node (lf 119307280507029) (lf 7526956208386795044880) (lf 1099005866923688040) (lf 119307280507029)) (node (lf 125907840311429) (lf 1116998268757901376) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040943823) (lf 12818677830) (lf 16040943823) (lf 16040943823)) (node (lf 3211591) (lf 8560172037099036901396) (lf 3211591) (lf 3211591))) (node (node (lf 1269911) (lf 105563317338136) (lf 1269911) (lf 1269911)) (node (lf 131955221430416) (lf 105012487831560) (lf 131955221430416) (lf 131955221430416)) (node (lf 7986667575) (lf 118756382703624) (lf 7986667575) (lf 7986667575)) (node (lf 3228021) (lf 1044950569250865188) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 9002812839971183280166) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 963853889584152600) (lf 10805813401) (lf 10805813401)) (node (lf 1089988771729391762) (lf 1098953083654234120) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554745) (lf 74769609555976) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1812045835) (lf 131954482479144) (lf 990907378688475186) (lf 1812045835)) (node (lf 16174817455) (lf 105559559241768) (lf 16174817455) (lf 16174817455)) (node (lf 1827035) (lf 12818137124) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 945830695786921992) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 1116998271643877440) (lf 945866977925742662) (lf 12013756563)) (node (lf 12550824091) (lf 138551351017536) (lf 12550824091) (lf 12550824091)) (node (lf 8121098345) (lf 105015709057080) (lf 8121098345) (lf 8121098345)) (node (lf 3522847) (lf 134154915053580) (lf 3522847) (lf 3522847))) (node (node (lf 1269787) (lf 102264245534736) (lf 1269787) (lf 1269787)) (node (lf 58829174317131) (lf 963883575726997582) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974505) (lf 118761349439570) (lf 1974505) (lf 1974505)) (node (lf 3293523) (lf 9003056024455457079316) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1089541) (lf 864780748316999696) (lf 1044926379994955814) (lf 1089541)) (node (lf 10773348921001831055364) (lf 100066027552796) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 135804250415315) (lf 122607894986764) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 972868788104249352) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9887797105876965343236) (lf 1135014320159031342) (lf 909828284765225016) (lf 9887797105876965343236)) (node (lf 1089973376418857106) (lf 131948912312360) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925349) (lf 127556167467044) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 81368558239756) (lf 8657969217) (lf 8657969217))) (node (node (lf 702645114753925252) (lf 113260637192270) (lf 127550597431366) (lf 702645114753925252)) (node (lf 516155) (lf 136355548954736) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 1004413780731969604) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 1098959680723779604) (lf 3195187) (lf 3195187))) (node (node (lf 15944730714125) (lf 7896071233846752313360) (lf 15944730714125) (lf 15944730714125)) (node (lf 8043708269824413548682) (lf 1080983764853325914) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880243) (lf 14967046252) (lf 16577880243) (lf 16577880243)) (node (lf 3408225) (lf 945853783786012708) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1006706695) (lf 927848735823216664) (lf 882803388063301674) (lf 1006706695)) (node (lf 1035923583015338118) (lf 85768350105628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12765696389844703002650) (lf 127550328922124) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9298289549712696230074) (lf 801715507710803976) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706443) (lf 14362894422) (lf 118759604715576) (lf 13892706443)) (node (lf 135801968418967) (lf 864786791604420654) (lf 135801968418967) (lf 135801968418967)) (node (lf 7315726437) (lf 118760074952742) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 909818389160312844) (lf 3326211) (lf 3326211))) (node (node (lf 14429642887) (lf 119859854442586) (lf 118761349546066) (lf 14429642887)) (node (lf 1597507) (lf 918839882737614912) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 1099000917779185732) (lf 1957999) (lf 1957999)) (node (lf 3408193) (lf 9002812830075578630164) (lf 3408193) (lf 3408193))) (node (node (lf 221207) (lf 7526974227183351070744) (lf 221207) (lf 221207)) (node (lf 12322920488879339945998) (lf 105012487553032) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028083) (lf 1099005867393450088) (lf 139104933028083) (lf 139104933028083)) (node (lf 3178861) (lf 107759387836452) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1677795335) (lf 107212853477404) (lf 7231952437086679138354) (lf 1677795335)) (node (lf 32438747488267) (lf 688168) (lf 32438747488267) (lf 32438747488267)) (node (lf 9224371956382669815962) (lf 81370236370964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 882780301003620360) (lf 1056891) (lf 1056891))) (node (node (lf 1187977) (lf 1135014320695902262) (lf 990902981849858116) (lf 1187977)) (node (lf 66524816023577) (lf 12214501430) (lf 66524816023577) (lf 66524816023577)) (node (lf 7986815079) (lf 122609103093802) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 1044942872669356044) (lf 3277077) (lf 3277077))) (node (node (lf 88520954912905) (lf 7084252365015470014480) (lf 134155183489132) (lf 88520954912905)) (node (lf 125357547602052) (lf 1116998268757999680) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040714415) (lf 134153237332038) (lf 16040714415) (lf 16040714415)) (node (lf 3424585) (lf 120956211740692) (lf 3424585) (lf 3424585))) (node (node (lf 1237135) (lf 136349643374616) (lf 1237135) (lf 1237135)) (node (lf 1728595) (lf 1004413776705437704) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 1098953083653816328) (lf 16712130743) (lf 16712130743)) (node (lf 3252619) (lf 14496399396) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 990893084231794726) (lf 1335429)) (node (lf 12953329817) (lf 1134990677303361560) (lf 12953329817) (lf 12953329817)) (node (lf 46734814781461) (lf 105013292728332) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283625) (lf 909801896485879816) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5033517067) (lf 11678277678) (lf 1044956071775240242) (lf 5033517067)) (node (lf 1974417) (lf 963882476215304232) (lf 1974417) (lf 1974417)) (node (lf 193520556818464) (lf 122608700391460) (lf 193520556818464) (lf 193520556818464)) (node (lf 2023647) (lf 118756383490056) (lf 2023647) (lf 2023647))) (node (node (lf 1220629) (lf 963882476215304227) (lf 118761349333062) (lf 1220629)) (node (lf 1581243) (lf 13825212494) (lf 1581243) (lf 1581243)) (node (lf 108807751488355205487820840) (lf 118760075100216) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260709) (lf 1099005860212703244) (lf 3260709) (lf 3260709))) (node (node (lf 6107144219) (lf 119856431841296) (lf 6107144219) (lf 6107144219)) (node (lf 99740291179273090748661770) (lf 1117005965339394126) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679251) (lf 1044950575089516626) (lf 7852679251) (lf 7852679251)) (node (lf 3408215) (lf 828753594659684388) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630585349) (lf 107212048072720) (lf 9002920926362240368678) (lf 4630585349)) (node (lf 30239724216359) (lf 131951865233436) (lf 30239724216359) (lf 30239724216359)) (node (lf 9076798002144061571222) (lf 12818366476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 9002758780282980319240) (lf 2056315) (lf 2056315))) (node (node (lf 1171471) (lf 12483584058) (lf 1044936275599605816) (lf 1171471)) (node (lf 31339772796951) (lf 100067235512366) (lf 31339772796951) (lf 31339772796951)) (node (lf 1925351) (lf 7248535588) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 91262015537164) (lf 17249018097) (lf 17249018097))) (node (node (lf 85772108734596) (lf 117653516222531) (lf 8560235117180634153034) (lf 85772108734596)) (node (lf 1564859) (lf 864791189650931766) (lf 1564859) (lf 1564859)) (node (lf 16846250187) (lf 118760409915460) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 7748380189865518874644) (lf 3359031) (lf 3359031))) (node (node (lf 1279039888305635340) (lf 7896125277042280857616) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1679437) (lf 9298276037806919712880) (lf 1679437) (lf 1679437)) (node (lf 9224480056519836713138) (lf 127558315901032) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3514795) (lf 945857082320945188) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 107212585041944) (lf 118759604289578) (lf 4764852231)) (node (lf 22542605918217) (lf 1080949679992864796) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510733439131) (lf 134148203995148) (lf 121510733439131) (lf 121510733439131)) (node (lf 1711438235534573684) (lf 7453313342881852227592) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 7600842263877932630150) (lf 16107044931) (lf 1098999267706437688) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 7896134300734210031662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852630117) (lf 1044957720237375526) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 127550328487948) (lf 3178765) (lf 3178765))) (node (node (lf 31337759301641) (lf 136350381572192) (lf 1098999269451268178) (lf 31337759301641)) (node (lf 680003) (lf 8855355995265201438784) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 115455096930374) (lf 7584210991) (lf 7584210991)) (node (lf 3522881) (lf 7748461254658811691028) (lf 3522881) (lf 3522881))) (node (node (lf 778263) (lf 819738698689347608) (lf 778263) (lf 778263)) (node (lf 16040714383) (lf 1004393985495842824) (lf 16040714383) (lf 16040714383)) (node (lf 136355885498596) (lf 747672307484426248) (lf 136355885498596) (lf 136355885498596)) (node (lf 3285391) (lf 14764523556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751602697) (lf 1335336) (lf 7453367409167124955186) (lf 2751602697)) (node (lf 1433647) (lf 16107044904) (lf 1433647) (lf 1433647)) (node (lf 139103053652125) (lf 118760074805268) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007735) (lf 118756383178760) (lf 1007735) (lf 1007735))) (node (node (lf 1812111379) (lf 107214866743354) (lf 990907379896434756) (lf 1812111379)) (node (lf 136902151184567) (lf 105565599039546) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040927463) (lf 127558314950698) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 14764523532) (lf 3424537) (lf 3424537))) (node (node (lf 119307280490633) (lf 783705503087001616) (lf 119307280490633) (lf 119307280490633)) (node (lf 5839052807) (lf 963882476215369804) (lf 5839052807) (lf 5839052807)) (node (lf 70926084186217) (lf 1004418179181199434) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260747) (lf 8560199058696801173524) (lf 3260747) (lf 3260747))) (node (node (lf 1826959) (lf 864774696976515096) (lf 1826959) (lf 1826959)) (node (lf 63228026200147) (lf 118760074706952) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577781943) (lf 6567707497755597504520) (lf 16577781943) (lf 16577781943)) (node (lf 3473785) (lf 127550597431332) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335431) (lf 117660831105059) (lf 882796791127900198) (lf 1335431)) (node (lf 303139) (lf 864776894657396764) (lf 303139) (lf 303139)) (node (lf 1531270608053633044) (lf 6375637004) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905641238713) (lf 1044909887320260616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944059559947) (lf 878304193596047406) (lf 882806686732550200) (lf 15944059559947)) (node (lf 32439284424723) (lf 1135019264605519912) (lf 32439284424723) (lf 32439284424723)) (node (lf 843877) (lf 111057050353700) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 1098999264485212168) (lf 8658067577) (lf 8658067577))) (node (node (lf 46731190509573) (lf 112161125564492) (lf 1098993765584617542) (lf 46731190509573)) (node (lf 16980074653) (lf 16107044948) (lf 16980074653) (lf 16980074653)) (node (lf 1117024664621465828) (lf 1044940129259290680) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211559) (lf 828743699055018004) (lf 3211559) (lf 3211559))) (node (node (lf 10537361547) (lf 138548129792016) (lf 10537361547) (lf 10537361547)) (node (lf 113813212455051) (lf 1080981565829988436) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255332435) (lf 14765719743) (lf 8255332435) (lf 8255332435)) (node (lf 3539287) (lf 120957419438116) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2483200005) (lf 107212048171024) (lf 1044953871946678310) (lf 2483200005)) (node (lf 30239724199943) (lf 9150404801462079504412) (lf 30239724199943) (lf 30239724199943)) (node (lf 16644776150) (lf 115461539381260) (lf 16644776150) (lf 16644776150)) (node (lf 8255135803) (lf 909801896485928968) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301739535) (lf 12885450816) (lf 990902981044551736) (lf 5301739535)) (node (lf 93696104730988573316399126) (lf 11677630510) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990891) (lf 105014500868134) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 111055640756236) (lf 3187075) (lf 3187075))) (node (node (lf 5838921751) (lf 131948912214083) (lf 1098997069891141706) (lf 5838921751)) (node (lf 1441187619047669792) (lf 927841585239539766) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 68727060930661) (lf 1044942878508122180) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211577) (lf 9002758786880050085908) (lf 3211577) (lf 3211577))) (node (node (lf 10805813397) (lf 1080943082922999824) (lf 10805813397) (lf 10805813397)) (node (lf 59928551661581) (lf 14967078975) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867093) (lf 134155184103540) (lf 68727597867093) (lf 68727597867093)) (node (lf 3228003) (lf 101162317971492) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 1044942872669356074) (lf 10134560903)) (node (lf 57727112241161) (lf 918829986595848232) (lf 57727112241161) (lf 57727112241161)) (node (lf 138003407855819) (lf 860278798225293332) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 8560117987306438590472) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1224988445433233416) (lf 16913031292) (lf 909834881834991684) (lf 1224988445433233416)) (node (lf 35737953558569) (lf 1080959575597416494) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852564517) (lf 1098969576328912934) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 909828284765110284) (lf 3326221) (lf 3326221))) (node (node (lf 10330428900450345598996) (lf 1135039060579942512) (lf 127558114541672) (lf 10330428900450345598996)) (node (lf 1613893) (lf 7896134310629814681664) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 14765514822) (lf 16175194347) (lf 16175194347)) (node (lf 3260741) (lf 828743702544842772) (lf 3260741) (lf 3260741))) (node (node (lf 1319063) (lf 83569326489624) (lf 1319063) (lf 1319063)) (node (lf 16174932113) (lf 1004403881100640264) (lf 16174932113) (lf 16174932113)) (node (lf 8121147495) (lf 882780298318807048) (lf 8121147495) (lf 8121147495)) (node (lf 3482023) (lf 120959835652132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 84122371432581) (lf 107214866432040) (lf 8560172053591711318066) (lf 84122371432581)) (node (lf 11745419407) (lf 918834384642424872) (lf 11745419407) (lf 11745419407)) (node (lf 1135028616763637916) (lf 122610311659540) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 974943) (lf 1098953083654291464) (lf 974943) (lf 974943))) (node (node (lf 5570256915) (lf 918839888039215168) (lf 118760410021956) (lf 5570256915)) (node (lf 136352328261814) (lf 112163071557696) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577781927) (lf 909824987639660594) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 120959835652108) (lf 3440925) (lf 3440925))) (node (node (lf 119309428072601) (lf 918813493921382416) (lf 119309428072601) (lf 119309428072601)) (node (lf 4765294601) (lf 8043744298613848326220) (lf 4765294601) (lf 4765294601)) (node (lf 1657395039200723052) (lf 122610312101962) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3359055) (lf 8560235087493820203028) (lf 3359055) (lf 3359055))) (node (node (lf 4362346525) (lf 8855355973274968883224) (lf 4362346525) (lf 4362346525)) (node (lf 102157552558725185994768402) (lf 120955406639112) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306077753) (lf 7453151213295266594824) (lf 66528306077753) (lf 66528306077753)) (node (lf 3219847) (lf 828753594659717158) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155655) (lf 3473789) (lf 7231925408891845099558) (lf 155655)) (node (lf 4362346513) (lf 963853888913047576) (lf 4362346513) (lf 4362346513)) (node (lf 133605361344659) (lf 105012488142856) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710125199416) (lf 666607518889443336) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 83572548509830) (lf 117660831105064) (lf 1098976173398474802) (lf 83572548509830)) (node (lf 1581231) (lf 927847081589604392) (lf 1581231) (lf 1581231)) (node (lf 778331) (lf 81371108990996) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 972892977360420872) (lf 2105583) (lf 2105583))) (node (node (lf 14161191059) (lf 107215269396544) (lf 1044942872938086468) (lf 14161191059)) (node (lf 1531963) (lf 12885688384) (lf 1531963) (lf 1531963)) (node (lf 8121032807) (lf 882810542673657912) (lf 8121032807) (lf 8121032807)) (node (lf 3408159) (lf 14765719564) (lf 3408159) (lf 3408159))) (node (node (lf 7969822186296669536392) (lf 6715398548333900709904) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 180326886834184) (lf 1117004865827766348) (lf 180326886834184) (lf 180326886834184)) (node (lf 1974511) (lf 122609103372362) (lf 1974511) (lf 1974511)) (node (lf 3162451) (lf 1044956069761974292) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1335443) (lf 9664225296) (lf 9002893904764476096550) (lf 1335443)) (node (lf 1466531) (lf 95667980976156) (lf 1466531) (lf 1466531)) (node (lf 12617996332616565440534) (lf 105015306240012) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136904835801273) (lf 7231871349203642138632) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 42333143965709) (lf 107214061436974) (lf 8560172056890246201400) (lf 42333143965709)) (node (lf 837769598262853778) (lf 138546787287080) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 942187) (lf 14765514788) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 747678904554258444) (lf 8658034785) (lf 8658034785))) (node (node (lf 86321931657363) (lf 113262784577614) (lf 127558113624134) (lf 86321931657363)) (node (lf 138551351525532) (lf 16107044960) (lf 138551351525532) (lf 138551351525532)) (node (lf 1925227) (lf 107758515437636) (lf 1925227) (lf 1925227)) (node (lf 3440943) (lf 120956211462164) (lf 3440943) (lf 3440943))) (node (node (lf 14698373275) (lf 7527136352371890192400) (lf 14698373275) (lf 14698373275)) (node (lf 120410416439435) (lf 981902372954128470) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 127558315868264) (lf 16443662547) (lf 16443662547)) (node (lf 3539291) (lf 4697964580) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221666949) (lf 10939990040) (lf 9003056034351061729318) (lf 13221666949)) (node (lf 100617059360903) (lf 918820092333621276) (lf 100617059360903) (lf 100617059360903)) (node (lf 16644776088) (lf 14764728332) (lf 16644776088) (lf 16644776088)) (node (lf 16846315739) (lf 7453286321284087955464) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745239183) (lf 1335380) (lf 9002956965054864048184) (lf 11745239183)) (node (lf 135802102669479) (lf 7600878309163263246382) (lf 135802102669479) (lf 135802102669479)) (node (lf 1597603) (lf 882796792805621798) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 801731996492808204) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 1080981571400237142) (lf 1098989367538319434) (lf 12282159251)) (node (lf 17248559289) (lf 1116992771199860790) (lf 17248559289) (lf 17248559289)) (node (lf 13429788193594314408012) (lf 122608700719172) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3522875) (lf 801722102230433812) (lf 3522875) (lf 3522875))) (node (node (lf 270359) (lf 1134986279256850448) (lf 270359) (lf 270359)) (node (lf 14832738501) (lf 122604673400840) (lf 14832738501) (lf 14832738501)) (node (lf 13724918087124272316500) (lf 127558314983528) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3211625) (lf 118760409694244) (lf 3211625) (lf 3211625)))) (node (node (node (lf 22541129293831) (lf 107212853379100) (lf 111057922768938) (lf 22541129293831)) (node (lf 10920724715757726105608) (lf 12885426216) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8191345281055680184474) (lf 1004410478975811604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050845) (lf 972885280778911752) (lf 17249050845) (lf 17249050845))) (node (node (lf 1187983) (lf 981891933365026870) (lf 107759387852868) (lf 1187983)) (node (lf 66524279136281) (lf 105565330604086) (lf 66524279136281) (lf 66524279136281)) (node (lf 134155989721284) (lf 12818366506) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490065) (lf 107756837699596) (lf 3490065) (lf 3490065))) (node (node (lf 101715094462601) (lf 684626313834856464) (lf 134154915053676) (lf 101715094462601)) (node (lf 125358017388738) (lf 963875879816708160) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040943791) (lf 7248535622) (lf 16040943791) (lf 16040943791)) (node (lf 3227975) (lf 9002893894868871446548) (lf 3227975) (lf 3227975))) (node (node (lf 1269903) (lf 112160387203096) (lf 1269903) (lf 1269903)) (node (lf 131955221430416) (lf 122604673875976) (lf 131955221430416) (lf 131955221430416)) (node (lf 16712130803) (lf 120955405959176) (lf 16712130803) (lf 16712130803)) (node (lf 3277173) (lf 1098993765584617508) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 7231952430489609371686) (lf 1106053)) (node (lf 10805813393) (lf 8855401009271242670104) (lf 10805813393) (lf 10805813393)) (node (lf 1089990970752647314) (lf 1098983321566609416) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775456473) (lf 828737101985251336) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2885787659) (lf 136352529055784) (lf 8560235103986494619698) (lf 2885787659)) (node (lf 16174669969) (lf 1080969471201902632) (lf 16174669969) (lf 16174669969)) (node (lf 1827031) (lf 105015708942372) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 9002956938666584981512) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 927853686511222860) (lf 120959835652166) (lf 14161240211)) (node (lf 16845856947) (lf 13690896460) (lf 16845856947) (lf 16845856947)) (node (lf 66528037642281) (lf 101161445670968) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 127558113624076) (lf 3178789) (lf 3178789))) (node (node (lf 1946378259) (lf 105562780467216) (lf 1946378259) (lf 1946378259)) (node (lf 50033081278475) (lf 113256140800078) (lf 50033081278475) (lf 50033081278475)) (node (lf 2105585) (lf 120960373481554) (lf 2105585) (lf 2105585)) (node (lf 3342675) (lf 1098959680724369428) (lf 3342675) (lf 3342675)))) (node (node (node (lf 872488965) (lf 878307490117713936) (lf 91266713436198) (lf 872488965)) (node (lf 10773348921001831055364) (lf 105563585773596) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119311441748119) (lf 107764957872140) (lf 119311441748119) (lf 119311441748119)) (node (lf 9187586568371679461560) (lf 990883186613731336) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9887797112474236461066) (lf 12215148598) (lf 945857082321059896) (lf 9887797112474236461066)) (node (lf 8929061901273685835922) (lf 136347495694376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990885) (lf 127550328922148) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 120956211331084) (lf 8657838145) (lf 8657838145))) (node (node (lf 85772108734610) (lf 113262784675918) (lf 1099005860212703302) (lf 85772108734610)) (node (lf 516151) (lf 138554572243056) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 945863686705791044) (lf 7315742763) (lf 7315742763)) (node (lf 3277107) (lf 747678904822841364) (lf 3277107) (lf 3277107))) (node (node (lf 18143888187405) (lf 864770299735310352) (lf 18143888187405) (lf 18143888187405)) (node (lf 8634004080183119200394) (lf 1117012562409160794) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315731) (lf 134154915668084) (lf 16846315731) (lf 16846315731)) (node (lf 3440993) (lf 1098976173398310948) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1543577607) (lf 963859940656201752) (lf 1098976173398310954) (lf 1543577607)) (node (lf 1035927981061849222) (lf 1080949679992766492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12765696389844702937114) (lf 127558314950668) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2072701) (lf 9002812823478508863496) (lf 2072701) (lf 2072701))) (node (node (lf 11745222791) (lf 1335392) (lf 1098997068683182136) (lf 11745222791)) (node (lf 135801968320663) (lf 7896071250339426730030) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852597349) (lf 122610043371558) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 1044926379994693644) (lf 3178761) (lf 3178761))) (node (node (lf 14429905047) (lf 1080983770423492698) (lf 1098997070428012626) (lf 14429905047)) (node (lf 565315) (lf 7896125303430559924288) (lf 565315) (lf 565315)) (node (lf 7584211051) (lf 111057050353734) (lf 7584211051) (lf 7584211051)) (node (lf 3440961) (lf 7231952420594004721684) (lf 3440961) (lf 3440961))) (node (node (lf 221199) (lf 702645110390882328) (lf 221199) (lf 221199)) (node (lf 12322920488879339913230) (lf 74773166325768) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028069) (lf 134148204101727) (lf 139104933028069) (lf 139104933028069)) (node (lf 3244397) (lf 1098986069003108388) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1140924421) (lf 1080971123422527516) (lf 972878686527619122) (lf 1140924421)) (node (lf 58827831894059) (lf 14362001448) (lf 58827831894059) (lf 58827831894059)) (node (lf 139103053766861) (lf 122605479182356) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056887) (lf 9002893888271801679880) (lf 1056887) (lf 1056887))) (node (node (lf 1319057) (lf 918841538850160698) (lf 8560199085085080240196) (lf 1319057)) (node (lf 66524279021593) (lf 12214599734) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047274567) (lf 14497079338) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 1098986069003108364) (lf 3293461) (lf 3293461))) (node (node (lf 101715631349909) (lf 7526974222785304559632) (lf 1099005860212736104) (lf 101715631349909)) (node (lf 1026932878448541828) (lf 9150666030031676768320) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8855513644349823500462) (lf 134148203995206) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3457353) (lf 1044916484390305812) (lf 3457353) (lf 3457353))) (node (node (lf 1564823) (lf 7084369463003828371480) (lf 1564823) (lf 1564823)) (node (lf 50033618231379) (lf 945860934235734024) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 666607514057605128) (lf 16577880279) (lf 16577880279)) (node (lf 3375481) (lf 134154915053604) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 8560118003799113007142) (lf 1597573)) (node (lf 12953329809) (lf 783712100156768284) (lf 12953329809) (lf 12953329809)) (node (lf 64327135158293) (lf 81370235961356) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283609) (lf 945830694041714696) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13624270987) (lf 11677491246) (lf 1098999267303784498) (lf 13624270987)) (node (lf 16174817425) (lf 112156629106728) (lf 16174817425) (lf 16174817425)) (node (lf 1585337444088922144) (lf 12818366500) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023615) (lf 1098997065461956616) (lf 2023615) (lf 2023615))) (node (node (lf 46730922074131) (lf 963882483530252364) (lf 120960372588614) (lf 46730922074131)) (node (lf 16980123835) (lf 131955220676686) (lf 16980123835) (lf 16980123835)) (node (lf 136905372803303) (lf 122610043519032) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309861) (lf 134148204101644) (lf 3309861) (lf 3309861))) (node (node (lf 3959644171) (lf 9664462864) (lf 3959644171) (lf 3959644171)) (node (lf 99740291233316286277107722) (lf 1135020364117311566) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679219) (lf 1044950569250971730) (lf 7852679219) (lf 7852679219)) (node (lf 3424599) (lf 882796790993436708) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 963877532305375248) (lf 8560235097389424853030) (lf 1409392645)) (node (lf 25841275035655) (lf 136349911810076) (lf 25841275035655) (lf 25841275035655)) (node (lf 1108007568621101206) (lf 6375915532) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8389615723) (lf 828737101985300488) (lf 8389615723) (lf 8389615723))) (node (node (lf 1140973579) (lf 13087752250) (lf 101162318086200) (lf 1140973579)) (node (lf 65424767508531) (lf 102266258800686) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990887) (lf 14966161444) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 101158828146700) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237015) (lf 117660831105108) (lf 120960776224842) (lf 1237015)) (node (lf 1564855) (lf 864791190456238134) (lf 1564855) (lf 1564855)) (node (lf 137454927306954) (lf 122610043617348) (lf 137454927306954) (lf 137454927306954)) (node (lf 3424567) (lf 972868788909555732) (lf 3424567) (lf 3424567))) (node (node (lf 10537361557) (lf 918813495263854608) (lf 10537361557) (lf 10537361557)) (node (lf 59928551710789) (lf 12818571276) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 14765514860) (lf 2007157) (lf 2007157)) (node (lf 3539297) (lf 118759604289572) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4764917767) (lf 1080971123154092056) (lf 1044936275599491114) (lf 4764917767)) (node (lf 57727112241189) (lf 1134992876326617116) (lf 57727112241189) (lf 57727112241189)) (node (lf 138003542139083) (lf 105013292859412) (lf 138003542139083) (lf 138003542139083)) (node (lf 1711438235534573676) (lf 7748461248061741924360) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 1187857) (lf 16912449571) (lf 1044936275868319800) (lf 1187857)) (node (lf 9076653869361651826838) (lf 8043708253324154880046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693637) (lf 105014501408806) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 1098976173398310924) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 136352529055840) (lf 1044950569519480914) (lf 18143619751945)) (node (lf 1614019) (lf 9150503900445091135552) (lf 1614019) (lf 1614019)) (node (lf 7449960495) (lf 122609640030278) (lf 7449960495) (lf 7449960495)) (node (lf 3547567) (lf 972878684514353172) (lf 3547567) (lf 3547567))) (node (node (lf 778255) (lf 864774695634141208) (lf 778255) (lf 778255)) (node (lf 1071978770998050958) (lf 105012487602184) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138554908754148) (lf 74769609359368) (lf 138554908754148) (lf 138554908754148)) (node (lf 3375473) (lf 127550328717348) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2751668233) (lf 548904) (lf 7748515314347014651954) (lf 2751668233)) (node (lf 25841409253391) (lf 16643981352) (lf 25841409253391) (lf 25841409253391)) (node (lf 138553297944780) (lf 118757188689940) (lf 138553297944780) (lf 138553297944780)) (node (lf 1007727) (lf 120955406434312) (lf 1007727) (lf 1007727))) (node (node (lf 3422724115) (lf 1080971125435793466) (lf 8560235113882099269700) (lf 3422724115)) (node (lf 136901614297241) (lf 12482936890) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577798375) (lf 882810542271004722) (lf 16577798375) (lf 16577798375)) (node (lf 3473689) (lf 127550328717324) (lf 3473689) (lf 3473689))) (node (node (lf 119309428007061) (lf 9664004112) (lf 119309428007061) (lf 119309428007061)) (node (lf 47834057990151) (lf 981896874993287244) (lf 47834057990151) (lf 47834057990151)) (node (lf 13577380161132323242088) (lf 118760812568650) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293515) (lf 9002920916466635718676) (lf 3293515) (lf 3293515))) (node (node (lf 8191210140627507527822) (lf 7896071238244798824472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033483997203) (lf 118756383383560) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577650871) (lf 6789068426640514777096) (lf 16577650871) (lf 16577650871)) (node (lf 3506553) (lf 1099005860212703268) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597575) (lf 878285499884830736) (lf 7453367402570055188518) (lf 1597575)) (node (lf 319523) (lf 918820090991149084) (lf 319523) (lf 319523)) (node (lf 1531287650685190164) (lf 14965571596) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 136905641107641) (lf 74774038741000) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 42332338626571) (lf 918841538044854318) (lf 7453367412465659838520) (lf 42332338626571)) (node (lf 63225878437907) (lf 113256140750888) (lf 63225878437907) (lf 63225878437907)) (node (lf 876645) (lf 122609103093796) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 1044909887589253128) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182728842672787832836) (lf 112163273048140) (lf 14765719622) (lf 10182728842672787832836)) (node (lf 1581213) (lf 16912449620) (lf 1581213) (lf 1581213)) (node (lf 131957033582820) (lf 1044936275599810616) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424553) (lf 882786895388770324) (lf 3424553) (lf 3424553))) (node (node (lf 12550643867) (lf 7084369458605781860368) (lf 12550643867) (lf 12550643867)) (node (lf 129207314784459) (lf 119853210615892) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255332403) (lf 14765719647) (lf 8255332403) (lf 8255332403)) (node (lf 3359067) (lf 1044926379994693668) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 1080971122617221136) (lf 1098997067475222566) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 7527136358968959959068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564376728) (lf 115455096930316) (lf 14564376728) (lf 14564376728)) (node (lf 16980599027) (lf 120955406204936) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154239499) (lf 13087801408) (lf 909828287046959160) (lf 3154239499)) (node (lf 101717107957927) (lf 11677728814) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925315) (lf 860285396503117862) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 14495809548) (lf 3195139) (lf 3195139))) (node (node (lf 10268893331) (lf 131954482479188) (lf 1044956073385853002) (lf 10268893331)) (node (lf 1441222253865320504) (lf 1116992771199762486) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 68727060930637) (lf 1044942872669577284) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277113) (lf 1044916484390076436) (lf 3277113) (lf 3277113))) (node (node (lf 121506840682645) (lf 1134986279256752144) (lf 121506840682645) (lf 121506840682645)) (node (lf 1495254455082844172) (lf 127558314950719) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 66528306045013) (lf 134155183489119) (lf 66528306045013) (lf 66528306045013)) (node (lf 3260771) (lf 1098979471933243428) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 14764523562) (lf 11208302727)) (node (lf 31338833158153) (lf 95663149137960) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410684874907) (lf 122605478952980) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599029) (lf 828737105475076104) (lf 16980599029) (lf 16980599029))) (node (node (lf 1224996691971784716) (lf 878304194132918326) (lf 945863679390826564) (lf 1224996691971784716)) (node (lf 35737953558553) (lf 963865984212058158) (lf 35737953558553) (lf 35737953558553)) (node (lf 6778560549) (lf 105015306240042) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 118759604289548) (lf 3375377) (lf 3375377))) (node (node (lf 10330428900450345598984) (lf 684626310882066448) (lf 14765719660) (lf 10330428900450345598984)) (node (lf 5704884293) (lf 927847082797678656) (lf 5704884293) (lf 5704884293)) (node (lf 16175194343) (lf 14764728390) (lf 16175194343) (lf 16175194343)) (node (lf 3293509) (lf 9002839851673342902292) (lf 3293509) (lf 3293509))) (node (node (lf 1319055) (lf 7527055291976643887128) (lf 1319055) (lf 1319055)) (node (lf 16174915729) (lf 882810539452432392) (lf 16174915729) (lf 16174915729)) (node (lf 8121147479) (lf 74771488407560) (lf 8121147479) (lf 8121147479)) (node (lf 3506545) (lf 1044946171204288548) (lf 3506545) (lf 3506545)))) (node (node (node (lf 684626317392527492) (lf 107215269134376) (lf 9002893911361545863218) (lf 684626317392527492)) (node (lf 16040452263) (lf 100061195714600) (lf 16040452263) (lf 16040452263)) (node (lf 1135028616763637916) (lf 1044916484390248468) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 909407) (lf 972888579313844232) (lf 909407) (lf 909407))) (node (node (lf 5570453523) (lf 927847087293972544) (lf 1098997069488488516) (lf 5570453523)) (node (lf 1116998273120780440) (lf 113262583201856) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1108016365787996326) (lf 120959098306610) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473693) (lf 1044946171204288524) (lf 3473693) (lf 3473693))) (node (node (lf 119309428007049) (lf 79170474672144) (lf 119309428007049) (lf 119309428007049)) (node (lf 7047012361) (lf 963882476886474828) (lf 7047012361) (lf 7047012361)) (node (lf 1657395039200723048) (lf 1044946177043005514) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3408207) (lf 120960775782420) (lf 3408207) (lf 3408207))) (node (node (lf 6509830173) (lf 9150503878454858579992) (lf 6509830173) (lf 6509830173)) (node (lf 102158438002440724053245970) (lf 122610311561224) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515496) (lf 7748299118475156291592) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3375485) (lf 909818389160345638) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p28967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f267f18fc88937121424d436d808a0db22afc48f087915762af855d0991494e19b814305a149462ff924f8f5e1fc63f987f0a49b12140ff849693ab493492789d705c22752927c2ed05ce29ea926c2ef05ca0bac4f7524b90fe48fc445524989f21472923c05f008601fa780c3b7077a3c028aacf89220a10548aa52458d0a1a34335440d8b661032921c48f245a17cc21b52419e7a40e420a9026881b0444206523f890a1abc24b90bb230148f625c801f049d48ee0ed81e5030148e60f181f1030148de083840ea46b005c00f807ea46748a49165231803601fa917c48f088148b602f824ea45712342478408a45313f427d869a8547088c1515227841a0602912c35b020e10327f1cf27082a3f8a911c35b08191b4e3d486d2a443084c0c4521f910621341748900a43b089427c824aa36315fc392d1b10e4915ae05d827a8acf15ac2b384c8a437088404782729e233c4487d837f21c13c461c0837d22413bf677e8eeb076e3c42579c3d1076527b64f6921b15ce0bb4579521b85be0b9c58549ed93da278c17089e4a4331a343418630a42f1a7c32a52158772440a909c03b241d48460ed81e503050256110809504e5483e26b8362a39b0ef426b852f069e0884047803b04e647341b1475f8f521d7a906c1db03ca0622905c0f9007a105c8e291bd02451bbe3d486eea413162c2c2869aa40f0bbc2e352058c3e05dc04485d306460c12901c6690ba548063b086f18e921bc28ffce891d3a104c73451fd9d12105c74e51fb896a12dc32651f98aaa0cc405d827886871a84195820b0685126624286ab093147de26c852f0442023c8f18271235a1c3a8fac72b0dd547ce31f86b10d3547c630886230d351cae3fd872aa3df47bc12f82591f2d47be80782551f61062e0c584dd09b2442a0c5cfcd09aa3f3a0c3c18703ba062a8f6c11108210ae619782b8a2e30cac8b851eb8e9647a640787248363121424c81b123cf1eb437dc8030df519060a281888c7f190431f84c8849b089412651e5839e037a8edc195089d47062aa857ea19f155411a827aa19312141059171093242ee3a987b38f6a1eca3b8c63d03320c221b5c04706d51c862d9811105551b462d184c90bd21752116c4a9045a1522117c4d3045d1b2e38886c78ffa1b42025c04b2196138c85184e1219a1b2c76f46338c8a1a6a317c6330d0a18ba025c04b0d7b39641bf90b086d31c6c389423184c645ea025c04b23b614041b484e6845b1f343fd87b88097476c86784cb096612c4256804b1f6e08748e090a3008a433401591e51eae00f48f38231202613c4116870f0e2a1af436387b921921dc41a9852d095108c68ed90cf009612cc2588fb72382428c8f28f57007a433410e84cb095a12ac126905504ea14bc118870f0e2a1af4363872104e202548648771a1760f143b851e78b2a165c860811120dd1dc63b883b0a3cb41547db821d23b6433c02584b309624704851804500560414837859701e2132c86691e50e1e1af439582a30562041c86087b906aa12ac29784a909e2093c80951e59dbe478e10e8039046147862968544a3bf14bc2a251dd841a0612025c04b1f6e00e476f47cf8eb61c6e3f687ce8097012c02f9013045b087c2658fb704ae08b2025cfb70036012c85890cd0e1e1af43dc87210e36017c809821f09de0d448ed90cf099612cc2578257048a0ac482a852f0952165c83782af060e09cc0478edea39b473439051db89ca428c8e0c37b21611e2e1de8ede8ee31dc420b90c908a243023b8c78b23824322365cfb70072433c10e84cb04620ef41a784cb096212bc38787170d7a1b2c3b8875f06c647242098f5721924304083840f0892114485d80910a5a0e5a8ecc5f7029e0b528ebc0ed010547568bd91d38a2215128e8c21d0461473e3b891cd8ff61d621b4c02500220da48e5c3c7219105b600c8011010505860b6816103ed472626d803f08320d8a8e3c41701f204928e2c4dd0461470e2fb814f08694706224845121820d542ca80f9080146fe070880110061b828dec7150ddb1f5437651bb8ee21fec36a51b98c12185434d51b78276177c0af8605026b1be43da87f6825f190c2344089826a004c09740878112003c043454b8c1e188434d454789f20b14031824e893f152c24f85468203040c08081f6a36b12442b683d6a2ff089c8bf47698f521da28d9c6810afe20348d8c80f0fad46be3fd877086df0d5c1b747638d7a1d8a8cec357233946b63fd8720a3570d5c1b451a9868a0c123e3c14503ed1d96363878a8d831b043e3472f8d8e1cba396c6c10ec91c7638e87fd0e59469e3bb8722a34b15248d1c7710ff61f328d0c5490a8a1a7c2bf519f8ffa1c728cec4e506dd466e2c6851ea333041409947778d961dda8cbc35706d9465675c84e31d85464e3fd871aa3231c6c3fd873aa31f041c099518d8f621b963ee86e4a31705240a6802aa313052c0a3802aa30f050409f802aa30b190c0d08468a30702ec070518186560d0a2ecc1050555174e2ec84af0ba545fe08285a9055545f60ce81a1076142fe8be90bf077a427a8bec3bb077242a28bcc19f033a45e273ac37b070239d28bdc21d045945e6082802b09860ab28bbc06100c607da8bad17522ee00bc0198ea4a2ef45d46f780391ba145d60188037007a374a8b9d15f077a3c1a8b8c20b0681) (ReplayFast.packedGroup 6 0x1d0437d87e706160c240d981b50cae195440a808f0a5e165c07b80a70a8a1f348d6872b0f7209c415185e30ab21efa966c14305a94b2e05e83cf06fe15fa964c6fb0e0d1c0e381880aa58f06d493e80dea58b066422752c383be07b40c152c182860b5a95fc4f9257b017c12652bb89f2093295cc17f010d4ade35191808de71bcc0ad52b5834211aa959c07501c14ac61cc846aa55f1364956d27525570da42a452a9834e192c2354581823606ca2bdc5810ce215ea953c1fd146f1ab48c0499b93360c9451b4b298dce1d4a585c6af230128de51b8b2903fe266c91f832116152cb628886ab165a4702952c1872547050c17e52a18dca038294fc4e10a414a763ed857ea537064c0da5299836a479c24d52978c8611aa94ac371079d4a4e3aa87e08de71bec37946f98df21d4a4cdc99b1616495c594529182d207da4cdc31f13352cc69058082933728dc598899b16161a8c0fe91810ea61ecc24d8b28a51f065431c83ef08992b0e2888a778aa615fa4cdca37166229dc59481ff05222b0c4cd4b2d89361f7e3d987de958701d4143829315862cb405d869f0a224704946c6e901c14a2e3be86dea5133804943c0ed010d4a162ad827aa50713e4916527f83f649fa940c0e10dd215fa93fc0a7036a038c93ec6e50dfd49ee3b2875ca4cb18e4226525b8f5e1e5c214525583da0622921c49b0cae48ce3f387aca42b49e4909d18d01c1483e3df87aaa417016c02e81f6a3cb1b2438551dba3ca06d2374c6e90fc1471600c807e8f4b18e43d25183817a03828bcc6a1093543266f784171c411d1e3a387b695e704442d982ac902f003c00d8132902b195426a8656819f0ce4067481386b22bca408c2252485203e2ef925a9007089491941b183fe06c2400c22524c9125e35384968ffb0cac86447fb844e45e23f9c48724a91fb61dd92148fbb0ef4909456b866215aa3dac21d24151ea61a7920e8f4b121c8ed42a1807a4712117c21d045d088e11182a0845308741144279866209e2139c22104e509c611082708eaf081c8c142bb865e0aea122c21f0489090610f82408487087c121423f843e08fa13dc33104f50e561a98394857b0cbc15e422b843a08aa152c22305490d061958340867f0cac19f433d86560cf21b1c34f06c50ffe1aa83fe86f30d441bc43fb86aa0fea201c35508050ff61aa83fc889f121c22743cd89160f32384c7570e111d563ab87548e8f1d5c3a346e98eae1ba20ecc7b503b11c063da87008f0b1ed43c247498f6a1e92373c7b50dcd1be63da86f8801b1d2400647198e921c6236ec7490db91cce3a487328d931ea436446db8f521b6a3c6c7a90f191f6e3ee87da8f071f743c1476f8fba1dba3c8c7f30f211e5e3f987968edb1fcc3b647e7900620023d0c8030f411dee401877a8e87200c3a147bf901e1efa366c80f0d991e7e407879e8f27203c3c9477d901e1df23a0c80f0e811cd640787348fab1f543f3473f8faa1cfa3b9c7ed0ee51b663f686d88e7b1ff439e47b98ff61ee235dc7fb0d751e1e3fd87868d032054340480d90221a023e1c8170d011f0640986808f7f203434044a98f7e12a23dec7bd09511eee3dd84a88f731ee4254470d8f8612a2385c7c10951076638581d88e131c340ec47058e120762366c70503b10036366800c8d931b2400646c58d8a0032361c6c300191afe35f800c8d771aec0064309865a0c22185c32d06151136243844c8853122421444278912109a215c48908550f3e24583ce87270d4c1c9439786a60e5a1c8c353072110061aa8400892712142494495890a1252810c20b20410db61ab836c825f1234097522d844a48b291bc35b246d49e61048498a4ef1abc8b840958a6202528f6c5b323d947261a791c8a4eb13648f14771865a1dc21b5c35706d549ce2719196a30b11cc8c2523d808e46aa142c33905090f5e24883d688cb1234232436786ae0d9a1d9c35907650eb61ac83ac87570d641d545d9844e1762169c33705a50b5e19b82d685b30cdc16c440986b61022189c3350625093e112824e849708941254251844a0942153c227054d0aae11382aa88230d6c208440b86b6102a124c225049110e62478438886f123c21b4435891e10d2168c33705a10b5619b82d4855f089c15742a9844e0aa2156c22705590ebe1ac83ae87630d641d8440f86b6103a218c48f086110ce247843288db12342364469891a11a2233c48d08cd11ae246846aa2fb0d648be502385ee408a915c35b2455131e263923ca387123c8e14721844e1c828ecc33723b1151e1128546a33b011c8ce527183860222937c15d24db1ebc37ac7f30de949ae7d884191f7d1c1e38381d89e6f3cdc81f5269836e07da38fc7f30e3d490e0a2924303051e6e39c87b50f351cde3f98736a483171c3af87e89e6b3cd492052678dde1fa2932c06101960932141c4fd09f218aa067c69b050607da065c0cf019600aa879c4b9003e0932811c3370bda050c16a5021890a1abc24b4f799ef2105c2098f609ef33de420c90f2881b0d6c2064f37a046106479b4f35a4ca3cd420c9020a4cb105c2098f32a4c707f4930c1930365497e20b90f4a4bb106420b90f6a4b71a9c244925507de1e7c3d0880f10061eac3ca8497038e10a292cd24d03fe1edc0d987038eae1c0a92bc20b247d49560cc863d07de11327f1c2130301)) (q (ReplayFast.packedGroup 6 0x23c6714be586f60e045f2539d8ae2151269ecd3d09a613446484d3d9a7a137c6564d63a73a358c03e53c3808605d40404135826a057259fc2dd167d4f063ea85c6a77f06ac240536da6da298a683c5fd13350bfe2fc89ed05fe341a9dec00f003604c29bcc33706664de29dbc5fd04564bf697e8514a76b0e049db4d49866a0cdc6a48cd719ed358e9da8d3d1ac64d9c1be8c00a777023c05653b5a76a4edc9dcd36717bd4ede1bd936717c94ed61bf83811a494e7603e833706724e74255824aa76714bc3dc53b1a73201f29d7c00f06dd4eb619b833313d9315e019803118ad4eae35d93a98e1e45ea9ced39d00f9322e07b8c8aa74f0f2c9d2c0d70ae20f929d1c4dd1b914e8638787170d761bbc0508124a73f1e3438b539d866e0ce41b7800f04914e6e68a8daf0bfa368a9ccc337067248729cbc03d02b2322a9cac58d07c14e4e38b86db01614e460768080a71f13949c4538d812202c29c5c35109de1ee29c4c3c706cd4e1e270861b0ba212dc290538589c60d9a9c1c15106054e0619a833726ff04442d982aea6fb138c9bdc04506dd4dde0239272a4cf3314056520786720ccc98747318b2e03dc93382a30e621cac37787e3240e048a933c2e305ca336e09192670b8d335e2d482a899a74c140584ccd811e02c2662c6d90e25330619b833302ee187c17f4cbd997a45ea3cdc79b2699322e09191bd045d31762a28c21894614525e9c03d15cb048c8de917a80fb322c03e868b066e1a5c1998ae519b62b9c5318c211982097c17582e904c22f4c4cd89e319a618b40ba937315da317420c8cc498430cdc03e833319162b9453182fb05fa30843138ccc997b171c3ea871498431a2c34b8cd30c52098c0bf8bd295cb322c03e83370666298c57284e119a609841318cc117a60bec0bf8ccc95cb0cdc03e8339156a0cd45728c8b26ee308466b8cbd007249d4137826d0e2e1c4c36d871b26f60ed41de836719894dee19a83330a9202c432781ab064d4de69b482fca6ef322c26c8cd680fb01f4666536b89ca0db292dc5970b8d32fe2e387eb056f1c648e8407d866e0ccc03e82fb05b6322c9b5862702fe10ec6698bd304c60dfc53785e5027a4d3415ac79b085501f69b581ef0d16078434b833319824db403e862b056a3314271919726e6011c0c042b5866633049b6936b0d161a5c03e862d26ea10ec66d8c8b066a0cdc20c841318ba4cd40ba8cbf17a60ad415b825f14ce29bc92d8a72a6eb29b416e8b00a6e7138c1b6407d9982322c03e826104be334c5e9937186720ccc076930f8b1a0a6203eccc1066e0cd403e9335197e0adc15a833326da4c3c666536f8b4e48da987c33314ce4dac30d81750876334c5e98a6f14e6082c357837f261e10aa03ec33319824db4645936b03de078462e8181030a186c21d8cd304c2299c5378a6d14e6179409e807d26de4bd4662536f882a496e92d902080fb0ccc53386af06722964032807d12ee1d5c8c6934ea6db4db416e82e313c94db64e982df14cd4dae19b833313360bf466082e105ca299a9b4c68b066e1a5c199862b0c5205dc17d5367866e0ce49b2c05f04914d8e2aa857ca6c30cb431d87bea6bf4b948bd45ad8b6216b232bc63b0cad4d760a281828f33073c0704793817a1e643c987830f560f3c338934e8d971b2c8bd535b834e192c234532f8d424cba9acc0c3018a00aa9abcb2906814d560c993538c760c229a8c6af269f082424d534d8bca04f415d534b8e321c32919d2330cb51bfe3ed86fea2830b9c09c85e1057529de2878a76a277053c21c4efd8bbe18023f6cefd0fda43b41de91408217043c08581f69e1744ec78583b921f94d260228084a2e745cc87c53478d4e4b9e10292e6a68b0cd40cf81f6a58b0c2c3a1874c9617082c58545258c7a4b12291c52309561492981c2092605476e0fd86e70e02476a9a1c20925c34b84070533ba6760694153534180a2091299fc07302bd4cee390933b05514cf60ff9178a6534ca40d9533b8b6211a299cc7830f614cde16885f105594cd608282a6a667053c21b5331828a10da997c49b265b48cc32a52438d42490a976c01b02551e069768780a6574a2c070527d81c249f40d953298e021d12993c17701111eee36087baa3431b5436d87b90fa215448d084ed0f7d4c9605693238dba1d82139c27300a21c8e36487228ee71dcc36153218086482c015531fa466126a98ec04523554ac632192b0a63705d40445319895a12f42ea531789c2175298ac7a10f594c4e100807101c14c468c081b50e021d4a987c7930f56126a362c72f0d894c360cd819d00554c2e2d392248eff1e843bf530980e204ec98452818a2201d4940530982be1b8c07053078a924c1636e87d2a6074be493c53018bde1a6a97fc38b0ab60f322d6c5ad0d354bf63608710a5f71aec38791d0a5f31ec43ed86e50f5647a405d8555238215ac12e80e0a5ef064c31d830aa5eb13948cb47c7891e1f1a979c6a32302195c978c7e70e994bbe094812700551f063e092ed8f2e10aa975c07301c14ba6104807325cf126c936815e8dc71bd437152e58e321d82971c07301c64b868c6849aa5bf47a436f52dd83da060296dc63d0716113a96cd18905ad4b5e06083cea5ab07f491f52d38c9611b2968c371259f179409e842a8bc718ec0c9832d0d4207fc24287ab0f5a) (ReplayFast.packedGroup 6 0x1b6c38d86bf015a0ff69d3854480db00b4009801107fa01b423f87e31d5b0dfc75647e38fc646561bf8f708fc712b426586eb0fc637d61bf8f728fc7098c8bd87130e361c3c10e83550b2a1f8c6fa8f2186fe3da26fac52d07761ee4462c5050a891f8e2ca826322f61c543ea870f0f0e0ec422483fb08420dfc7b5843d0bf2171a375c37f1e411afe048852d274111fe25784ad0996381c6f78e091ba2165493a870f0e2e1c548d687870db61f542e4864f1c061afc6fa91f508920ec423f8dfd035602441dd80b08d7f0ab418380a11be501b625684cb005a004407c86bf0b2a01b43758e1f1ba623143c787870de21f8c2ca91c70b9206ac32784811c3523161aa83ff080211241d88e131c2a13bc048852d077624441ba91e48dd7165407c8355043a1bac6f587e9080211241d88ddf1bc213bc29684a91bce1f5437685c9238e193c0d5847e8fd308749ee46eb8b2a1bac3c787870e321f8c11785130b8d1bae3f4859501f20ffc2008449076239ec74180911d2a0dd437547e98b2a03e49f292750e1e1c5c38a87870dde1f5420091c70b9211240d5864f08fe3a42036c4cb00da4f02050c52f243501b607c835501421fa43f586ef00d9028626591950b2a03e41aa85c70bf24fac3c786f100db471c091806d161e2314050800ca7d7165407c83ff084210f49f4c37f1fa5465607c9194a7c70dfc89153c18b2a03e475d826322f61c3c38b87150f0e1bbc3ea83ff0802471c09185c90b8e108422481ab02a2193c2fc847f08863c1a8cfc2bf049d41ae27893409d770dfc75d46bf8d7e37b4645c37f1df11afe07c84af099600b4009835527823fe4751821d04c64e5c86d8c8b21360aac15882bf209241ac2788051011e09148cf86be9917098c07c802d0b42322c8bd81510e1e459c3c383ff084210fa9e0c0f9095e12b4265802d002600449e08e2124ea1c3c38b87130f0e1bbc38d812503563a749f18e4f23ea11241d8847f1d0a193c29683bb0a914f8e07c8e2124ea1c5c37781251d3a06ac156831b09014f0626593c11fb14f7e0a8843e9fb30dfc7ec53c181f200b48cac355043a098c8ca917aa7430eec1ca539f86fe421a8cac7170dde048c03693a115250ff625684cb27be46548b78ff722ca3c5493a939f01f200b400892750e2e1bbc0918151087e10841fe8449076245141dd8b0ea32b03e4265802d0b2a46547f58e93043a4f8c15084010e2e1c5422486ef0faa471c2e481ab0c9e11fc8ae519581f212b4265802d002246547fa8e9f1e264f8c2ca80f9005a00442008449076244b48a1805301221baa8cac59501f212b4265835527d246546f4821d27c60ffc200842108920ec477b8eff06e610f42fc852d278212a29f1c78f0de21c64091807722f51bae10e859501f20d5435d800d0dd61f8c3c781230b8e0ffc0a893e2a7d34f9470e859501f24fa41ff878f0f0e1bc43f191c70b9206ac32784811fe14fa69f2859501f20d542108fd700a64fa4488837327d6100422483b11fbe024429691e4a7d71e3c3c386f10fc6048c2e3815127c14fa607c83bb1fbe0ec4224843f080205443c793e78de2048a9f2c59501f208743da82a102a21c3c38a87870faa0ffc2e393e388424f862fc8442a7bf3e2c7c68f291d62165493a87150faa171c9ef85f9084210f47c053df8b2a49d438787150f0e1f541fd85c90892193c23b8f86a7bb4e7c150513b8bee44ea9edc04123a14696048852d077646941ca53d9807200cc6ee53d789be01048bd53ab988a0cd419981c327a530962d38451246d09b61368c2e93ab13742cb917b0e3b0a8c395870e84832754387917b09421274151871d048127568c9872b13a909b660d8093184e305461280f7275609b257bc6cd0e9509b603e8335066e0ce45768af704da2af29d5c0f709be010420c8c451882314c9d58c2927ab187c90153ab80fa0acc129917b0e1e464c39582a3094a091402c8c34a62307f4988426d84da137c020834f043e08d411e93aaa3eb03fc8fa53d38cd20c9a9e6c669090147d62d08400a36f0acc17847f98eaa1fe28d8c6a90c021fe43aa8340976f03dc01f812323ea0a8a4eac241094a0a8a049cc1b0536024c26f84dd1a911fde25b84af0a411f3e1b187cf0a89024e9dc8c15012630bc8d8807d0082094c8bd87170e2a1f543779381066e0ccc6258c3d01f21054091815118821fdc629859513aa171a3fbc151066e0ccc30d89ec812730bc9dc91b1182a01f40209381043e2edc61e874918a6024c1504749866a0cdc66b40938b2a105c07c835500fa087c194870f0e2e1c543c386ef0faa0ffc20091c70246171c2e485df027618e40ca81f90d3a18148db87f700a21d240ec86bb0126113a9e5c05102b201e29dcc335066e4cd29dac2950a3d4ec620985c6a36330bc1bd8c349ac70ce41998298845708ac692c3690a8901f603e8d25066e0ce49e54d2580fa46c49dc8d251ac546c69da8d6380fa4d9c9d88dc327624f449e68c4b09b230040198d63076a33cc93a808f0e1e1c5c38991ad0db61c6c13880ad0a8a15242aa869f236215aa9e8c52f19e54f3e3e886db27754f3603e93b1195a325c9b3837f17992f7e5ef8d2586fe34929e5c24b095609240079196a76b4ed403e4c57807a315c5e453c98b4e488a9cec52d2739358e03e93991ac54f1e30d851aa78b))) (q (q (ReplayFast.packedGroup 6 0x26e46424b5d82ee369a567d20102411f5e3eb8295159d2d065a08d831b8e0eec6274b41891a12441d583ad15be12b4008836f1a812b7e62783bd1b8d2b3e24883e29373106420a8dcd0f3a36623f0c49107c11f5e4fb848f0fae0b6c3f0834516d11f8624787fd17511f5e16d848f09220d1456f86ab0fae2d748b887530ea21ecc3ed927913720a2463f857e8faf1aac1a282db091e154c2bf87e10eaa49dc3eb8c5d13591f5e16d85530d5615fc3f0875524ee1f5c8f48345091e0a240768a8b159e3014060827b04aa32c256fc34505b6123c2488b9116ce35ac4e0828915522b7c248848f172203043568553177e15fc3eb91e9219e2d046d382f70abd35ae3568553040e322e606834098ff123c24885550aa62b5262ec6ab24f2283e3ef857e941b1b643614a038d5a0cfa4fbc48f141a0b6c5018a0f052627dc3fec6af0ff9280e2478a0d0d561244501855305b615fc3f0875524ee0d144fb4c0da53a1d425e4c0d707d128ee97886548f9f017c02181732721194e247848d0ca51e762d3922a8ca7041c20546338c3e11022cfc35b23d916760e1847a8a5714b4294c4d70f9d0a962cf863b0549110e24285bd092e493c30044258d6a18c2211c6b30c650af60859222854316742d08308811b0114046806d078e3a72046c08d008a00b41508e1f09ba105c2ca80f9000e1c3c38b87150f0e1bbc3ea83ff0246171c21081510bf2110c74a42a1811a105c036804509aa0a849f283c71d210a860368045078e386a046c06d078e011c0228e0280db00141b3404d8c861192003c21d054100160228047005a004c008800f06ba0fb426584ad09ca0d94271806d000e105c07c808d009a3a8c8fe90c91822304c6f68c0d1d2e303c93a870f0e2e1c4c3b191af0dde1b6c38d8423094e12942cc83f10b3a013c74283b1075e115c1e883cb1cfa0de4002805700aa10940d581af035a12040ec864f0579109608f80a902a2035c61083ea884749d438886c10e261c6c38b86db0dde1c3c3c391af043a303c6068c13182203e41aa804f1d0a0ec41d7845707a2112473e840309de109421184210f7210f421f85290a5617e40a8811f035606bc0d684810d621a6c3098e6104c214541ba85750d761f0c04581d8809b003c0088013005a001c20b808d009a322a23fc477064a11e21fec3eb0c9e15c42a1404d801e0044009802d000e105c0468fd9001e0044009802d000e105c046804d06fe44c2026c00f0022004c0168007082e0234265804d06fe098c016917b0e261c6c38b86db0e1e46bc027911281b314542b883ea809f14b41dd86bf07fa03ea026c263005a132c8bd87130e361c5c36986ef0e1e1e1c07c8417095a00441d883af06fe013406b80d922560fac2b8811f0356029c240864f093d01362568011075e0ec407c8417005a036408f8079035606bc0d68051009e013403e848d0892132c1e88d6f1ad644ac38481d908ae1e74240864f0cce1a6c2ed842b0806129c2ce82bd8a8615d42b987c281b312340a8815907a244946b6912b2172115c2238f4101b10236255916f1fee3c540468ea081f702441dd80ac81b3189434d408da4ea1c3c10e80f9005a0d54046904700a21aec0479068811b003c126827523ee41a2003c4ad0956001c7c58f8d1e523814758821d24ea3e1c38787170e2646bc36986db0e3611fc7ba83b1075e116422b8449011a095479c824d04ea47dc79f408d87963ac47c08f87235e11fc7ba87870ec616546418c7f1902321425784cb06aa0f4c1e88bc91ede15c40298c2102a201e406c80db0b1e1a6c2ed808d01f61aec201809f084a127c2a281d90ca6194429487c281f7176c7588c8318fe320464280ff01f60fcc7a581d90e120de439c87b7094613cc24a85451e720af47b880a7059628ea046c35501fa023435d4c21888e3d0435a869a9793320464283eb07a2035c7b7805300f2054421f8f4108421a6c20180091e5511fe04883bb0d7e3174056400789560d540038e071bde38246e8821d0b2a380470192750e1e1c5438987110faa1c6c3608df3184212b4265847f077637f41d883af08b22f226f9c2571be2093413a91f71be530862658dfb09de1ee429c850d0b852f265e58bc909960f4c6fd84ef0a2a17e42fe84471bee1bae0be816b03ed11fe24f85450b7a3082003c4cb1d5a11fc8ca8df5095e12b426586eb000e3c828f2c477034212027a3c477090231a60d0846c98bb0f2c06b83e2800f098c8bd87150faa1c5c36d870f0f0e16541d883af08920dfc62e8005000e100c2108f6b1eda10f46348481035601a40544c698bf2193c2e14c5d84c645ec387837f08921e1c10e859506aa31a435d840308423dac131917b0e221b04389871b0e2e1b4c21e843f0bf2054403c80d7013e0fac2b88c5c98d3098c8bd837f091a1c4436087130e361c5c36d86d3001203fc07d80fd1e8e3dac7b68c6b08b2115c1e983d118d201e479581511e821a6a634cf6d1ed631a46358c6d01ae036406d83eb03b215c42c7869b0bb63d047b884810c9e150c25185290a5614542fd87c29ee308340fb82cd05553d0622385eb087d3cae05480790356054424086b1088d11fe23f8f8f1e563dc42988f409ee308c4387821d0b2a0d543dc84ef1ee111fe23f86ea8fc7193c9df447f877614b4048826322f61c3c38b8713235e) (ReplayFast.packedGroup 6 0x7c434a82d509de13c42749239245a332a62fc4ef0a02045460cc2a118712a5630f8a949703017c9a447e1854230623e8c37b1a6d0dde11084cd27650a8605587d106ee0a846028c668fa304ac1bb80ab19562d9c64a8ca51a820dec1c08be6825702ac0958c891ad20dfc6058d411b5904ae1bb812b092231f41e187e10f9f0a541f142a186f631ba095cb810a5e0ddc01c80ab09a6123424882a119620eb41d580110032008425a84ad0f9e1f448bd8e0704c2095c09591d28fa314bc24887170e261b6c38d93bb274a15123e7c3bd06d600e4269821d1a52231469983510fa21c3c8bd8e0704c2095c3e747d18a5e46b43dc80a10b4216541838cf91ba23532095c08f0f9a1f448d686db04e2333413a81ab049a04ac5ea817319850a861da8b810a5e00e405584d30542333436e86db0fa61c5c8ea42a186ee2e041da852f007202ac269849107820a842a2857118be1c5c36d8bc92775317e01c84d30a2245ea150c52f011e00e4269821d0f9a1f443e991ad0db61c640508271277645ec7038193017607ec13082570f9e03841a786df06f614243a086531aae0a843dc4b8186ee317c5c08cf10786123423c4b81838633c25bbc1ab08f126d61b19323016124d60fd927c86ef24d41bb8b81196e26d41dd852d01220d4c7c580ab099a313c64f917b04c22ddc6764d13a35e1afa5bbc0ed1a822ddc0b98d1699db381c10e84cd0ca612345f98c130b2a2f9c0e184ef08f6193c1164c9f86ee2e042468c9f17a2371c7ec8c94993f3504652493586ee24d45c04c4f891a1c5c38986db21912dde021923102611f3e5f18d0b0f9e33224dacf8b196e327c49a80ab091a070c4da8b77189d26d63298d751b16165410e8355015626d426691711a2609848bd8ced27661c3a8b8c1c302e60222864c71b01621524834c1ab17393f661c080aa848713c4028825d04853e2e01c802f007632545e88d87878e4c7265bcd87007232da703c4d30461361e7c58c0b1b0e02ac65b826309a64ea4703809106a6087426986bb22f603c438b86db1fb2011c1c08d469fb3124409981ab015202c406b83b507c53e2e0218f3f00363d2e0e181329e7f010c8eb4e0780a635a26e6c5e10f7d371e0e18b769b6b03b41f14da789de326a627cc4f1a592e061bb8c6f1702319c1bd80aa9b3305fc2224b81970202aa6c1c48d0cd211da5c0c3c706fe4c745e54b77878e11e21bbc37718f92dd62778c6e96e3004c8cb4a9582ee48ba4dac4ef1aa124660ba9286922b02f49a14911891e4f82462c4ef1a510fe6076924686ef0ddc1fc477781da0fa21fccda107ef1a2434a8e0717190dde63e8f2b1afa34ec1e483b9007602ac268879d1b2602441a9848f091a12441fb8b7516ee2dc4488836307f21d6435d83771ac10fde1dc803b015613443ce8d9301220d4c2478da11b7614b43bb844b07de0fd41fb8b7f122a23145c085450f9a350414a86bb17fe2a5403389b4918b14b45de8353090612442b886ab09260f9c3d587b101ae1f6c8d080fa8eef14b42688353091e123448c8b7d072e0fc48d787770f9a23143854d41891e05d421f4c8582fe48ba627c38117d92e66272836d1e7e2e325b4c4d323c52d0608282ac95ef137c9ed4acf999a4c8c3d449b9891a19a41e384768faf2a2416f8a7e8eb72bdc1a046f1878e0dba055c0ab02a22e62090d24f0c0902ae6da80ab1a8212343ad847b024226e40e18c84824312343ad847b035602ac6a08c4f00761f5c6c18dc7076e123c3d487610de2070c6428acf02423664078840a8eb702ac6a08c4f00761f5c6c18dc709ae0edc296864f0cd237345a087a90eb61c6c2a44b418832104c5b48c8481571f5c6c18dc7015612347b88d991b6a2d041f78c4f07760f1c23b847916f20c8c92b8b4c968336d47b88d991e9637345cc86890d2a2d0420b8c851c0e369a5a0c48d078e2d045bb4f71891e1234205922b002612bc8cb4f4b89ca2e646d3836d1e563cfe91c861f0abd3cae2728f21808e465a756c3b906c5381e0bb8dfd8c56157a6fdc36325ca4f6a658c48f091a12441d683ab004212f420847d7891e12343eb8d99092232c41d98021081533d69f3876099631f5c6cc84bd24551f5e62787d719612efe1e184788faf2efc642848d0fae0ed41c78db48faf2efc64287d7038636d23ebcdc719ea1f5c36d871724e91f5e01c8dc709224eec06b87d71a820f041f147d786aa12346fd84130fae36d26fdc7dd0ec237ce38c92749ba3041463fc5a905592efe6e38bbf159e30146a04b67878a2d9a602c3c116cd2b3e01b80f906aa105456787dc8faf1f5c6e64bbf9b6a06ac2468479078636d25cec64f08f52e666d38b8d891e10fa2cec64f0b392da63298d9896cf123424883ad07560044256836e95bf123c246859e940f01049af836293ef041409840ab9b6a11fc1e38d41015626e464286531b32104c6e68935891a070c3ebc66908f511fe246847e871f070c23c40ab8fae123c5038db5015635041c7931d247a48e21c7c3c71b6902ae0558d830786123c56f8b74815712342478b99173612445c6893507160e3c4fb8b9d0aa6371c62787dd00761d8436e8c5d0d5602ac5b0c1ff16bb283c24d49f78ae2123c2488b8d091a2e641c58dc7189e00ec29547d7891e27dc3eb8db5078e35045ae834516c2495c5cd4b5d96ba)) (q (ReplayFast.packedGroup 6 0x3c4c1dc9106a3431ecc2494efd821a3bf23a6c7a10e99467e085840ea30b00e48c293baa32b00e40009185998a45ea75ec6271d79448e74a90fd06fa448a8b8c6270a45451e0e681b298331cdc60c50cf8bf2148a864c4190c652a0e54782e1150541ae031824e9fc33f3476283b91fc140b635380b29f8711bc3354fb3834e0c4a7c5c3410ff2181278bcb090ffa2c9a221c5e1088539d67498e751ccd39f673e8ea106f639ba77ec30d05593af630f84e69d5b1a9c703c205093537ee7d88dfb1c1d37f600891c49bf70df47d94dc786fe0e048734dad8bfa459a6d3c63d241d048608584108167048424d40af8bc21812000c0b3000202ba3ecc7f10fb136666cc8fc307763ae26ccc3bd076e3af26c5d10b228e0ee478b4d8381ee0ffa550c033154108ae26c822a857b1e7415e4d7584024b8a409c53310252e061038b8089d700fc2754d6984b24f2a221c69d0885200e9b388028c67137c3194cfb807245ea676c03d22f52f9601d8eac88470cd42114bdf97ca2f7a674c0c125fd33560cc92da999f082491f4497890a125a665c331219d33260198e06998709748354cbd80824f6265dc1fd256d32de23792b08fbb0d3c3ee4cb1891a4612213c42719a9327e7d18f1908323e5a644c08f0a5e09c2642c4510761317e0808132989f17dc99944f789ea13dc34d4c2384a646da60cc5e105712f9e355853f24664cf25eac1a108d12ee60f281dd03892e6629983b297030cf48f5856a96eb10647c34b7187020df48164ae580fa095c1298d1c95430954365c6cb00f12a562d682ac9223124406481f690a3080c0ae484f909e214426448c5945e2c0408d89e48f0b154c05e87530ea21b9c3c287db259603823e0c56509911e6e05e8553079d1da62d485d08e5f0f0c378c09908b20ec2319c0411bf517ee35886288b8f461c0c0452b8fe64c5424a450983fe06ca0dac1ff0369131e3538efc87ff165c151412b87fe04ac4dc8da082570ffc3e8812a87ff131c295812b0a12325426983ff024600f43ce8d3301f2123c9ef8ae487ff14043f08d4107fd14ae29584e50a023c843f0452b822a2e62284c4c70a56171c08a8b990a56325468582630c3e14245f145c78a020a843f08a95185914ae1308265192a4dac5e8450982fe46a2283c1750881109e28084270542308a213c12b084e0dec66444a9a6ea2bb2213c115199e2e64667812b0d12123c34a8501171a10f4315817f06fe2f5215ac34505f9048e15a812b02460dec1ff412382560dec2548427007a134c15a8d3709da342c130917b024617e42af41238e221b042698123092214542b8877689db123c30f8d988953109c269821d056a04ac1a88123091e123424884c71992353420b8d3306b647b4205922b19f203c401084b70b2212f41d98d2d06fe2f8c91682b105461cbc254853119c9131e1bd812a884f0ad42138c95083232ea213c427056a04ac3ce837b1a65109e15a841519290ffe1bf8be2856b04ac15a84af245613941ff8d87084d129e1e391aa856b0db4095848f091a0ad4213840b00261bc2213c11506fe2fcc20b8c1317322fe215ac1151b420ad45cc83ff9b82105c6c942b5891e12345b8840a84631da438b412b9936140460c812b17ce00cc13184d304620ad46ab8417082a35c46948d611b062d9c1da8c391aa235a48bd80910a5a313a15ac4ed091e12341ad91ed0f3a102c9158cfb1ae2006c25b89d50562332c1288c3904ea35a48fb8ce8846313b46ad812b17ce00cc13184d322f61c3c38a872b0f0e1f549cb8ae5199634440a88153046233ec15a8d57084e0ffc4ea879d1ae1109e2478aa087ff1e6c21342b58b420a8c1ff934d0bca0ad2118c2bf098e08c46b884a71222171a276c0f901ee13b46ab85b319f504ae0768ccb00be04ac25b84b5091e1234248850107d20f8c2b883b5010635a40088013005a010c02283b308221f846948d511aae105429544ed891e123407880f90822355a253c48f091a16542cb8d5723da33ea095cc9b025613b4694412b894e33ec6588d1104c2134c56f8d5706aa1404020917b0e2e1d7c61c812b082a1f746b444ed894e33ec6588d5b0a023222275c4151d59129e665805f03e21a5414d84a705aa093a253cccb245a4af464d8c5f09a609d46658ce9187200f404791d10e1e46b43958271094e32da118c48f0c65048e27784f10a022dd46ad8507118a332c1188be7024612763f08a9507ed08c60bf8b80824713bc27885091ae213a46658b75177213b4275849d094a123c241848d0062369c118870f0e2e1c5439587870dde1f5465b81231aae32f4205412381f2105c1ff81230802171c2e4813b0bf618e43e0450989de141c46281151732356a283c4ef0a12141c20c8415193e35c2283c4ef1ab62dd42838d710c3e321265ec01b049d32de15882bf19f603dc1514c8589de356c5ba8381190a2f9a283c509007e141c6d3450989de356c5ba85010fc2369c3298a950082355c6b884130a0f127425285070a1232f2658cccb00be467a64fc79d1aad319e01e812296eb2dd42778d5a96eb2dd4633811518df48e45c64c6789de317e2808c1896eb2e3462f8adf09de355c6a08b7518de319c07c849d02a2048c37687150a1245ec6d34c898d121a549b58dfc98df13bc20a8417118a4dac6b84c67807a369a62fcc5f171a) (ReplayFast.packedGroup 6 0xf48bd91bda37a047a9f6c20727d94a563be9294a5e3169c20452c9896e146a8acd159221135ae978857e8fb31f642bf4b138d4a4ffa28bc5190a2e18fa095c12b01551d6e26f841501f22f4a0aecb1d160226446b58b1282ab07e40aa815902a61d6a0aac1f902ba06cc0aa92c896c31aac5b05413a2ca0dfc89253c781f203dc83b44f589ea4f1a978c7d90bfd35a60188d68a5af137ca09522b8d4a4bc2769c55b25ad2cee321922a966717dc7694a7d94fa2cec5998b5696770b741758b3a96670b945995437a1963edc12b9012a02f405c130825b1f35405e7f58253207927fe80b943713fe2d5aa1bc2eb05de27ca936c20524d950d612d82611f39406e80d82571f7d50ce80a90d104ae3ee24ffc2e913fd50c627a84e30a3d09ae135871f0e9d50be4a3894f07de24faa16c25722b115be27a856ea857057c37c833ca853017c86354278132117c0d45159a2b210547c6542388261064a1182571ef92d1e5a38257284b49748845411a84650447965423882610647915415a212095c8134b479e3e3ccc12b8f6494ff0b8453f4b37966e0b741758b469c5f38bca0a826304aa410227dc4fb049529f654d8a8505c229f2949ce931c5a095c70c5003950a1ff454b4e339c6641147fa82551d3d38ce8018e1f04ae38ca801c26320052db69498a36966f2db41728b36a8432a3454082e1155d507e10581ff143950766ef837b1bd14fe61c0837d225d4a4e94993f89c5f38bc70d82571d31506e76182551d9d506612f8255203537566ea82571bd1505e761825d1d6950567f8825d1f39503e79a8255281d492e8c38fe2a02f276454d82ed1509400e7d0825d1fe93eee7a78f5f08263d527cad24b1116082c43f4e0b9f2a3eec70e8e0b04b6383a7ddcfbb04c2094c7184fbba00639727cacf9504ca096412f8f9e9f2b405c7ca825d1f75405e1318255202d504e26b84d11fe9441e26984d909be441a863c4fb0499400e12b8e249ccb399420c8415218d39968558417214137fe6c190029bf339946fc8dff08263822732ce65083210547474e659cde105c7325411882a3f9a711ce4104ae388aa07cf3504ba3fdc92e8f289f8b3f1478f84171f9d06d60ff81b4a81b0144550540b9cb23edc12a90129567111c21e814508712a0e5418ab296bb1aac5ae5409a4ae2a3a5c5c5130a222e2a800d00104ba098c7c850019f52095480054078b2a170a088c5b30221501610989f8a807137c8c253078a5e023c98380aca783135c0c548f991f223d446f89d185c21ff24e5c9d113954c460ff93c0981b1ab460692a69833064c98849f98302061c0a2843c85cf0b9c60c49cb939627e29f6c6a927da0d02a00c10b08154ffe24c850d141d4ff6286857e9ef7082c10188529ec73dec2098f62a7f7134c8c253f98d5a15f29fbc7df0af52d165a282df14254fd61be8ef6a7e742ec58545798d5a15e49f8d293146d27464e5820303fa27423a3d33d0e8e4bda9f7c1e503da026c8c352998a660f441d5513d84124a62786cf0d077644f294cc0a725314fb63fc8602a7d72bcc89d53e780b2091215cc67d0571195e29f865695b302f405d8ad8a7cb4d2420753e18416126a9efc6a70bbe02ca088c111081d4f76730837d21554f6e2f082e11f15471602c91c4a7b3082481653cb9de60dfc784446588ca06a291fc68f0d2648fa9e0c1930369462e01c918aa77f42c4865837b21454ece3568340a753041c09653a796062bd458287f316014e962d482aaa5e31a9c3548b6a9f171aa47c549cb841607fc10289caa2bb12ac9d2511fa23e45741bf8e908c0f4bc4303502b89e240aa4fcc9f903f229029d2c4ad0add4e8629983aea72f143474c9375a24e0df48805367801e004406a4da7890a369c92644438412110a9afc37126be126a98fc4f50a3d142608d820100e6125498f87ad039a14229afd33925ad4d2625b84bd0add20362458cd50c7a20320aec1f906821d3c3a986f50e02057260cc1390bc204d20a5c2d505a6052c126470598321c128a3c225044e0b4a0aed14702b94cce9b0863b0ffe1952406c7a110194ca69aa819326511f062b487c0a6471a742de8600a63f046c24a926da4da056a3c5d0cd0f16428a97fc47b07914bc61ad8430a5cb0b8405752e386be429a96dc14305ee4882965c63d0332113295bcfd706fa3f2a8c5c4d922f5181e8c584368c07181c3378602a56339c4888838121b94a7617280aea4fb06840e2526f8b7a19524b6c1ff12d906d60da8494a3db10dc8f68430a48f488c236477f99aa1dfc674523f88da079421c5201840a04e490045098df614221e7c0c1027a0f3a381c6550e0606ca919d31f0cad0f3e1b885e5079d0ae639b82b8a45f2dc4812522b88e64ad2506ca0d016104d609a8600a41f008400d80d4a40349bc24a51fd829e0b623c0c13d085106d68f381b4879f1e041e751f5841e24428f6c149081d47ae1af8ee89ec33d847b5837b1f01478e2358465034a488a1dfc35f077d1eee3558492871b0e343dd4e759e2239d27e0c38106fe3f028eac04106c542fe35792e69dcb04340fb4edda17e3b9476c83b71db9194632887bea3a73a7c74083bb1bd1171e25984b10b8d471627983789dab0edc3d441a3834e068c2074ed3829e0b5a6ebcdd71da60dfc76a512d9d3e441c1be912c8e6b1cd415d51b7a286)))) (q (q (q (ReplayFast.packedGroup 6 0x34540c289ec954333bc0478ca102aa00e43c187170db602a406b833906664c3ca264783994249d46d441559b3a0ccc19a81ab064e193c3348da91b5e1354620815504ee150c3e9871924ea328213bc52f19dd0556199833503560c9c3348daf1b5213546508c4119de14bc32792ad014e33c463a803923a21c3c8d6921b032601f48fb82770f06024c1e38bbb03de0ca40f0931d17ea060c02888c515421ab40aa4cf18f06024c671c3c72479336e06b82988f071e0c6d44cd181e2103a3c1ccef09ae31041de803b19421e0c0d58ccd0db61c5c8e8478399de310465083bd0a5e135c19a8333255a193c19343cd891e4c021c5c5ad055d07261c5863d0332335450587a303921e0c1e64cc58b2a03e466d4cab84fa0932648c101026204cc0b2926881c7010ca2540dd81ba07240714c7d8d4a1d3c3a887f10fb6513c3024c63840e30be05e932b0f35282e24d9315089d282695381932589259e50489db185e0a444b3831f139e07ec1908a0b18931a7ca244c2f850e278232bc69f0cad28261498a08980b12ac25b85d697ff4fdc93c4bd381a616ac8cf4bbd85d649da5c5c55518b92a6e2298408953339947dd49d5822244ea458c0ff24411fbe349942905ad1d0e2fe8ef88e731a3421c473589be134c853470797162a6c2868a988db300e48e88cc501511b0e85190c1082a3d5a2e4d09121c1164625d84b30a390bfe25a84ad0a350a7619b81471dca09be2f682d48127024c6488ce3185e350c050823da35a08e63879274812732446178039012601f4648821f19c630bc6a193c524ea47dc3878239047a08d443b86ba847332446178d4324ea1c3c67191f7278a01f410f833711621aec11b8a6281270ce419b807d1922024c10f800b053a0a7c55a8ce3185e350c13784d924ea1c3c3dc823914c5024e6488335066e0ccc67b8d4926fe024c99a82a91a5e00e463185910f6a105c0a882ff197d152626c8d252315120e30d929e875704040218c5f026206e40b041c79f0643f420a914c8167156c1e740af8d4e144c1728235015e02cc3f781c70e690dae297854882474c1466640958442023c35d40579956312401c8057291e1634248836b0eee2ffa02bc36b17fe123424886c31a76015c6be8095075612b49bd40958d8634ec02b83c11af9015e02b84d91b75015e624809106d62ffc3618d3b1ac20d4401c821d22f61c5c38986db0e36025489286c900b2048c9b580571b81048e091937301550256048849105424df41da80ad01ae0fa49ce8dba80af523401c917b0e2a1f5438b86ef0e1e46b40488351043a2ef424191250d922f4c09285c9197e016402b805503f206b438381d90e861ce48a089d526aa025467846c3989200e426f917b0e2e1d7c36186950db237043ce8d93082a0a846d0861b15651b6620c8413292231f2361c7dd1b750dae1b58d7d180a34021b5c6c31b821374624803906d6523c12a8cd109f21b64680d4931a751b66271919a86d702441a986d900720874248917b29261c3c38b8d3b0d761b6c8928c7d0542138c1b580d729290dae05683b506d51b0e36186d980a63582361cc490d861b646be83bb1b751b666dd83bd180a34ea361cc4919e2023ca498d3b09ca1e746c983550d8603c489280ff18fa34040238dd10b5204cc18e85d68d8700e410e84910d921b0c38b86d9199202b406b80ab292b16341f4549386fa3582a48c6531b25449607c80f72249523e055825702563704a46948f0246144c65f548f85423122a46c5970b2a44966808adf1b254246892841322293d3607c8401882e16542004f49a1223d342098f48a123106420a9090a17749e485d93b28f4317ac21847958f421e52a45c2e3153d52260a29487841a060aa42c293064d520e28685fe96d7202c3aa9180968b2d145b5548189ca0d9aa3fc4e10ba104b60dc812ca8fb0be414c547b9a6a104c6c684511b3d51e62b0931ea8ef07b421c547583ce11b2a39c64308d94b4e0d392d28c8f191c32484c8971f122c2428b8ea8e31ad42f58628a8df09848bd527b8a5e4aaa1c9c48b090e0e4a1fdc487091216541fd47a9890e122420985950f5249ec1fd43918916121c2968390a8db0984676439381220e4aa25c107005548862d082a280f701ec91047058aa62d8207ac43b289503ce07a80f301ee1c1295bc5cd0b9e1f028bbc3370bda1a6a82cc6ad28913f062f5862a9e1345dc1284e39a0b241741bf8e389de73ba4779837b1e11387670e8fc1256d51ae4bb807313a5387670e8e1106f6384aa34c07700ea2582a33c5f3086d51960998182a8c712d42568520a8c316b41544cbf89ba32faa2fc5bd133516ae2d785ab0d3551762f7869b0b5e10e2996c4f9049d168e2d285a30d354ace2719388a50b081c9594d17a65a124a060c0c12509345668b8d1503ed516e2f485e709914d5e1039356a8b30bdc960545781f646ec35f5357a6ae038299fc201267d1be637c93b2a8ab0e9c1eb54538d6219aaa28c6a5269e1ebc3d887f10fb617fca27c67b0afd513603e8ca104ae368aa25c5eb086d2b3e1de8acea893155405d9280a88f48440e253dda7ba42e2a22c129024e0ce406581f7033a4bbaa21c50d14e951061128284a87f005400e8082a87b15549fe543b8a1a47023c2c2070d5a1e148c053fd8d4a4ff26b5c50d1ad550e60a18180a7ff) (ReplayFast.packedGroup 6 0x22fa995c1e503094c961ac83e107d64c5606483d6a6031a8c9ab432b86560cc441788a6a5f7253496988f4a5af1ab42bf52d18aa61554497907d114d4b168798aa0914741f445152ad8aaa24c294fc6390d461952948c345117d4a3e1478082a4fb07ac34d48b3916644ec466473389b6165c45887330fd64ec2169c5ed05a549de07c93fe880712242438402a4d3087401c809125f5488610e84d90a5a4d2c8e84a0789be281a90ac28f21e5420e48780ed2106243a785c293117d3bee7858efb21d60eec7744efb876e3bea8fec0ed121d3bee1de8efaa3e7221c1b88882a36b14b41db8544921f12c41ab84b9233639d244fc5550aa6227c83e890ea29f1a34341862c9ef34fcc9f0495b89e64f9a455cf7921fe3e1420a914e911f23b489d8948815f20bc00f8025015e03540d58907117e0ccc014801f096200941ab84b9002e020c2908e75088e10f410a87c7062e06a2057c8bf105e0a5c05788a91156154c58940af892a1eac3be8ed306e202bc8da85110a1a223a057c35b12b6251c89d88eb015e22328dac55b16c1241e2378906a3430d641ad947281bf02ec10480dea33f0f6423b514da3421f0a8a0c1ff0d424a3c98a849aa24b14442bf5107887e3d0421c482f851220ba871c35706b211d41e450c1858e093a84ac27d03ed4246a0b82632835423e474913b128920de415913b106d42163538492905f20bc1469084941f283c24950898fb64ff2842d07d07d1255e84289570d56256a842c6a50d4e254a485c861227621a2483c35906b601322f1c5e3267924060a2843290ff0d5c1ac87ec905f0a2c43f882f00ea242c83e8901017a42044835083803e005c041507d8ada41f2840c20924291e4e1b8879325a141f61ac80d307ad3e1e8a884151f0d41ee1ac856107ad41de8a490f90826458283ac61b262d41ce8808e69209b0dfc8714fe181a646d27e6c8e5227624da7ddcc7f15e604340974f838bda0b4c141814a9e8b16bc2044ee5841a4d126cccd991fc13996106927c9c97004c00881bb0351392634d845d0dad391e7ad90a7082a4312057c5e1015d39166e183bd189537068d584790fd936ee358843f0c610e161af83849b5f1ac43184dad8d261a1c3184da9a20e4b5c7e684cd1f95368e2e685cf099136866d691629b3b0834a228184860317ac2fb83009b273e0c20c91669afb065431c8a0a9ad31f7401d93249ac317b416c4d49812202b24fac97b05c225e24b3c96713e9350e03691aa886b05142f5843b0869340699c927899a313e43c34bbb8f3e4e9a3efc7df0bf52ca61728ae68fbf4adc2e791f28f7b1f7c8e044978412125a3c3c14320d51dae2fb91fc8ecf1144088473b842a50e2363c10b08a250045fa842f097a1e1a200c45903510ff61de8bbb20f20ef45dd83bb20ea0ff404b8099003200440498cf90e76391420081f702d24e42200c0eb02f637f21fec401077a2eec1fe8e4506fe41ca1fec3b501da0f8c1de8bbb01da0eec83a907b08021b1c803904d0a5e023c278821f076a1b3c266809319f20f2c1e8907306a201643b59077165211641fe8379084241e41f585710b1e1a6c3b3907f0b2a1ef438d85430c9e06ec23e47678c1610f21fec3bd177641ec200904d0a5e13341da87670e360ff48f2476b86a2114464284bd246e3d1401b8d010ed633440064d0186f210842044b2997760ef41dd907507a603b4043809319f241e40bd92908d8f2eec1de83bb20ea41cc1da907b0d9e10040498cf90d8e48a42c783eb01da0dfc72246c797760ef436391ad0e1e49d47d547878e5e07da363c3bd17761b1c95e8e450e772eec1de907306fe1002363cbbb077a1cea200c3bd177641ec1dd9075076a41f46808f450d8e401c27c858d0a3e12b45948fab000e1c3c8d687871a860ec46428449278e100483b4d43877a2eec00c824d0e77413413a8c888d9f14d422b83b08d8f2eec1de83bb20ea0ed436383d31a92039c1f246c797760ef482683bd177641f42c683b5077a2eec83d907d1a023d1401b90731a86023c1dd907507a208cc14286c700b20d4410f86bb0d9e1cec6b08e4520f245c41f5906d01ae35a26b0c0ed010e148c14c81510bf20cec1a2906d1f56094c17946c7a78e11443638b7781da0faa363c6c707d51b5e2d5840e8d8f391401b80d716ee02a436b86c71ad241b48b890789a932eec1de858d20f9350e5dd83bd076a4e5483e4d01877a2eec680907c875b025c1e983ac9a5f09548c54d0197760ef40498cf920f60eec83a83b51a02115c6978cf10a9641e269dc3b5272934be2c183d107c1146e25b84af0a3534061de8bbb20f60ed41c74cf788b206e423c4cf18b1a148a677c58d07d52eee1da8bbb002646aa650c4e50bad2eee6508bbb077633bc5dd83b5270a0d9c1da91ab000a423c1bf908299df0ed46778cf117ea4e148444cf1a70a4252677c37f210a2fd48404ca1876a12bc1b34bbb876a0eec5dd4c75876a4c72620c5a717eb11442074bbb86ce4c748d584ad1c96391c0088005190a3922594c4e109c641fa550c5ed28b127b659480dc8f074fac8ec4277895a12f42eb415598822a846d48cef011e32840aa80390f061c5c36d8d9d0152035c38886c10e261c6c26c827700fa07bc19a81f303c207a419b833906660a642b8858d0a86368c32784f10a2a0c9c2fc81c305fa)) (q (ReplayFast.packedGroup 6 0xb84172882f098e1f0c31c8888898f156c438444b86b60d64969899b092642143d687e703621a9c22588e6892706c44cd835b210a1ebc3f884c7092623b489d85c889270b9444841b1933623242de835b0362249424983df1082172489d852b11d917260e688c9098612c42e8835706b6252421e83710b9114ae44793d91121124e4cd90850f621f6c0e6895d0aa64ff20e6c8c9133607342de89330a5625620e6c1b1004a266c1ac835b039a124c48f88f50656423c4ac83d925a61a744a9894d25a2143424386392365124e0e684930a5741f40d8899b124a22b41ed83d9108225742868b8a8927266c35381cd20fa0d641ad90850f5e1ec43f887db092614ac1ec85dd25a62034a41894e8bbb00944cd88f728762272295c1b1004a0d641ad88ef25a6246a249c99b210a1eb43f386a7089718e432a41cd919200944cd835906b624cc478892f25a6421449587af0f561e5c3f8879f0896238c2ef83ef08520734932444b8bc24c8c172888283630d641ad844b25a606c2225c3b5089611dc43f444b863606c60d8802506b6420c21e913b11f23c2a1f3d13b087907262f082e10c0106c61da802513360d641ad81c911ee4b4c4a7848712ae254c1f3942f227623ac19785e109261eac0d8844b0f7e153499241b18a5607241ad8359004a23dc969835f03620ed41ab90ed063a11da1f3c1c912a6255c0d8852b004a23dc4cd83e709261ebc3c8835f08350f9e2de831d12b906c60e4895303920d6c1ac802511ee4b4c4a7886f032a14ac1da899b06ae1a9c92684790f561df41f388a919d224c4340883f0bba029c775841503611a06295835b06ae4f14349835f156643e21f3c3b507cd07261da802506b20d6c43f81c908f24b4c43188f50d0222741f3d07d05120f9a340c99b004a15545b0850f10f90726192852b1336130c258835706b2174434085bd03911a0643f83b5004a0d641ad88fb25a611da2eec35706b20d6c89990f507723c0a2bec025063622da295c02511e614ac18d89408a570094479835b06b24b4c32783b506ae11dc3f641c99b163c0487883bb1ddd009646888c913360724012432d913e4ab445041c98c7616f434e8d16804b009446e419985d6222a012c99b033200940e48295052222fc0fe82eb24ae423c4a9850f1f1507260cc82911f2900960cc802506b632c44cd886d10b21a9c48584930f5e1ec43f887db039221bc28993550c090726485850f0c0a470417593b0833300941ad8cb110be009448388c1133606643548f0b12ad066601291a1031a234489e8828815f080c9d9402593360664012894d0d4e0a5441c820909361edc3aa8f0b177a2222012c0250332495c7854025804a066448f8f0b03920f74497877f273900960cc83070052007c01283d907be02bc41788bf01aa0ccc1919083035210f422382150f8d02be05783df039320f44cd835b040e420c21e913b11d24f6c289888a815f0f640e490e310ce249c92b81ff015d072626184b106b6072423a90831566175492241c99336203c35383d90c7a121c196835b0392242c4328869227621844e8882f10b6156c8a641c98392113692b882e8393266c40783d91132266c353832d0392238c2ad88b31b4d0726353832d0bc2369c2ad88c28333266c1ad8957033224fc4a9894f101e251c89d88eb09261ebc3d887f10fb6274441788a9253a22320ccc1c912ae06644a68f79064222fa0ccc32d0c7a0664243895725a2266c847868087eb0fbc3c0419992ae266c0cc83f507b611342a98555124e2284407882f13a2238a226c95713360d6c226852b0bbe17847e6452b8c7a121c19687bf1b4e1eac43393e127cd11364ab863d090e0cb44cd880f09261eac3df85e1141e143c99c43f58c7a121c196899b106a203c41b85e107ea1efc3d5908487eb154c2aa883320fa208a0ccc1990c7a121c196899b041249e43d583f50bbe14ac22643f5a4f21eac243899b06b60fd449b913b11ca1784226c7bf0aa61554451892687eb49e43d5879f0412121c1da864f141611341fa87bb103a15f42f087bf0aa61554494907d114915f693c87b10fb61eac1a688e10f7e15f462e85dd0a5a142c11647bba4f21edc3d5820906b61eec47087bf0bb610e409b8709017602f444d48e18aa6155444dc8e320fa226a3ddd2790f5608242f087bf0aaa226441782e1217507260e483ea8d03422434041c9a3fa4fac3dd82890392227e2a9855b115107264ab81c9266a2532406c35b0bbe17844a147bb8916255c196899b06b6244c48f8921113e246c407863d122e1eec89d87ab1b9a23820e4c1c9065a266c847880ca7d7255c196899b124e24bc498892b090a203c31e88e3092617843d987c30aaa22844e8882ea3fb0d6c9e28693156647f299ac291266939a67348e7706f63a629ecc51305ca4f629f3c323117d4f161ac9314a76320bc42d488f86b6177c44752fb86b20d6c3df93610c724bea459c35b0bbe1784459473b917e20bc00f84b90e7609447058878a6bf156c9af529d8a26470494e88eaa73b0a3c453535585d64d2e14b88bea11f0d6c2ef85e1211d4ac61ab83592561238e1ad88e3227624a241bc35b106d4d1614888be898f1a9c1ad8601098e223e2f0888e91370d6c44d913b11494ce61ad8887227621ea485c35b0bbe17844854943928644ec4735335a4ae) (ReplayFast.packedGroup 6 0x4e407e808500d200a400b801f24ae20f200fc3dd051e04f40128235003d009692b88a6803f495c4538081004a0d6c49780c10e4e1bd439b934d128a10d42f5843910aa04dc101815e802f22fc417801f0972093c0128357002e0a5c41580831046243c2e482350c4e38a4718837b1c4d04e607e8085003e00a425c824f004a12c441f851f02720cec45f82f9032f03b47054139805223ac03488570272065c45f84c712a5065e07e8291107d03f606b8069003e00a400b808301fa23ac2e49291027b495c47440fd802e007c06b8083121e021403480290972093c012835701fa187c3138e7d032e04f473c8e2904ae384a0cbc90f004a189c1ab8e6b1c4e095c708413d80d2021400f80290972093c1bd8e31043e08ec74f835b1d16104c2ca83591d02136c1a6852d0f721d645f28de881fb01a400b801f01ae020c25c808109620d5c7288e5306f6466c72e408580d2007c0148017111a21ec04288210106009407e88431116495c45f82f90b9103f60408139267e080437b86e501c2460c05a907b110502161478871010a210c09c8081111642fc9a5408587ba220c2ad802506b610d41e7888680d300a4012835b010a10d417a888d10f6221c442888b00d20f741478883016621c2034c13d0bca1224197881901020d341ac835b10421e4c03780690412220c83e907b10e202d40f384950f5e1eac3d687970e6e1b343f3842b08520fd415d80fd09e60fc444492d308da468443e86351122065c35093610d9220542ab870a85eb021400f80290972093c17a832d07be0e34032890f004a0d5c1ad861f0c4e05dca0743df80ea20d21c6c08100ea124c41e823510461ff4417432d80ea20aa17ac29500ca007c01484b9049e12c41ab851f097e095470e4085803e00a425c824f01020d5c1ac82f5071a021414784930a0e0cb484e90ad07be14ac440432d803e12e4127828f0926141c032832d121e0204012835706fa0dfc853861b09864f72249c08106ae40441be900e871b0bd4032890f004a189c30f801f005212e4127808106ae0d6c24983dd051e0f7c25f85071086222c43d8881110a0d7c1c6920106fe5092283c077108a08d442444c38102210c445887b110a105c900438d80ca243c0128627003e00a425c824f06ae12fc10f861f0bf20d341ad92b121be4394874859504ba13c4267888311020e3428a44bfa45e2dc41bf901c8927215c03b888c85eb130c25f88428053009424982f506b644ec01488bf0406020443c88cd027601dca1544c380ee01cc41040298926009401482f5117e020442b8843052a0a2c40f8845040e01d43ab86e50ea20cf2249c0290926021644688570102007c25883570972005c042851f00ee1134728449380520a540128493033243cc83e923506b644ec28385c900ee12fe03a881e892748d41ad913b0102130c25884bf097207b483d85070bba213c40f884d00ea124a2eec0770b9302041ab8e511ca60dec2c68e5c8a0f48d40408843104247cc283452b876e42da283c0731ca5131e04090be89270dc4729444d9ca60dec72e442386fa0e0485a4029804a007c00b8aa1089a0cec014890f242a020a014c025154243cc00f8017251e108c0128aa121e6158c35a85ed05ee408c19b84c3005248e434d830f0559108e01480170266009417b8175065a05c455090f30ac617b48118143089a08cc19b8081098600a400f8357002e1fec156842327ba124c2098d0b2129124e04087fd1271108e01284c30962186c09584230bad113641790f28677495c4a9432d81020d5c1ad90af21420df472b40818b920cb40408025258a14aa196c493089a082c24c87b10fb61ab4263833b0b920a6419693c50a9a15fc2888878865b1724249844d041612643d887db0d5a131c283832d2249172626385c88927131c012808109262a8487985c9a0fa0a241f4457d8bca0fd2295c4c7089a223416e88ea8a0f1134040802521e62a8424986af04160d6c21a8871110e4d7c44144c7804a0204226828b21e62a8492b8493889a222c16e88e88103124c04088548927495c226cf0b105e020416d801f096212e400b90f30a3e11340428e0b1085113600f801723ae12c478584b90a3e22fc16d8029002e0c7c099873a8103124c040844d2689124e249890f02a20d6c89d843e892703b4040444d85be0ba443d4081889a43cc00f801702a2020416d84b10972124c45f82930a3e382c149882110e2223410080730176038437287b124f2222a249c44d21e6054416d802506760b7c174829926722084438887b084201cc0cc81ed20f6487c8f98ed325161d5a226c15120fa20bc19d82df05d2487c99c882106e201cc631828b1119112e3ab92df0ad50cae39e8710839b0e0483041b1a31a1d5a0ccc5ed05ad00962be81b112b223244cd85bd0d3a06c40e6848b004a0d641ad88f50656423c969894d0c72195440287ff0fe24bec991855b114e066441741b1889a266c4648493210a1eb43f387af0fe206c4353844b098e4c8a225c35b089644ec4cd88c9092642143d687e70f5e1fc40d886a7098612c42e88357098e17fc879887904ca096c71a903f0a0e3cd2263c6750ca9112e4cd88c9092642143d787f1004a112c46f85e126460b9443e444b9336232424990850f5e1fc43d986a7039a122c1ac835b25a6112c19785e12646))) (q (q (ReplayFast.packedGroup 6 0x65c00e84b9068a22ec16d884704060cf43a591e901821d3c38f86f5044a089c3f9876b10361dfc09b806b24ea1c3c39591af0d7e086c45882351b06214211ac4c5004e089481c903508221144821421ba4ea1c5c36d80390972089c11283fd1ff60ebc9dd8555170101ae0cb82db00fe089c10d82251f223e4c78c8fa304ce023c01b80f700d61b141ff401d9336065c1a282fd046a0072011c227044a3ad47638ea700463b42260c227044a3e848058f3b2092008e07b8023000d0ebe113822509b249d438787130e561c6c8ef8ffb1bfe3cba011c5970e390076112807f004600742898f9e8047065c1a284b904ea4c3a00ec01d044a00541d785e1004650fc40643af803a0054263413b8cda1d5a011c50709b2065c1a284b904ea0a642b88023076a477c6f987d2804701fc25980230982089400a83af06de04ec1dd83bd203d141e0cb8345097209d414c807f0966089400a83d9287e0dbc09d83bd204a098c713413b832e0d1416d84b9106202ec09d4235844a089c03f84c1052a164411a814304260b6434980ed01ce1f7c28383d70e5e38ba283c295032e0d1416d922b102a065c1a2807f0972242447f80c10e4a29da11ad1a9032f08d441282250c72065a11ac0d7003a00540418225101e382a09ec725238104ee41888fd0a0e248a03fc225044e08d43b5807f068a0b6c25c813d1206241440e829512121aac3ec884b0c7e04ec973849b04ba1ef23ecc07f068a04f4482881d052a242435584b90aaa0894113823505b6050c55082d9121a176c28787d90c09207603f8345027a24141128227046a1dac48182db097220b405d8209103a2a8448686a727be126c12e9212903b24144168209097202ec48182db2612212a40cc18d036504f603f834509722064112823505b6207c5508821103a02ec09e842912a9208611a8225044e01fc1a28819103e050c16c85db15420b6c12e881d040e495c7c58954903f0b6c31f833d0ea61b9c40f925710a5207e25c881d00e21d5a40ed2571075206611a807f068a0b6c25c829510320c1431f877f067a04dc3a887db24ae214c4a887fb04ba1df240cc295044a08d403f82db1542205692b895112aa280c2878c7c846b12e411a88ae80ff12e411a807f115d203e2c684938966203a03fc227044a0b4c03f82950b22065a03fc227044a494c00a801d00fe382c25982d30925203e25d851e901b0894402d0011c4638323fdc20328551fce1a282fa8fbf01f421381f68f8701f4656825b191d1efe7fe825720ad1eee76482571dc51e560f4927c8eff089c1128d608d0307fc340477d8aaa4b5a39ec20516591cee269946e8def081c82c46cd817a4a1227ac4e109e916be2d78a9a8d5f134ca36407b828201ea065c01704ea12e406546818d4248ca2c0c1f90b010af62d382bc8ceb1aa4972466d840e1b7c37291e90ea215ac33883408cb707fc24c46598ea60cf231fcf7b120a08144254639896612ec9da4601807633322ffc2db067917860418e328973225414484b88bbf405ca1b45dd84b23e6a249c4bb09251766287857e81eb051407a44b989720a2c44a44b9912a12e41f445c9a032435c12b8fbc8aaf404c12b90ca8a57080c17480808a3b081c9d944c78106131a283c0750851131e11284c3a12237546e944bf83da0a1225cc0d30ada5102258c7950fe5124e2c6851c885712cc26285d688531aa49ab43f58cb619b432c41b183624d421efc03f09b61cc21eec25d04c63e6a1e7c60b0c2e1a6a1c6c41521850d6e2b187ee8627001c01e91bc82731a4c343862880db005c09c806d096e131424881f30d6a15842d185ab0b5a179c2da84af0c7e034406692ef0192191c8cf40c983be079c0e2406d8272158406980d10192124414783d907a60bdc12482f905b60c4c1ab91ab0026488c036838d0ffa29cc577899706b62afa1c6ca67131e2b9c55c835b80ea08d47154357808a020a189c2f9062605fc1ab43598d4628ec19f435785b60d361a68efb16210d363fe8efb15f90c4e35a82f704920be416d81f303be079c17a86130c4e05dc27f8313064a071423b80170c261a6c75e8646862722ec3fe88ce85eb163473a428f83da03d209cc1ed01ea04e209ec6af26ad04e62b086b501a203240f981ed03be124409e83d907a6163409c82f5051e0c6c23e83130306184c34d8f4508fa37043f68367000a454c78183bb22650c4e04180450fd90a3e18d81730d6a11f4189868d051d0c4e0bb86b50c5246743f642f582720f6409e82f905b60c6c58887fd05e90a3e17b81f303da077c0f3869b0bce184c0c185d9062504e61ec813d0ac21ad417c81f3092204e434d860d08f219ac193413985ee15842c683d9027a034c068824905f20b6c34684ff02720a3c0bf84791c5e0cee53987fd14cd0cb612e8f98851f005c06481f303da077c248828f0fbd0bd65a88b59147e2d348a08b4e851f0054013943f28c904f61e9813d051e0be414bc64b064d0a3e1e9813d03ce11ac11dc3d90901057e0ff81fd03f626ba09ec5610d6a032406881f303da077c0f384910c8611b434d85ab0c2617ac91192250026020c0c1413985f20c9a07ecaa30ffa2a22042c447189d02063568c8a802f234443c9257105e4cd400b8829113214445c54069887210fa014d40f1bf100961bf909c803f3b8c1bd8eda802f) (ReplayFast.packedGroup 6 0x1cc43f5871919d9174696485d0879f298c4cd82e114cd015e02b83ce8f3b015ca3046eb80ae392236bc0570dad1b1e02b8ee4802f015c00b46af80ae32422a5c0570a951a7602b86ea8717015c1c5469b80ae1b1a1d5c05707550a7602b829c8d2b015ca00468980ae5172329c0571529130602b84c08b57015c2d545a380ae168a2e1c0571e1116b602b8b308b3b015c8bb455f80ae317a0b0c05702c113de02b84f689db015c90444eb80ae308224ec0570b59042e02b810a8437015c10d449180ae482a067c057019d123e02b9228891b015c401447f80ae47c21fbc0572371040602b810087c7015c34d41f780ae07da1b4c69d24dd07c61068bb90309048602b85ab0241047e17587fc8157131c31640038012000c056405787c60fdc1b4848f023e015c34486950fc202ac01f837b03e230e46a8843f0abe05440bf862b0f3a355c20a80f919ea13aa1fbc3691a82047a1f1c825023d0da602b835d023e356c3e88825015504ae076882a80af04ac08f805709220f1c6da412b992a30cc0958d4d00ae124426e83f707c60fa41da83c30ae234b46a3927506d247821fbc0ed023d0a869338b6883eb49d401c926683e3047c02b8491078636d20f5c4b7095e147a0f1c4f30f7104ae41f8c33107e34dc41f81e310420a8401b812a83c7023c672412b8f3a20fc69980f9023e34a4410812b00b213b468580ab043e0d5435d870f0d5e325208fc1e3023e0b6c24781eb03ea11fc21e92390c3604541508bc683d7078c5fc811f05b61a24247869503d63dc4559843f0c564ddc91c41eb83c6304c0f5848f09222f8c246865307ee2fcc425843d0b2a17e40f8448d823e0b6c63741f19a76208a0f1c1f503c6047c0f5825f00660b6c02b8689091e1a54246843d087e17e431592390ca64ddc41b84dd22f61c543ea81f10b3a170a0f8c81b0b2a0df46ab41e383ea078c41f811510423f641508c3283c7047c16d81f103c6060423fc48f087e07d20f5cca5023e0b6c0f881e303d604540c08b8c83d72f4462d81eb01564ddc4188c9a83d71404417411f823e07ac0fa88410156326c1bf8bd0823f07d40f5881f023e157c3138fd8823f07d40f5811f1082127208fc81f00ae11fc08f83c71865047e02b811f078e351a08fc3b5006649d438b86ef0db620cc0d5800101620024039811e9067015c1e383b500ae12345ce92750e261c6c26c836b19c911fe23f8056903f07d40f58057178e00e440f8be3108202ac5b384d317da302c93a870f0e2e1c4c8d786db0e360f1c027481f903e2f1c419883d0ec2213638c8af6903f2f1c0fa81eb17960a840bb881e907b1f74605483388321054609879d17e507d65fc81f501560dfc6ad41f59066015c24883c7272907ae0fa81f103c607ac41e811503022e3468a483d97ba318441e93771a220df4685484b98262fcc2098be2909316541bb4847a5760a2c9244845896e17521b8cb0306e22bfa421c1c3264d21062478627087920ce4198d5a907f26e402b44eb89a213aa41ec2a1185920ee0828f4a9073003c9764837982635341be8d70906b010c099482f822a20ba419cbf906fa34da418c37d192920be1508c1e905b189c0bb8302905705cc043481f891e207a414c2eb167d20962c684910eed208e26d924123a9208630d855e903f189c220481d85162b4216fc2df1671206e2ca85971a662b7c67c4815855a0b62406c56d09220ce45e9480184c2097c8e947c395ca1f0a3c0c6a125d117962f2878082b3056466245ef8bde052421947fb802a21d23efc6431f851f662f5862c8f830ff493d918a8f7b1aac2bf477f8176420239bc02b03051c9623881a10d891c7627085d68da3029c8ed46c5841e0712337c0d1004519b60ca81ff141517be2188c4f0bde0aaa323c311064d18fe26c940c8c732ae457f8ae701662c0a2f0c6930d0e18aa2c8c20100e64a349fe456789f2147a258c4b10af9005e00b8d9c8abb005c6d140e3802e038a28bc0170c8d141e00b930c8993005c28b44c7802e516a260c0172889109e00b92d88823005c95b43af802e492a15dc01727dd0a3e00b87c084f7005c9ac4267802e4bba11ac0170acd086e00b932083fb005c4004197802e1572060c0170da101fe00b91888057005c8c34023802e00aa00ec0170991005603f8197068a0074158801505fa008c215831b1169008e112861d084e186430682db004610ac192885c80470c1c03e81ab064e197c34d854d117612e40fe833d0e9e1d4c3a587370f6647a413d81d3057619bc92688ce802b00741588197068a0bf400e82b1032e0d1416d807f0966089400a8023018204543f988bb118e21740fe833d0e9e1cdc9a688cb0876465c79b40c18046065c1a282db00fe009c1128015026622ec42e8f3b1e323a9c79781fd24ea0cf43878753235a1c0493180a0804700740cb807f064a0ac43f9820d068a0b6c03e84c5004e22ec46c86a3067e1d3c39b934d119610d420781a1051e1f1a00ec197003a008c17b88ae804700740cb807f0fe61dfc09b80230436211c06084c080d7165c65f4023844a01fc013801500d6008c0988ea6804701fc00e81970fe61dfc09b811500460304423421b804e0054098406b803a065c3f9877f026e009c00a8847018204c403540c180fe065c1a288bb05b6089430e861f0ff60f7481e406b80fe)) (q (ReplayFast.packedGroup 6 0xd061a081f6966b034495d49e389ee00722eec5dd281523de2b689e291eb23dc467c8cf04c223d2598d3e91c31278e0698284903f00640d488208297052c90e45cb84be09647ce45c5903e4dfa250c5cb0942171247ac25f1d250b8e17189e505ba278a171c2e905c62b9a2eec8f50bb92cb62aa8b6096533984a0c8fbe9647208495d4b17836e2082572c5eb08492b7e270856686871d541a1414d989e0924125814d28cd2b3e5398ac3a4ae299a2eec5dd1c312b0649582ac954b48ac5d8464d8c32168c3264a91864e229c23d4a0ba6b6282a545ca951e6a2a2c5484a9b95b24d5a54ad4111f892a465a38f349517508ca16464d8c9a21ea543c7e7242d0b06160830d03ed29fe355869f174529ee49291d094ef07040dd81f69487197c27b4a3b855a4d24329492b821224aa080c101026126be34b868b0c5525364a689ae9473068c89d44bd990a12f45fa49e788aa11e21a0c341122d237e4f382e915f90436086810911be0aa2512c99b1437144ca214a0f8a660ec2505cbd5064d25864b091008a6b4d242d145338a6614d2501c83f173216724f8c2ef13a6299c176c2ed1335276e32f862893a3167444849b998520ef46904925808224924a6c513129a2dba4d7c94d151d25865ba916a92bb19dc979489d866e22724acd2231155255e2fa92bc8ecf47643b3913a92ab12d4256851e92a743ec7c0841922c917ce01d85f2924b00e401e8eaa8c531a3434186288b6b1a4c34785b5051d1f5e3eb8925166a0b8c4b3495189a646524a7c9ab0ffa26ea4a6c5110a1a2a424a4d1fb091d251e00992308063105c018481582862052260c20d0981072635481c887bf10641ef49458d5a2b0a485c03b159d16c62d8890a905f159441743c588a20f1425683b1004212bc207448f8466123a27ec4fd07c50d4e1a992689287105c662432f81da0f72079c32f01e52506106944691771fec45d482990522cd41728b64927f2c1c49cc9eb05d229ca2d9ca6912062bf20d1c5b303462bca49bcf0d22cd109e8a3842692674294859837d1cb524c68518e5906fa42c216fc2df13f524be5528a7f151124ae08681f68faf1f5c4ed49298126249e6db83bd1889249617482dd13e1248e35a862a9243290c1728a38923f39441de8e5e92373afc1dd8fda9177065c45d41f5877607d2463c20513e522364468de1076e37aa446c3bd07723a0a3f0ca8b150e29ec0598a5a898b4554446925f0fc1009e26280270856488c45588c6922f042c36b49138bd636ba487c44702a924361bd90d081d703ac07281f6879b0f341f1490b861e0aa2484c8210499241e2298476920b0b6c3fe490385d6266a1eed29307ba40f412a8fea91ff4f3c8ef48fd8d520cfa47dc07d11f609641298bcc91f701f45ed8255191d23e68f78e5091ef3edc86582631cb10a8601c82a091eb097c1298e2c91e717dc21e48f18466092c247c07d091d23be1a9922090ab115c23b409b83d2215203fc1e5013601fa476d3ab04d923ae72d90d104c63ee2474d2fd045d239e5a6925716f117ce01f8ea485df0bbc4cd44ff8be613fa472d00f1f62095c85348e384b609847cb48e184a6411a177c2ef05d627923ddc7bb1d6d101e203812e91bf0cd40fb46cb80661b2a170ca2514360b8450e4159a6d618aa042c085088900c60188158804700ac01181010309237658887fd15f923665378a6314b202cc53548d195fa495c588446182860cdc2fb913b0d120f8c0878460919f3fac1328e18919b3a549f191629197092c12484ab275d11860f2843908c2103a464ca9724ae2a121e7c3cf13360bac59448c38be24b32221c44314f123062a38182917f1a9c928934e917714dc00e48b783c207bc0c046058d4a181245acac115e22c5c0598b229167136c26f93c11ff122c634986870c5922be8548e5f06fa42da456c4c70c5122a6188845b1c950946141862b0bda0942453c64b1f6522962d592229147208412448a1891e170a333c6610ccd227e8f18408913b17c41f1489b8d1a0c3c16a488f911e50741c093f491330c1416b48958d621672448c48f049d223e7738eed06fe37722f7c7210bdd22363f0841922a90f361e685f30039222e2238fc1087d22269e58de4910f16ac442c10b2445199e33383e29107429420c90d49103106487c45f18bea17c400e45358a6a0f8a43fd26d1c0d21f66c990fc90f7183430c83e290f33fac7e3837b1fa521d6309862507c521c66ed8ed906fa3b6a437d12d1b8e39b41bd8e7a839b38e443781cd1c7521be1bd837d1c8121b60b2817103ed21a627e90c090cf1a34341862a90cb08343e3486382f2059c0fb486182d205ec0fb45078a0e07da42fca5b150e4d7c545485d9322258408d896a90b7216c76284cd1d85216e26984d91e25216658a8a33164e154c606485780564772114d39304512156348846a90a70c340d4485180723522427c6970d1618b2425d3bb012a1b5224ec49d05552106231883f8a6a0eca1a0c4610f2909ae13583408f2729bc5358a6314e61e4c4bb483d8c8606a20fac09103e920de17c86b70c59110e5398a6d0886298a419c1df25b920c619b814303ed20be1d2864928ea0f5a415c4df23a9209606582849043018c03081f6903f2ccc206481b804204c2401c5eb087618b23f0cf631f111f4605e855325011cc626e803d24b6) (ReplayFast.packedGroup 6 0xa4414a88b4896312c456948b590be382c28081eb0c36279c31c88b505ba28b4577870515d5279e47c8bd50c6637ea087c76b01ce108c109843d13ce22cc418913b034e043c22a83c893cf0a5421180ed05221dac1e7852300491dae07380ed0846084c3b589e728720a74023813293cf1dac21d828905220f6c14a89e716df140451cc63924ae356a4f3c0ed0ed60a241488213084625341ed843b052a217e540941f1bf2495c355885e929b382c47d88a3049648ec2558f208ed70f041e3829101da039c211821313f2011c3b583370abd1dae21182950a46035c3b58b371b06495c4a6476b852a148c4ea90d08c7f189430983d710ea02646f0445b88b611e2211c28908460be416d833b052a35842888a608a6b0dfc6ca442382fe0a543b585350a46035ca4093d50ba6193c211453585220a241ed876b052a0bf42e983370cca197c21e85350bee45743ca863e90b320fc97f476b8ed618fe14882950a4605fc16d815101ae039c4ea869d00fa30046e1863f19591dae148843d0ed628e417e476b8ed6216414a817702fe0a4421e852305b60bf489d89d5111e279c4b08da7161d1dae42c91ab06ce0a24148800f095610f4126876b05f927565b78d5090b30a2414883db052a0b6c19d88590ffa2ae45848a2f133615544ea46038a1a180a706ca99152b3cd41298a949bff3ce481b8415204927560ff8b12916727548ec418b9166062a522ca4516f22d845bd4df9a8122ab2475d15d263d0e36852838d1eb1170e119807d287248ec2e1442390de223c21188ea9b47355c0c048eb9b52368a096c12d11d5118e23183b09be72ccc550843c965b13145964845895621126f0c463141d368e70e8cbd1b4537563258dd49bbb28e48ec4dd5a6b6290c2364d5780920aea6a8cd571aa12cb63f688e694c32c2492b8b2694b730e421c4a1d94c2495c50e8a5b165a2a3a6e6c253204930b661683bb21dd34de5238b8516a634dc5684dc787ba1f826e0c4b71df936d67878da7a2d20ef4880480f901e39d26d1c86f111e4c1c0e64d499a9250ca6ced0d11cb60dfc8594d939b163fd426a8ff69b17134c26784cd1ff1360e7878ff122d207d489f4a61944629845468d37155935c681d8e91281a3fa26b0cd5b0ffa2ae45178b2d1611356e55f8b07164e34dc5194d578ffa253242cc29505b62dbc42c8b069aa32abc5468aad11fa31f62868c7c8fc32a043fe87e0950329845548a8101662a7a5b7c5130a222dba6a6d12f22323dbc3da8fd69a933fc412990409a6f155460646518ae61942089c1ed022619ba610c9a70ffa26da56bce6d1cc60eec6ee45ef989e17ba24ecad709392e464c787fd132d0cb61968e1688fb11f419344fd890a12242458b9089f734dc5834407849613ec8fd84fc825b308474c82611c35040e081812c834b069420344ff8ad213fa6a3c58d22e1210604c88409a8307ec96347c189b21f0259bcb3728412fe654c8bf904b63cd2114c039045134ee5fc8a9504c637e25b7cbb10ffa2dba61cc685187134de104898e92db08244b64d3387a22fb2696ce611ca2104c72b4d299dea3c3c1bf8de69a4b032c14c42e585d60b944cf4d2192560a9a68bc045011a3a2c70b82571c55345636887529a23017c1ab4c9b9fc2326a685cf7f22c2105c8a44cf9a8263a5a67ac1bd036e12421a0c42f085a0d0256bc335054d2b1e1938335158d2b5605d8428868f0d1c35c432b86560932564ce711d020dec7314ac783ee191c1f144b1958e2b2456b84b115a933a617c852299cb3a5c2098e86942f285c0538a5c998b10244554cbf837220e229ac5350ba92c5e119824900fa2c5c40b4ca59d4209548234c9b849213ec03083d697bb016404a466f819a19ba4a4c6f117b906e60df81b903ed206e008881a925f252412646d9911e387449781cd011e137436c4c958b564892648cfe1053126964d289a1138612c44e04c8b8a1e15ea642c50f2381119e0d0846698df2c04631c7fd163531867e78e6f04aa409a087c10f284d317e7108ff704ba3e8a62dc0a701b927b607682988a3b147405389ec98731a3434986970799043608682aa9867374c1328ec2985b0ee41de91428983091c0a184c1244d20f6125848f0c8a20f25a0c4ab096a12dc5a088c2907b08cc03e824b0492228c2478019003620f2610c25f04ca3fc260fc2930b1a304e7058ace981706dc91d4bf9a2b249747be84131ec924be73e93f921d20dfc8844921812e099a170c92105c120a6414892e947b2874053897a9243248417582dd1479290e1e184808907290c24145f18be24b025fac1050ca52fce18682d0889b21bc4478423877a41ca012c025084611325f6c42d0dd52f8e00d80d512552f761e981f697ab488c54c4bd38cbe015a5e8ca7709010b7e16f8b52969f17a45a749d780e6275a5e5c52f16e12f1e70084191d2d2e764418f58923f247c6ed4025a14e009472845298a5e14a24eec07313b901fe0f6807e9733429477083bd21a52e3600c86ce970325ec3fe898085a70b4c5b34b75851609325b8c4d91a4a4742453c5ab081111f6453847c96cf0b8c9b6481fa47a061a195c01b103d0bce179832b22f52426247890896cb011c2af4b5183c207bc0c44b4f8d1a179c45d4b4d83be49524fac9f513052d1e45884e1263d2cfe6ed8ee304c63ada2e5c5cb23fd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3932000c0ed0186009c14a80c516a200a401380c30002031479588ed012623ec00a81ab01ae34f4536835f232a32b41c08bcc818b009c06180011982055401340c3804e000414a80c302e605d442785232736266a061c027018a2d4414a80c30a4610ec00093770126005447d833706720ccc0e1892711920f6c46c40c5804e0ccc0008337018620b40aa40c38002009c19b833326f24da41e78d1d1a46133c013807d17b6054406b940d191d00a630d84628003000401381ef042603b40c1400181da009c00a81e90d8a07bc91393d5052a45c416d807d04660cdc19c83330356035c17e843b22ea030c1da83db0e4a0f1c3f0809304da2014719834f0002023c485852f0daa00a48d6840b04e203c411b884a81870cdc19982fd08760b6c06193892356350c25780132446354c29a8bee818701f41198333012609b40618e33077a2372061c0fd06be400a013c0ed052a009c29181eb09260054109813f25b6030c06281870c820c7c19293770386221438e9077095231ba062c213002a0a540138493027e030c0cd8325004e0a540f585230426187424980c3002a25040c1935d25662214455845b0786448c58e8b1f0a7e2c3a061c0150186031413392c2827f0a5401385230926005410986271816039c43681f70d8a4acc1928da300920f0c01583e107a20f84a2a8476804f03b401383a71e4212cc0ce813f002a009c09483a71e4212cc91e83c104260aec0c4419d802a04a4093827b03390e9e09f8e74833b084c0cdc1630b9504fe00a80270252084c07386ae804f0054109819d030e4d740c18941027e11d41e383c3004e116a09fc213033a060c00a89410336061c96d813f271212ac83583dd0bb904fe14a83e1042606740c18015027e2504961935d0c1e4f24334842b08ee012401583a728aa1a3c7a3460f802a06ac06b86d8833b0a441448213033a48eca1c88a31825067600a832503360a4414483190876084c16d82f70c26189430f865b1cca071420381e7033a1a5430783db1c5e1f82307ca0f165a350c307419b8426066c0c18187068a4a8a0cdc213033627e232dc01502d6039c53b419b82d60054109829505120c7c19282fd0d72039c0fb8a770336068432d83db087a17dc55993e508c1196e00a81a10336067418c8289064a0a5418f86b90ba610f42fb8a0f0cb60d9c8d584ab095e003c12688148cb71fb4383896111cd183e88b8e8906fe45422eec2f9159d172e0db81f685a30b444ab92cc88cb139c456407b89b24aac8c5401580f600540aa407b81da01ea1a6c62f1b5e175a197c71d0cba0fda03dc015065e084c144818900f60d340a1932d05220a5428085dd14390d361098015065e061c5a68b651ce90cbe00a8295069a0cbc280937309c63c841b3852319d20f6c96d8213051200549ae829514710cbe0768291069a0054109832f03ce2d94908432f8512039c10981f7028220c41248015065e2b3a1a6c0ed052a172c291821308ca0a24311861112aa33a40b182db0c1e0f6c488806b07b600541a6460f852a148c0b183e111d611fc10980e70abe07dc42088a90791172e00a8e7488cb0054109818325860a440a182fd26ba0a5416d846503d6187444288ab18dd119600a821303060124407845b0e6e050c14492111146054406b8da908ca0f6c1d384791ae1119600a821303064d740a182892422228c14882db1b8d118e28d931688b7058c6ab4423911a2b5a1d7c4d91b250a769278604821f4dcc0ac410d8b7a29e200ac295021e196c1f0843b01ce0a24076842304260054a1c829d20462a842f68831081a0ebc086812d12aa188495d882900d60064186868f08c90ebe240845b112a205c863410d821e0054109842301da50e491e81430f29005614a810f0cb6039c148828901da108c109876b1032172c00a810d09021ac441e88fb10da33dc76e8d990952097c129835f1c4d04363b583e111f621b409689550c1e18843f6806b87a2118a00ac819002a084c21180ed05120a44073810f0cb60a541f0876b087648ec45b88a300d611e424086431fc604fc91d82950092382c1d781eb074e491a035c8b72476228c3b588b7087617e48ba8e0b03d6186c44284c5021a12a46fd885f00d64f722e5c8190426108c07682890522039c087865b052a0f843b5843b11f622d443685cb19ee116c64d8e0b0a02152c2a68d3724ae2d545b08a3e8b970f84096850103d6255430d860f0c42487491288290a9a24cc2e58a44916b23ec21d8213052a3f8c91d813f1146382c0f5861b13ce2ba416e8afc9053118c1eb4795852a0a44087865b11920f8407380ed04261fb41e8844d12aa183c3108463125207da231c09908c61e5240cc291159d1dae9c2894d159d196e21182130cb6039c4188ddd0879196e087876b247a0a54291829101da108c32d8e1d004a097c130882914fa0d7c735465b821e1dac91e811501ce0a442118295116a20a453e8b3705c22a0c1af941f0cb6024c3d6886d0df6206245ac52313aa400c97180fc8ed703b42119404821f039c109876b106203b4211810f1542408ca1c8289102e3704126476b821e10ec144829107b60a545b7876a90bf401412a8e428ed71dac087843b05120a4407683db08460a5440b82491c16217a3b5c10f0ed603b414484232476084c45b88a307b610ec7f1813f076a) (ReplayFast.packedGroup 6 0x1c4c38d87170db61c3c8d780391f1a134c31b477b8e7e3824076873f1c123cb47c682571a223cf23b6c4d30ef246bc38c87cd045e14448f0473f9bea3e3239cc3b523551c361de84d711fd1a162c68f8d0d0a37d470446858d0a3acc38685711f1e3cb42a4852f1e851c3632d8f8d1e5a09847af827b1f091a1663a8f671d660ef47c7465b8cb64dcc7b3465b8b1a03b47c292b90d0a3d7c95f8f3d1f1e196c759468584ea163429181eb01da021c041835d0d7210ec91183e91fc20f0c7c78eb3098a1f743ac91ad0d091a661e18fe08d0b32247a1465b9e5a094c8c587150e7e1c3c8d6823301da021c0a8808303d6148c2fc8aa118460aec157830701423d0a31bc04f0bdf0f1c7c445e59de2378c1bf8f048b83158427545b5a22a3a1c1bf914a897f48fc63483d70d1a51da0f9c1f30d320f5a11bc237079912ce1e09384883f440c74d837d2251106e82f8e3f06fa416a1fac5b507ad094635a825087e74f446e143f18c3612ca1f7cb0d077f0c945174385964e0a544cb4383807626d2074c917081e03a404143758bde10321b9c00128f90c8e2b684be863b094c1308dfe850726ec92b89aa81230eec8f0809119a504366028282814b238c472409f833e08340e2406f81060ab2006ca7314d200044bb8209092a1eb43f387af0f221e5c3b6820d14da0d7c086899b013e0fb421a8a6f07de0fc45388cb114f20294037800d0b6e4b3c1c2841f14c6019408a82f7287102962e0854107e9027e086899b14d229b41af800112ee082424a87af0f221e5c106841b083a16dc08a809f014a29bc2f581450876061441b80d985b60cea052c4210bca10348118a62813f29a4536835f000225dc10484950f5e1e4420e8115083616dc086899b0f2e1db421a8a6f0bca298c0a182f70bda489c03283870a02248c1f5406f821a266c5348a6d06be00044bb8209092a1ebc3cb876d07da10d4537800d259e0e0c531850105ee17b449186b8801b29b4086899b07da10d453783f314d20d7c0008977041212543d6877b0f5e1db443b887306ea0dcc18e809f001a029435d83870f8a0362006c00112ee29a404f8a6d07da10d453783f314f2082443b887300de003438686370a76490a18eca7914d229b41df853f14ea07261498ace821b043418e85f919e1043653681c90bfa0434191833a839317e45348a6d06be00044bb8209092a1ebc3c8820d08360fb46a18093039229c40d08cb10ba643fc882843d074e05143e383d30e723d1a0e4ca69000225dc10484950f5e1e44536835f08360fb450d87f107de29bc149913b14ce0724531431d8bf229a4536835f000225dc5398209092a1eac3cf87af0f221db4342865b063a217c6a18f11087a2acc89d85db205a22fc1e783230219217e20d832502190c7653683ed083604342398a7125960c74532468594d229b41af91012356350c91e8367002645442578e65081d06763468685091e0672427c6a700ea4b82224d2191b5a27421cbd2750e2e1b6c38791af007214b40488397255e02c42249068907b077c0f68184905b01148eb461d8c3a148a3afc4dd0066097c8bd42bb905a40347d782bb04a6095c838883d21310aee7d7884f0e1e1c5c8d786db2136217c83f80411152422c3af8e4f070242642c682bb1dad1d7e42f907f0ebe42641bd90868ebf03b442787170ebe3ebc42f907f111a0ed4415858d250e148c0f580832126246421d92231e9122a644683c3212d223642f907f111a393c843837b213222862c68b76911b0df4843485f911a217c98e8e4e911b0f1c84b485fa10e0dfc9c29098909f3ebc76b918b213521260218175275120b684d882d209e09d47d791f71dad20b6416909910924a1c4169099044a421c1bf8e4f257a4d9425584b5118605fc8494849a73e393a416d2bb00c613e4125882d107b351c849482d84de33c23e7c4e10c361f3ca3f4815941e008436b40c187c6015c98c80c0901f4a1c60f480595ea149458247e19e3a3ec420a8fb488830c1422047cf8cc619742d189e28f370a2c95d4795a3da3312220c9f10882012a3c0c07312f91df627185668ed712242438b7c8187030c0fb473da60a180239bc8670cd51c96a1994351a911c1e91190768db323dc1f446d58e424d6c99d46c586aa212235cc00107d51abe14a80868cb70d7c1c346418d4219043c041d38f62074c950464183a64d0a2c8c0bb0aaa1642307c37f0f3517ce46f8a6885a70b4c4f845dd924a17ca2e8c73d1571172e9f8877c8407172c5a9820313f5172e10588c68a6b000414a8b448a2f024c6148c8f2806338227fd0a3140e3eda259c4e10ba1124e104932e885729cc4bb80650926296405d842a8927124c0438a7312ee0824531806514ea1aac24c89150f5e29ac3cb8fe107d60e64538828706760f3c07a8a6f0afa29b2249ca73051a2b0a231d18d01b910ae10480e10dca1ec424a410b821631021eec3e305861e721d3c7cf07c10aee35f80fb07962f2213dc17f250d020e009801b010509c602d80d4804f009c815912084cf3f841eb81e703be07b439c88a08227079c089423789fe145a109c08d1d110676163824a83130dfc77a40fd81fa27ac1018b06827f19ec81640fd840a082c4f240f18bd617ea062cee721ba0eec87340c3885e2212014c091011e419a013c4ef09e640f200acdd907fa)) (q (ReplayFast.packedGroup 6 0xb6c664870f0e2e1c5438891930da61b6c3ea86c11986090c28a80f300f2054c0ab8c350aaa01f412b8329024a02b44a8808b032202fc08d87270e52076492d82b8824b1ce400140f38ae20ce41998cda81b70dfc111807d00a2095c0f980a905b608a40aa8cc90d961c3c8c991af1986090c05d8c3500fa01440f980db024a0f2c24583a701e60d4c11f41258006049435f91ab047f000c1e38183830635e20aac5f902aa02a411f8177088d08fe00184a718f108a62fc833706664e0a111c0a9194e129c00140a98152000c022812483e701a426993a2824b01a46e18c0706fe3592054c069000601140548bcd016332b41bf8c9681531c3412083a70ae2000c0238045005a1364136822922f60a9438b87110c9e1bbc3608481035602c405482a2816301a403e8c531896305405884f10a2a16f409240a980060114136802d09b245ec389871b0e2e1b6c38791af008e013c04780a903e6088c25e8be883e713648bd87170dde01a400181f3047e12f41f98dc9238e36521f9c37f00e649dc6a942a380d20a8c67942a584da1364034917b0e261c6c2a183f30a5e0a8e5eb837f19cd09b6034807d04ae095460042418ae2000c01683b5078e0f046538b710a5a14bc675423f80d232041bf8c6a8453000c0228bfb00d236c41bf8d5c81371ff4511406982aa026c903800103de1a5c034409b8452481c14a800309c6465c2598013013607ac2074229a566000a111c003011a2fba0c1c3c1000502c607b80f9184e4e0461e409583024eb2049c4d70e7a477a001c0030162312c00180950162300469e8cad012600ec0c18c8102561f0c9eb870f0e2e1c4c8d686db0e3639146e18cf3230a08a46664183812600ec0588003195a2f0403e8e451b860fcc8648dc90e92340c07b8af716e24abc38781551b621a7c39593d5054a1f0c68e921705661ffc12082a3044615542cd9360816302c45ef80d784f60552058c0b101260dec68640b180061f0c0588001012613446b1857101ae1f2c3e487190e364f5c60d8cb3191a0ef48ef40d78ae201f4278809309a20cdc19985150bf20f3a058c33706662d9a04ac093000602541c08c4a812b024c0018d3d070201f40288035069e32b412a80d701b633ec6798e451b861c3c38b8713011e281c8d680950db61c6c05881190dfd035e03e82551c8a4614679400980024c3a001c0930306137c02080d70b1a1c343f988fb22f61c4c38d87170db61c3c8d6867527720454280826d0ff20ef4004800317ae18049dd822983f61bfa001c09309be01048bd8717077a1c4c38d86db0e1e1cac8c991ad0006338428b80db0dfd00261de84df008245ec38b86db19be1f0430081fb2775000e03e8051066e0ccc1599341047e128c25285590a920a8c0048003045201cc60689ee8ff3024c5e1837d186909b69dc826c8dff0ef48ef8c89014218041b5869f24c21bfc8e0426d82a223ec04984df0a0201f43fc83bd04da50348c28bd684db0ef426f804122f61c5c36d850111c62f5c5ed8bd90c0207ec13648e3822a14041be80db0f8209b468647c189be01048bd8717077a1b6c38791ad19be1f0405093290c0109b603e82b304d91fe604984df00fa0cdc1998bc3184e30a4a0682b315ce081c13647f386720ccc4f6470d866e1fcc0008d628ceb024c603837d1ac9060e9b88183012509b619b833906662ad457385cb15e1060e5e6837d192d035e9b880930bba09b419b83390666060c47d80d70cea15c414c800111d919d603e867504aa32343868cb28ceb2f5c3868c068307238c0c180d781ae481a0c1c50103de078419b833305b623fc000818312f625e4313898311fa1fe433a48ff866e0ccc476c3030c4e0552471c3330672163414c800101ae0cdc5b38517812626e428b48dfa7322c8a463c43d087e0e9c35c856100ad052e27c814a8c6313dc318408ba77602b40458278918701d403b8964917f16bc4554881910245820f1c35103c50b1616288a28bb31a942ec45fba48a17ea45bc01b0026475a45ac421116e449c88c83c5878a4e2225ec3c506de004400984bc856f136415b878e8ec710841da8d4306ce3c141e28f0e884322d41db83bb1dda230c45f842119c63ac2210c3b527124c749c791ab1a860e9c25584af1bd23c5400780131e0a0f2c911800708421c3c77b8fe10ec6014c1bc84f3049a3b3a461c8b507763c3a45fc8b507763b0a45ad13f116a49c47ba88b51dfe44fc61683b51fbe4c74740913927124e3c1d391ab087e12ac8a283cb001e108400391111fc21c3c029876306f213cc1269030916f0ed46a148b580023bfc89f8c2d1afe0ed489c93892356350c1d383eb095e004c89a85612446103c21684530b1e0f8a456c58707d522a62408f410ccd1fa63f48f4c911b135c8da406180c232aa2eec35d0bb9033606694548417082c4e5800112d9217e5f688a4906f0f0c4a444838cca120a25dc4bb16811f1e2ae94528f8b074c9a3477b808e463a374c0e10dd21ef23b6cdcd1f951cfe4c992cf13151a163b686be8cb710f40c24637a43236b429b45ef8bde3d9c7c78637077a3aca31bc6371c1217bc7b3837d1ee518de7598f890d0a18dc7bb83c316ed18de7c78f2d0bde3d9c020865b1f1a1a143b686bf07961dda2f7c5ef270a3acc39f8e090c6e3ddc1e0931c8c6f3cb47c7877b2316) (ReplayFast.packedGroup 6 0x33ba081c37d181203b410784db1b720de420c8c8702ea21249e18043020606fc0f94379890e121411b8b9f08a236121abcd4f078a357a18ec487090a11441e18b8285df09042d69237085a114c0f0408d811a2fc211bc3b90726473c5f2414b879a08dc22b845302950b8e1718bcf04ca32ba171c26104be300a169c41918f5083e1078dce84631afc8d1888c841f32e410782311a960df46b74267876e0e42118cc550462372c271826709663622133c20f09161afc3bc858d0ace1c646978cdc8463083c1bf8d6e841f30440768c1118aa122c10782311b964dcc6a58dbf0786362435f884d0ef108c61da8c550072122c6df83c30d0a3622107c20f19de372a107cc11041e352c1bd8d6e841f315401c84d926fa372c6b781991a2233720ccc4ef0916122412b805922f608c41bc414ba276099a06bc07302a61b8c0ad40c3890a2d4a049c093018633ba049c0d705b618240a582930332052c2b880d7018606ac16d869b014a1a5c04990170b661ad455082db014a05d421d80830952083c49193c9063a3e9c1bd8fa8841f1a4c30585171515066606180868297030c18f829881af030c043937b06ae0834256805b03e645f406b40c381da0004061829105c5030e14881990512000416d82ef0bda052c107826f03da030a107c2db03320a2400082ef0bda052c18c820f05920b4c073850685a70b6c25b806109da04b20a5c20f052a237c0a581eb1df9030e467820f000210fc459913b080a0684061419985b6083c000829505a60bbc0cc81ed0632141c0f58e0a8e2b08340a28595097d1c362fe92fd0e751bfe95294868df300f48de91d08d2b1fec0078019028206e442b46098d2a0292086c10d0f0d1696304871d09c218542d2947903c1181628785d90cf61812057c29500021be437f828913c22b7417480af0ea61ecc8108ada8dff0a2452f43f786720fda37cc29105122b32377c58d0c391bae32f81e08daf1364955917a8da7064c18445b1857e16c234bc6970f75029605288e4817f0e9c37880be8d970e9c15480be8d3b0ed413d86cb0d3a4c74052c0a50ed91a7636583b504f64c74472469b8d361a72365c27b0d291a6e129826120891a5e34d825304c23b3a34ac6970d2a1a6c1de869d9fea096c7d0469b9d86096c75a46978b920ef43dd469584a6098476783bd2089000e00188c6858b000c1624691800622a2318c0030c611a2e0018862846f000c11b40e9800603a2344c00323e9170600185c08ceb000c67a40c180060302075c00301d5199e00187ce8893000c2244653800620521eec00307b90b0600182c08217000c08542678006099a31fc0030c7d066e001819a865f000c197464d80063482203c003080d0d0600183408c03000c699432b80060caa2d6c003192916ae0018cbe8b47000c5e841b9800606e22cdc00310bd165600188368abf000c5fa455980062f4a2a5c003114d120e00184828a87000c48445338006193228bc0031149141e0018ac089ef000c49544ed800629da275c003110912f60018532894b000c4e843cd80060f32011c0030045128e00186668923000c436447f800621821fbc00311210fce001887a87c7000c43a43ab8006228a1c5c00310c90ce600188208243000c09040578006015a19bc0030f390cd600186ea8667000c36b43298006152a15ec0030d390ae6001838a8553000c34d42a580060eaa151c0030d2909b600186888487000c3294241800616aa11fc0030b4508a600185ac8447000c2af41618006058210dc00309ed081600184ec8403000c15e41f9800613aa0fbc003043507ce001849083df000c23f41e980060fda0f0c00307c5076600181f6834b09fca1441918006221a061c0030185060e1cc8fe082b307fc99e91e72535055e01093190baa06941d94155800628ec0108be282a70804975410180064ef406a8100827f27cc0388a84824b08140fc8a4681e72c4c286813e81b7000c1068506802f050c00b40d7874e02fe45683d68163000c000817b0b5902a620c8e04812b1d643ee408b9a261c3a03ec3d1074d01e613f92ba80d307945f9405184021be499f4003800601a403c8051011601e405481ef012a078403e40a98006361c028409580a2338c001408ba71e26ba03ec181121d01460458079000607bc0f08d1b00fa0144054936b012901460458c79194e01e40348003066a1a2c19b869702b226bc5fd80510b9a0aa203ec08b18f2329c034807900061a2c34b807d02b226bc5fd874900a101f66538003015213943b4936b00fa2fea054c0691b6201e468d8d071b79022e001807900d23cac4d7833706660f3c68d4079800601e4045936b179a01a4058408b811601e40018f2b00d24daca40826d1802315c5e183b509a645ec38b86db17ae0cd41998ccd03564f4c5fd408b80f21d24001938f00fb000c7958c7900a3022c67f8c4501ee134c001948100fa01441a98182811701a46d8938f000501e603c808b01ae303a045c0691b920dfc6b64079815201e400191ab00d2000c1e38db080f3035c05480790006129c5fd4079844607cc054803301b601e403e825709e245ec38787150e221f5436085150116000c34881e9232e46ac25783c7078211ac63c92371b1d022e001807d043e0d542ca94070f7214e48d583c71b6d01e61bf803300fa014412b84f103e6))) (q (q (ReplayFast.packedGroup 6 0x1224242807d26b644ec5d3407d811606641ae8003011a0ef403e8105044e4dbc0d1839907420cbc0ef81f7011616a4245848506ea481483a802505c62a7a197c08b22fe16a4912814f03460764197808902e20dd2197c08b034645fc2d49225029e0c760de81d880fb022c6e8917f00fa16a4082917f244a068c2fb814f074e0f441e9833503b210dc0b88617088d01f69ad913b0ed5000e2d4917f0786309441d801100861b3c03e913b000639d203ec3c3262e01f4197426786f60666046819904ce0ed41e0831c837331c464381b918b10c76045938f1af632a40dc8db8856f35dc0dc8daa84cf022ca408199833234e20dfc65f07e506666a2808d037e0a5413383c3192600e426c82b717c205b40cc83d1274106661e1829502da1b3c693808b063a34fc0cc858f1a6a331c0f080030bee123218ec4e10b1207a410d8520856f0adc2c68d3e856f0dfc69341bf811a06fc649820f1a560f340dc420f87860e9a0dfc08d037e0ed41e1820f1a5506fe04683eb037e099e69583cd041f06e464941bf8002022c1e88d35088e015c32e88548373122c35f91af0f9a1de438c86dd0cfe072c0eb867309b2462c428928123c1056e334808a82070e4c8dd938c81ff168407f8402811b311c045808d271e30c2046c08b188602346268669270d02361bd8c368117022c0468c47078e4acc98e8c4d178a0dfc61b408d811a022c623408d8206022c618808d182e022c628803f041e10640718c3b090e06e461f87e91839038e13391cf1da902360458c51183a038c61f8c4302b630ec13387790e3202320adc451071d038e020808b18a2083c20980e28207022c10783b5078631446188c3b04ce1de48d787190eb2472460b810310563072081c08b041e104c61f8c43183a0236045820f1086070c61588490ebe2f12045c20f02061354045808d00760ef43d48237037e35cc6c883c302b506fe045808d041e040c26a83bd046e121c24281bf056e0c746388d77173e2de42388534856f00ec26a83bd06c61d8438c9275195106fe10781030116023401d84d5077a0d8c3b08719000e32a410781030116023401d84d5077a0d8c3b08719000e08dc18e8c9c82b712145bc408d811a056c0df83c7078235ea0dfc103011a056c0df83b7078a4e1498e8d8106ae2faa0dfc15b011a022c10781bf1ae60fec3c787191af60f1c91e8c71000e32720dfc15b07824e1498e8d431b2e0de45f841b9890e12142288b9e82b7083c649810301160234695815b1a6234e4228842e82b700e4071c2b707f50236045820f0206135433f848b0396075c339852d07761afc3bc91af0dba1c643e6808d01c6324a046c3bb09161afc3ba876507f6121404683c716f1038e428918b25021512046cd911952122c35f87790e321b741dd8039000e4e3463d81ab0ef5022e0468d9f011a040c10780e302b6122c69a83c7247a0f146518c771aee022c003415b8cfe122c0e581d70ce600ec0ad83c31aee1afca2b82310ef24a0438c93d71945056e1de803b06ba13542458487090a2e0ca3d8d770d7e1de436e91a50fc64e32071c0e31a6a00ec6c683bd0f51038e1e38d431b190236107810309aa122c046815b01c610140dc84b31a62105c6328581037e1014243848507860f4c1e88cf717122e0c2488cb10d2116060818405076a0f341e983d119ee12440e18690896712cc1da83cd08a20f4c23c81c1055112ce245831d037f469469541b982b6038c107810309aa122c01d83bd0f521064259831d037206fa259cd5518e60df448c8bf085df121c244848516fe2eac2378ba685a7122c24491c48373083c20c815b01c606e420284b305de0f5416944b38002163c1f58485085e11bc595442f890e121459242d3890e12142488455164906e6202843f05a610bc0dc8088880b122c2438485074e2e5c2378b9285a7111c0e581d503ae121407383d505de1ac450a80d7138d038e046820f01c6040a0adc08d041e040c0ad80e39a720b4c01d83bd0f523644071840517f9038e07680e2880b0df46af40e38ff621240ba8dfd0cea038a0adc20f0916121c0e881cb03aa121420284b30b0228145c984711496046c0d986fd0dea056c03b8a9e8b03083c20284b30cfe121c0e581d70ce612141ed83d90b0211c4342c9c30b5b2eb49408aaa8b0307440e581d5090a27ac4cb8a330b0201cc08d86f28a6b21245f5837d1a9d12ce25985bd0cfe122c0e581d70ce61214000843b138a2e541ec8bb125022aba259c67f0396075c3398489090a10fc27e800107b227045d4928115511016081864f011a122424283a708ee101422883d108ae0e94590864f090211dc1d384850e2a44ec2238f4103f20f8c0f083eb0d6e2c441de853f0a6a3422202c64f0902479423b83a7041e16f40468103091212141e68b7f170e12fc21d8907085e170434483ea879b0eec1de8d2a872311fc943408d82060edc1e392b323564c746a1808d079a1c3c93a8390879b4c7424591af0d7e2fac6b98d8106af0dfc1ab408d878a02321dbc48b195249d438791af0d7e35ec1e084b3263a357c6d9837f17f90e466578c9906fe2f3a046cd97011a0de61bf8d54837f46946384103820635146dc83c725664c746e28c0906fe359a081cdab1ace00ec10784db06f637141be8c0901da040c6cd841307f61d943ae8363076a) (ReplayFast.packedGroup 6 0x19e42458673090a046c0678b97140a1954000880b07d21d541498cbb16bd033e0cc836100fa030c23783c3076a0f64081800303320d74046808b14f60adc38783f1235e0e4c0674103811a066401d808b0b6e19e424581cb03ae19cc64e8ca3196a515c1f891a5195e19541c091be818701f402693cd011501f602684850186040c083810500fa291a083c295090a01f44db4105811a040c24280a71621040e061848b07b2121458a40c3809a066424281030186291c1af8a4c8187030c0008103090a01f44fd8003033231ec08d86331951040e061848b090a0f6c58a40c387d6030c1cc83e8818706641ae83c8809b030c1da81ab011601341e18475019a4e1c07fc08d033200ec08180cf9b02099c6a740cd811a066401d81031aed013602680c307b60f640cc835d0cfe121c0e581d70ce612141e483990d09030e0268003090e072c0eb8673090a03345dc807d170606847328689038a27ec4db8211018646043a986e702a503360d58485019a11cc0678b7901fe000c0468199007631b420a8d5508a2040c6a740ff819a11cc0cc8485019e2de4133837d01fe36944508bf681ff0664082800301164e1c6418c03082a03b46cb88ad07d6114c21680d78b1e0782067c199011a022c1de8d6706f637149c38daa819b0664243848517060d7c5cf404d890a122c58a400383320234001804d07720ef46c2404d800606641ae808b009a169c91280cd079249c407a9202819b033400180ff019e4a5c59d80d70112000445640d783ce122c24283d716e5033e2428115011616dc33c81d1039619cc5c4812f011601342d380ff090a24742458b73020e48940668003022a072c0ea81d7256a0684067868f13f64c5406b89b681ff056c0e18480819f0e2c094866e809b033400181150116122c24280cf01fe2dcc02681490cba11b40f3923f07ad052608a8003019a03fc242804d09162dcc06784bf09010136242808b0b6e19e40e881cb0ce601342338b89025f1c0c52340ff800606641ae83c9019a02340cc803b091612142378471025e29344358a4b14ae0f6452a810303320d8404580cd00064b4c6e8834f1ae6361467e80ff0b4214e46bb878d0e164e1c2828d80825f03342378115011616dc33f8679091607440e581d70ce612140d98701101219545cb83db07b2271c5d992811561033e04585b70cf207440e58673091212145bf812f05de11c4067412f890a122404585b70cf207440e58673009a119c5d580cf8e06294a066c487090a03345088b9f09162e4c08a8199039607540eb835f17060f6c06b89c2819b121c2428b9f09162e4c2448ba701164dbc0cc85b70cfe19f43398435175e0d7c5c183d91ad62eb2001c0cf090a03342458003167a121c5c9820f00fa2dcc1cf83a105a6022c09792050292111c0008175183e0fa20a4c08b240a122c2428148819f1214066848b00062cf42438b93041e01f45b9839f07420b4c045812f240a033c0a4c61b01ea28140a48d0f04ce347a0a4c48b090a522a067c08b041e01f416980cd090a122c2438b9316e60e841cf8003167a04bc223800102ca05d40b883e902922acc22e845f09220ce406a80cf0d66174a0a4c571090e12142458b9300fa2dcc1cf892d05a602340cc803b06ba022c61c84e1034604d670e8bcb039904be2458485125a0664045812f140a4cc461c84e11ab2099c6d2412f891612144968115025e17ac6ac860706fa010c5fb412f890a122c5ca808b0b6e072c33982e68007083c03e82d30006022c8ec9205189d0336107807d05a6000c0458487090a0f441e980cd025e4dbc89d8b42825f0b4c08a808b0b6e19f40e581d50ce612141cc8b392276313c8ec845d08be015c24882db170e04d44fd40cd87a60f44107807d05a604540cc835d01161214097936f08ba117c06683a5073224740bb81f7029217ac0f48607008639d20fbc485123a0b4c045933102c230e42708e74829312145c3808b0b6e072c339814882ef045404585b7039619cc242805709222e1c0a4c2e713f504be15883d1041e01f4169811503320d7404585b7039619cc24282e3065e03341d28399123a04bc52d843909c217ac5c382e713f600040bb817507d600941498b36825f083c03e8485123a045416982e3056206641ae808b0b6e072c0ea81d70ce607940ee8145029207dc09789fb270e0b9c5c3861f004a035c16f8291136d0cbe107807d05a604540cc8487039607540eb848517060f6c1ec839b13862eb41978439028a035c508432f890e12144a5835d011617ac7a08c39175e05d4270939685c7022c2db8487039619cc24284310f4210cc480868d03ca11a45d782e714210b4e2438489090a13f45bf8399174d083e1e18199020a083c0458c25065d083e1e18cf7041e0f4c1e882e3022a1244169808b0b6e121c0e58673090a2e0c4fd8b3908ae0b9c02b8b8685a7022c10783d3078633dc2488c250006066404683bd1ace366c68280ff0f121cb41be82d318120fe466c432f8f42480a171c08b184a0f0c0cc913b020b12242428b7f06be2e6a03ec199011a0ef46dc40038006022c0cc835d1ba216a48bf822700fa010c08285ed0346175c32286b1112a12f41e88197046a15bc43741a3811613846e28381181104162d4931710dd01f66e883192331000e045819906ba000c6e8917f090e)) (q (ReplayFast.packedGroup 6 0x20c41a407f902e3cfa031c06500c61af486540639262472c9c2405180c61e6c6688063026e01fc4f48b1d257609d414380af160201444c8407f80fe0b2466881ed03ba030c0a7843f0efa083c25785668187018c996407f80fe018c95d828b0ef901fe031932d00c601e4270806300fe1854423407f859e13e411280c3097a01fc1648cd1250e0122164c06325760a2c56f84f900c64aec145824f0592053c158827519a20fe42a3937703d648948678dfb27ba21c445791f720a2412c399905283070fa40c183ea85cb06dc18e42e391861e044ec42df9772489a16cc6a90d462ed216bd46928d50b4e21091688587078418782428583446c8ab837f1d190afe25185a2824727d4172812283eb082437440418876488a01fd287152a00fc0fa8cf10bf201048038f330e62409a020ccf10bf24a1c0a8804109be0afc15d8f311286402215fd2870b1a054415f85ef01ee319c37686b90eba0ed441542bf8b1a33c42fc859710460ed45bb41f59e323e5c7d183df1f2500fe0a88253007e3eac1598aec807f094c01f85ef1fce0aec2d082b3176d00fe129803f1e363c8c67882b30bf21cca01fc4db04a600fc1ef8fad19e217e44a14123930626c416e89a2818f048c8ef40039b0e3b840768d1126e601949b580c71b0e0afc98e83b50782434c04a8037000e1c5c36d8003271a42f2001c095000e1c4c38d870f235e137401b81af21a2346480a8725217a13c429681f511de1afc8f0807b0b26460c2ba80030dbd0afe6c38fb8818f43541e380c7263a3982063d2b321b20dfc85c40959eba3c740638ea91eb613347ac80951e9e0f1c98e80391bee332438787170e2646bc36d871b009e3d4c1e28d431ea9031e7ac809525663d3a04acf5d1d5202541608f5a812b163404a82bf1bed0256291928701ea3d5c0f580ed01061fec1ae8f590586031c8d78bd501290b361f4816902f616547f042c39eb20fa41f583cb07861afc7a942c186f63d4215fc37d1ea100d601d80350082374a15bc65d0cc6078211bc5f72276078422e8652824b291c15f89cd024a08dc50f82b714921aac24c8291050e25bc97c8a28857f00041f582b7852608da140d2df230508de11b8a3e84cf13c43864237a4ae291a11ac1db2655089e80d90d88437096c7d141478816167c2a5801b028e431c16c405d82ea016c02e85aa842f1eac3d887410dca1e64185421187d61a641f4420f89d622aa101c20f05220a542a68501042250c41e883db1df6080a107c21107b60a442a685010002080c07e820e8407000414a82031192085c5a98b850a5627ea107c3b5074e15b41e88d4705221534280821b16ba089c14a80ed2862083c54642278a0215e42e58c0d0a7e28ac1928ae284370e9c1e88d470436495c0008295142650c455682e91db9086e1d383d11a8e0a4414a80ed2862083c547421796ba495c5aa4211852a0a24475420f8846366412f8edc83ef0ea41d341d788c6125a0a5c3a708ee19240a5843e83ab0f5c7f08b34839718ac43381b98bda23c20d1c4ef1ced065e2628c6e82b74dac3174157878e0e9a0aac05b07ad044679284191fdd042648d8fec82070d3c1a890e081d70f4c13840e7874e20bc23c40c78c3613d417f851b0ccd02c640c8976804316a433486650cbe089c01085cf02b616740cb828f06360ab40ab8013232e0f241f0402182b616a477e8669039613840588103059a0b0c010831b0642374415680c701ce020c0c340e793e2012a063c0eb223d02c62d480b10baa068c01084e1063616a415680831ce902c60588665000216a432f80c706361a4c156801b021205dc16b83451131031e00085a9018e04bc2208217062e141a058c02123860c6c57940218042056c2d48efd037203bc0738c7f03b20b041668103029e000414a84f51b761112010c5a906360ab408886691f760c840d1832502b6199432f82270042086427b83ad0fda251c058810307ba14dc16585f5018603067058a688163161c1ea828102a900862d4831b055a004c088801b004219a47dd83211dfa199432f8227016203040ea82991fc20f920eac58705160f740bb8c1e83a3124423f8048837303bc07384f681830ec494c84ad01810446088815b8636335a088c15b0b9e16a477e81b9196e04441f341b9834619a41e4831b02af19a433285a9055a3eec0ab415b834619a41e486650cbe16a411381b902b6072c2ce819707d1072e2d485d48373068c33483c90b52199432f822705561b5401088130181068e2d4831b055a004c97a419989c2086c28f4177891e09320abc0210766280c256815682b70a3c1cd889c82931fec0cb412f84ea12e411a410b81f21be2001c0030ca1041e0019332820b000c38441038cca1baa07fd2831181038e4408f7e819f219c25240cd857e23c2061c4e1047e0072046c21526b9022e23f844680fb0f0c22883ad021501362419386800701340018487090a06641af8b8309162e4c1ed89c30396075c33f867307b216b2026c487090a2e7c001c07d018611bc1e183b5009a022c24584850006292c1ec80cd07e203fa001c08b00fa030c23783c3076a02340cc803b0b6e19fc33c81cb03ae19cc2428003171e2e8c1ed83d913762e849408a070caa201c3ed8c9d01c608dc2688576800701f406183c3076a000c04681b9011601f4061846f0b6e) (ReplayFast.packedGroup 6 0x288455e8a5112e21a7c9818a4c87430d0c1d08321050e26fc55e81fb154e29fca2443a194da0a1c55e8343132207ec624434386860c841d0434387420d0c52783a9137a24ec49e8ba51742178c18a8b4a875b10fc025434386860c7c5b14343864a2e845d283a9137a08248bc83430f6d074e1048e0703a621fa1d4c29107432d8c92b8ba0873f008c913428584660a121cecb0d0ffa2caa1cbc02323310cde2fe837f1bd9002e39583ff0b2e002c3dc41f583ea239a187c30f04d507d6549829105260a1c4d98b7b157a01d428880bb0aaa07d45bc42f180462502159d1710c3a038a06bc3eb115a035a102c45304090916159824523220bc2157c0231069091e157833683e3008c0f84019801e00641238426855f0a9c157864c872705bc10c43918046521a057c023000202ba161c2c326c90dee02193910cea20e215dcff9057620b4885837d22de0dec89842bb8722017c824913122ce4a1c0a8817f0726436c12985ef0316442c676875b0e1e456c8c9895b05620acc39082ba8727361c8b643919232459a1bec58d007909e61be862f133509ce6f784191c41089e172883883fb30cc130825f1bd106de3b18f128337329462f4165a6ca089c1614163804639920a0ccbb0e9a1e92094c56b04e609e2093c7830879032e6728e6680470c7c1068129024e0c640db81630046079c06581fd09760eaa011c023036e0a2c10682e502862c5a011c1b702c6049c094820d00021fec692829904fe0b940b281410045058e0db81270252058c8cb84ab03fa066a0b1c163036e070c10687fb07220f241c98339124205821c9c1e705c90e460cd812702521fec1c841b782520e4c000820d036e08a40e183970b1a38ba1cbc0d9000204a41c9820d036e08a460f439380021b6414c43918cde0e9a01ec03d0a450e3e99b92c086fb368402543798ac620921bbc7431ded03ae104884e81cb039407542c583ca0b1210fc5e90c61078e10f81e285b31ab416c43758b0650c2157c295055d03a612080e886c70eec1cb436182ce116a109c0450425069e0d38dd486bf079c414434183ce18fa18ec69b0b910b46358873680d712f403542c382860b420c8c3410321089611284c0833705bc0cd421b8436096c20c80a4844f127416582c28437089c18e82610435096e04a835f04c2096c78c435f9e52094c79c43578002299c4bb800d14f229a410386a314320d3e68a9180866b297c5448aa3036225fa197cf8722010ca61e9847e863b23847fb43179e261d8c6da431192be029c4e442ff8a7e25745b642ef85de0a4418f8965024a07ec17f430f846623da17fc2ff13fa0c3c500869f050e2764a2489de861f0c84177430b8d4a321217fc29305df27cc2f987fd13f50b5698e881e849f093c155c2931191093e9c2858f263a161c0608e0b11ea111c98e923d23560d9c1d381871066003c00984ab07ae10f4300913b049d03069c2931d290246ac00780c10d6e2342060c5e1019e0302099d181146e2a92055c68d1136157c16a403d807a16349b986210c2a04ac09980ed07d60ed4055413381da021c01e86870c42188c2c683eb07d204ac099883d0d62290c1eb4133907a07c41e183d681573dfc8b08fe9219243e201fcc89234e1afa01ec58d01da0fa401e81990cbe169201ec58d01da0fa401f8087025600f40a7817901fe23dca3e403d825600f42c680ed07d20fac01f8955010e1fec41e80ab229e22c425583d707120f0c1cc81f10f8e264458d8b1d163228c458f81fb0d5635f2095c0ed0106010c8eb8675026500f6076858d07d600fc0f5808701064dcc155812b007a1f641e18706855703d44ac403f8b1a07ac076808701064dcc0ba861b0c4e05a402083e905de15b43f792bf055600fa177c0ed0106021c2c681eb0082186c0ba937306520bfc3258645063211ec26283e90a020c2c06982ee86170c441c842ff81da021c2c683e9010607ac02086270c3605d41569023250623dc076928326e600fe17f8a99007e10aa17fc0ed0a020bbe55e899116362e2c58e403d8256010c8eb89190eee2d1c0aa402f805e00f4098803505de00cc6718ec085df00bc01e8131006a338c6f3402f805e04c401c803d006a338c70d416182c605bc0ec4035806a32f4708802f1d7104c645b87fb007a00b4337813102c206dc09942e7895612dc2f4834c807b45d42ee82e71b0e0bbc01e80391d5d0bbe76080371e4d0ba6103833d0ea61b9c8c1875715750b9e4928eb9006e3c7a167c97d152e124c54e428d840e0a32164c44500950abe2b18561241d0a7e85b837b21ad0a363518b6b253d092e1e083a680bb05d4021805d272108e6939862e829f0bdc94340238002008c081c3e907d60e741eb40218b5200842eb40c384960a3417e40a1888e012a031c20b02be2902025cfb71dbe00e410e80631cb2012c82a80ed0ff6030c865858d250e4dcc04185670a3e07ac4aa85f12146404c27490b10206137c02c90cd047214bc04791ad0f721aec050829f060e0abc83740c380c6396407690550a02030c76f80631cb2012c866814f076a4dec3c5414f8a5e3edc0318e590a92155c02f882d277d030e76f90550ae20fac28890cd0a5e0ed47db803900c608bc9fd870f0e2e46b436d8ccd03f6472c36b80a11912428c27f863b01760d3c28280e106ee1b842dd8a86815f)))) (q (q (q (ReplayFast.packedGroup 6 0x495c4c0410393363c5c0798c7d02662c1a080c63b06d103e640d810081db008c16f40d18a2a033e27784f12039030e734937507024132060ca7d05c2029c779408d89a623a2043c0f917b90076000816f02e2021a000c01d05f20004010c3eb00420fa200ec00500020fac1e0801d00463cac043843b1e424ddc0ba84af10ce0b448f1812d0185021e795804704710076046801d000200141f483eb0782021c21d87fb1fc20f5c34785650ad21f1c060804d26d608040c0923b0b8611a45dc8e0b018729c450c8a7314de29b48a08a788183001400083eb07820fa400e808707ae1a3c21d87fb019e030c1fa923b08d60a8a043c43b000a1fec419804506da4dac9b98113095e021a00ec01d0046011c8cc40218782324200ec01d09ca008200ec6b9078200041f4801d05f2324200ec01d0d7200041f483c101820dd41eb40c1800203041f440cf8d7200041f480c309c60d942f081030b8d030e1e0817f26e603062f083d6803b00041f480d101a607b41b9882d030100160028001256600746c383c705f2030c56788d10182130a061c00501860f1c17b828b11950306327832507a2495c1ea8996803b001406080c3078e00740b58613057e01b41d3401d8ff60014060801d01864acc31494711b0e1ad41e382f92356350c0078013094a145c1ab8d17019e40dc12a8fe4819f098c196401d8c1a186427282b7047e09dc602801c81870f1c35c40c180020f1c45640538a5a2dc2020cecd2066031c7ff4005800a01043178f2b09ca0db40c34041800a138c790808c800b4acc9c7800102a217e443385e102ae00bc6c384a7078e4e240078013000a03041f584cb095e01042b886b5058216740678e0b0bca030c45a81b7218a40dc02984f3048a12741fe40c3818642bc7e8911d04ce40a2061c37f09de385c72b870d1d1d02360c3937302b5021e433889e80f303f414c401b91560a2c03c819d00362aca03ccf3505b6021c1a280d8803722ac3138345115609ec69d8ace801302a404381111e6e062c13189531156038c061800900360b1c62780ed04fe01e40a3845506720d2407e930e8037030c00488ab243a4cb413f801b01da145c3088301011a0ea2061c4f90b16161407682c70c22030a004c623249200241a3418b978e399a054c08704f63cdc02f886906fa0694054858f01db22ac071824103c2114c3ca40a984f6254c02f886904f622ac07181a501524d94916827d096e1e5422a868b250d02a613d80e3029e313c4cd88bf0a1e07841a58f16810f08cc12e82550152066c1028e67010e0df4a0a408784aa0814733818b04ae21f445580e312a6021c206907921c2165c2c68b7704a61c3c0f1852d078643aa043c58d01da148c07a808684a721f493a8ee8840b095c12a827b1a8e39aa0cdc0a904662a640258b9d0436094c1fc88f90b0a162c04182048153097412b82550466096412f895304f602a40cd425f9a8e163401e8bc684bb097c088827b04e609741998d471f950cce088827b04e6097411983331a8e066a199c11104f609cc12e84191a8e3ca212fd26b0129081628b8333085a0812088c1111f8d0966129821b1c1a33c460f82950d6a203c04188030b0a145a129c21b07e2096401e825f04e6094c71384191be109ce1398e1084bf09641fd8c6084b3097c12c8c9e87f709cc1298e3487e3086c70683fb03d6025402583f907e2021c041804087f7148c10d43f9812a03b41f8c8f908322ca2195c089012a0a461958b1a85134fc42bd42039cbe39441018dda81fb0a441448001052a03f456783f1164e2c1c55f85110b950fc6000829524ae2c242e889e487cf27ac3fe89e487cb0f1c88f43e19d8a098c78943df8a1a266a1eec421236d0f6e5988fea83a701cc0e943d5814e28ca1e8c3ef014e263a1cbc39713ed0f367e092228773023c3918c88876f275c4bd43a39fba3fcc1dd8ec0862f0ef46b441f7874607da0c4c90d216500ce145931d0066093c0db81891c3e0eec70d8e15078a350c70b41b7a3a63a641e28d431d150626145931d0066093c0c48e0b04c2397c2c783bb2902232c0968e5503961d9c21e418985164c74019824f031239ec73b83bb1ce20f146a18e7283130a2c98e803305260cec2b884d3007245eca4084ef0e261c6c38b86db0e1e46bc9db8ea31d3a161c2c79389094e013c00980051d0a166c7474033849e15c40fe885b031206dc0198dd31bb6377c27793b7271e37b2019c24f036e216c75d80330ae20dfc76d94811df20ddc386899b09e21ad40e58eca83130c5c0c48de683fb07f459f43a9879e0bf4025436b8546342a0ccccf10b1a0662195c9eb023628ca0ccc61509c2147c0cc865f18090ace36886588407242c71b40ef809a012a004c36b05660c8400483050a320a64101836b0642002418282b3064a487418d8519053213e444a864301de0caa004c2b306420022159c36b05b60c84271832507520b1c145827f0a46128c17b8089056631ba1d4c36b0642138c25782fb05fa4cb400d86270c2203d416d827f09461c1c637436b8b1a33c41d4828904ea00f427184cb07d60ed4108864f06d50ece92b8b0086d700d420d841f06d61f343e991ad0e3232248e88ec0875312bc35892bb243a3e0c00d831b05590c0e0428302859327c416441e98ff613240f443a186860e841908287063e) (ReplayFast.packedGroup 6 0x140dd801b08e20e9c03682bd05e9006e2c6800d064a008c18c80050036187c1c88587009209dc29981f70055006e006832500460d14145800505b611dc1ec807d25860a6421d840b003631ba03ec00d000a06ec15e8e74801b0a2c006819b05ee008c10681c502c60324192858d0ba60bdc01183450ae20b6c10681510b1e161c230812113360cec2898d4d06e21ff41c2807505d1003603e827b0b1a030c1928023041a07142b080c90b1a01f41ec83d722fa12b404f827b02c60dbc007858f001a24bc717419b804601f413d820d038a058c192858d013e0ad435a843b080e066c2b083d90681066e71782cc80fb0d1416d807d05e20bdc145806503364c741ec80f50c720ba4157419b804608340e2807d068a0b6c2c3819b22e623720cdc2db07b20f2442083f302bf038c637407d82c6008c064820d068a0bf4627832505b6174c1b5807c813f008c04f406382be082c0cd806285c708640ec42538bd6094a170c29124ae231216fd12b1faa3db43da9116820b0cc405d810485af1efc7d241a383463a62167d36b0791066e103819a822310848b140fd81fa0442166c0fd0f2503e607e80f8804303f401042c781fa0eda160c0fd06210afe07e8392856f03f41d040d781fa035a157c0fd17210ab63fd846480c703f4031429981fa483a14ac0fd05ad0a3e07e82cc842303f4108418381fa060a0a5c7fb029502fe07e80be851b03f436540db8ff6036a00bc7fb002d0a2607e88ac850703f4141427f81fa1cfa13ec0fd184109de3fd836084e703f427d415d81fa0572138c0fd147909be07e8b8084cf03f4171416d81fa05b212fc0fd10b9057e07e815e84bb1fec26342598ff61042114c0fd0451095607e936684a71fec303424d8ff60a3a015c7fb0055035607e80d4848f03f4413424581fa0fa210cc0fd0431090e07e898c848303f44ce423b81fa263a11cc0fd131508ae07e8996840b03f44ba420181fa25ea0e3c0fd1309070e07e89c4837303f44db41b781fa26620d2c0fd12d5067607e8968833703f44b9417181fa258a0b7c0fd134d056e07e8994828f48740e540cd8b620332099c6b5084a486414581b88263205c25d824c824f1084719412380ea2b52089c7c51d59033e0a18041073d02ce07e83ea81270f846f5408388f638ba037c85500ad014e1038288808301bc02083b500a61abc01180030b1a1824006406f80820ed41d382951a22014c76e83d302da2e6436786af0b1e12340a184ec80a701041da802706321abc14a805305160b0c95e84b700dd014e357829500a6050c041838e80a70a4c1e74041852a020c0208319054e1abc011820d0286061414a80830082049c357820d0d6a0c64123824302860d6a020c0410d5e163414582c305261c94567404180821abc106802300a6024c14983cf0286476432d409386320a5404186af054e0ab40a1838f096e017c5ba4053852a020c35a858d0632014c63f809280a7009c357829507b203d4811879302da0a2c13886af0b1a06ec145847f0586177a020c04100a5024e2f0824280831abc01180410126000c5ce807c81271abc025807d08e20104011832506320a4c14a808300062a64205840f08761e0c25b87f7133648b410d844317010106357802300ca012c1928319052605a414a80830b6e4dac03e8c7f0ba610ec137828b07b2034446c8471008101f658d87fd05262c02029c29311b90106029807d0ffa01044cf89ad135202cc4c4407d960e01f44d2894e80fb2b6410380e126ae4c0436f8671172e4a545d5405380a62c1c16e8b4913420a345a140538082014c92b899f135a02cc4d44053930e0b744c44041841212543d886e52306038405d84b0804f163498e83a70d5e033c03e816902f6009c23c8041074a1652020c2950d6a22b403e80cf004e11e4240864300ae01040f040278d5e01f406786b5074e0c948f2847f07a6009c315804189ce2d3a013c3a7052a1abc03e80cf064a4794098847f01a60f4c0ba8319004e07d421d88ad00ae18d42d785b7052a020c63f82c3059e36a40d5857101260c743f08e4700a6095c020407d819e009c35786b5052a22b41d3862f022620f41eb81230d2a0834224807d11ee07d436180930019044e3178ae500464c2c08940cf819e1abc14a8083055d033e01386b50d5e033c21285e70bda48645728295115a0e9c2b88235107a0f5c0b68083091a07d491181c708d20ec47f485270e4a08aa067c0270d5e07d421d81750d6a0a5445683a70bf2020c28b80d1065e131430580cf1b5204c47e482610266079c1eb413382a2019423f80d312fa2a5c52e81b105e5033e1e9806b08fd009e35786b5052a22b41d3806505260a2c04180270fda0f4c07a80cf02ea11fc28b806b0d1a17b4305848d098a1a7419a40cfa2e6009e14a86b5010605b435783a70bf21fec09984250c5e48642f680cf1882123408981c310ae00b401341338d5e0e9c0b4817b019e0ca41d383d305521654073832523c9033e2fc857107ba3b740988d9904c2023427484f109de3f8495e80cf205e0ef4765412388f21144089d2190d6a087c31787fb08f220bc2ae823a81a32e749e4838c810f0e340fa402790f23bcc6d485710c1245ec38787110d82021c1de80270a2a458a060c2950182048a043c0d121ca409487b905d1eca0d44043411192f6)) (q (ReplayFast.packedGroup 6 0x126c07687ab063211c45dd40bf813a0f640448afe813b02fc04e80b2817f2c1c043827325c208ea057cb07010e08ec4f2934f0f621b940a9809d847602ec1458ab881172c1c11d86ab04e651245334089960e021c48a823a810f08ec35386a113360084586402f908a4af4032802f0ba60a4c3599319010e0f3c2d98df31de6182406c8a7304e206c40584087809605ec0458191017e2e64043402f811202bc60f8817108a2dd2010c01d019600bc16d83e6803b00741df801d00fe00843219453000a2c1c03f80cb0d621f7c1928063007e0b6c04e8075092a01fc35887df0f621b9462d88d0813b2a2480180a723d5008601086b1064a01fc071866b0c8a0272071c0cb003a008433080ef01c616340f7854d18ba2c22071c03f01c503be01f850101c7001403f81390cc20c9435882ad177e14da010cb07003b0c9403180cb05b60bdc01f807f003a163407892571466495c19e87530dce0acc010900305160f645404021a4ae1b3458a83d91621007616d8c63064a01fc35880b3048a1f7c01082bf003a0dcc069880d0636088c0b08e4b20ed008612280b306e600847f083c301c5034603f86b10b1a222a065c03f0196034403f86b10c5a179c2f6862f229e19ac3ec8325011203bc2c680b281a3019403f86b10c5e16348a7866b11622d3412283d7078602ca065c07f0d62453c33580d1000a18b42f385ed0c5e16343ec810316ee061c91280cb095224c2081c07f0d62453c33580d1000a18b42f387d90fbe10240818b1b199e2c02081c07f115604ac06540d180fe1ac431685e70bda18bc2c6914f0cd61f64017832501120344077c7df08120eb43eb83c71155034604482ef16ee4e140c589cf12ce1f5c28e8342805f00fc0178073064a05441488089251100be0688509007e01cc0a8807f0bf2193c9438e951d2e135425087eb0fca1c6438d80ef048a00bc8e88e1881df193c2b88de5014e127a068d257077d00fe19280d114660c6c57c819314e60c84115807500fe1ac401f8b250fbe49fc468403f81a229cc18d8af906422c1c11583251466018c03f863d020614940778661007e1e143668b270dca16343a885ff05a100fe583822b162a042c53086f70a221ab40298a09007e3062085c07f0b1a0b441ec82db05662342081c22b00ea1e8c3d386e50eaa1d5c9538abf05162c9a077c0d114e60c841158b07064a28cc07787450e821b9c368874b0d9a23449538b1507b22c9a077c31b01a22be496583ed0a4a0e2403f9453064a28cc0c98a7306422c1c11580630d621dc414d80ef162a1e143668cd5164e1b8437288d10b1a1bec3a883c7051606cc19e82e11636045416d9023028e2fe2077ca73160e08ac7f08abf01761bdc6a08b27014e0f6446840d186420c94031831b00fe1ac432780ef24ae08ec57a849503264c443d587ad014e1e7c37d88d103661f7c170843b274d027603186350c8603440ca8acf24ae22f411d88b915ea01d424a81b5042e1eac3d687b1014e027405187410f3e1bec37286d3089e06cc070918301ee14c41ca80b90ee503be1f78ccf034903460ad8ccf160901fe0cc807f048a09642ac825900fe173c358865f07e6078412e8637073602ca03fc0d10b9a173c0a481e900fe276c1f98133183d03462e685cf0292156203fc07f0ab2173c2e6824d0292091203fc07f020601fc2e685cf029204bc1b9928680ff06640df866901de17342e78325069a244c17385ed245a042c149936b00fe22dc0689017159d042e2e785cd069a0974334824501660e6c1674103833236b207fc1db03ca079c0c282a5241903be32f86b101fe03bc2ce84a90cbe03fc1f98057009503fe07785cd0b9e04bc0a48343157a09342a68b1b24ae0a0c680877f18ba183c5ad40f396360ecc077c293056d03960a1838e8157098405540d9942e0812054c6830151035e37780ee812f025c07240d583ba0b12064c2bb1d4502fe0f380be8157133c38640a98d1e02aa01ec13f02dd00ae039864080030b6c1068023001a02a401585010dde148c17b800106e607ac07f803d25860e44a448323041e0572061c27301e500ae00680790152083401181ab02a20c9401582f70002032406a8811018503566d48f61030621e412282110df2042c06980f705464232064c31905ee0834011864d054e22dc96140a9864a02a4015800d0c4a091430f820d00020b6c011837301a615b40c88196815300ac00682f70d7209141e18c9b11ee0dca015c0d9001a0b6c0158b0705b202a4289822b160e01d4103826b046601e4061c8f7048902a616c833f0ea21f6c5d881c307be1bdc4a28075040e2b841878b94813f153413580b5050900ae00682db0ffa08ec1048102801b0124015801b001a06ec0118345041a027c15a86ff10620e9c15a843d0bee0f4c06b8453097d027e0068049074e158423b84a30056006c0118345056a23cc37f407d8a264fb2024c3d9001a00ac0ab80491cea003400d84710b1e161c0dd816b057a10f415a85f704da0a2c14c840f28ed0126015801b00460d146a386fe8057083400681bb03e620b40b6868b02fe006c011834505b60c9401580d300fa11c42e980e500923bec05481f480fb00340158325233d012677d90028057083400681bb03e605b4345828b01a9006e00681bb041a006c3458229051601b412a401b801a) (ReplayFast.packedGroup 6 0x4a1c0b680ad01662a34145858f0b1a02ba059c0650516163c2c680af04e208040eb899a815f158430482c326ca4af40bb82cb096a0d7c0578d9904c20f72057c3d30d9e11fc6da826110f102b692b8069004e0104021899b00fb018c17586a901fa0d3c511404380d201040178043015a02540328003004e07d420c8293003609f43fe8b8700fa2a5a056c069004e022c2d94069a50e01040178043008a09ec1d38069015e02cc1a280ac816705e435a806d0d1601ac07a85e70c1a083c0fa40ad85b60194059801b037202b405d881c81670d140348905003502be943834500d2006c1d3856105b601941eb80b500da1ff4056cb87085206e2034c041005e0114034827b1df501a61d38561250e0f4c2c7868b00d2117c0744069a50e0e9c13d8041005e01140b3817922e6039c2ca405f81720382017c58d0526475c02d9287005e11fc02f80af004e46ac45b8069018216cc072860906360d5a034d1d700b64a1c017847f015e46ac9df402fa3ae017c0578027005e0c6c186806908fa0f3c392833a805f475c1d380ad0ac2016c2c7806b00be22dc1bc80af004e46ac0b6928703521164a42802f248902be8eb83a7015a016c2c792870d1601ac2ed834500c60b6c05785b70c1a00048d8899a815f0e9c8eb805b0b1e4a1c056868b00d605cc1a2827b05b646ac0b688b7015e491418d8400815f12040af40ad8ac20552020d287001a0102043c903010d02966e983bb1c29025e223845f057901ee19283a710aa170202ed38f05a501660de80f880a34a1c01d404780ca00f61be803a800700ec1be8003007642a47d88735214e087401e8ed90072011c04a81af20a2023c2978051047a322413a805d20da03dc93a870f0e2e1c4c8d786db0e36025c84f8edd01f61afc8f0807b06a601646174097a1424294228909d06a213bc36487b900b2165c80790ab26ca1d9c978405d80063ec48548ed900a24284828852f047a486c1838af280a3000c01d8fb1215200f476c8047012a414485281af007201441da83c3213e0174119927500f7023c3878717235a46bc36d8c890d7e02b42ad82810ad501761aa852f1f621cd4853821d201e02942788cfb00f6152438785750ae646b436287b9243616640834051a50e3ec40d58095214a05443da93cd2155011e023803a807b000c76c80030076429401e805d009500f67d88735012a012c7d8803920a200f41d380b307960104357828b00a24f340a8816902f622dc0b6809721560c4c2ca81d905524f1c1d28852807b42a41da83c3018e01442b8803c80a342a484f8edd0d7e46ec66640038076000c023c919009500ee72f8e0f008e00ec728938f1cb5011e6ed803909b200ec7288e61008e0254003870f0e2e1c4c8d786db0e3602bc72e8e371cb60f1c72984ef0d8a0142057c03b1ca24acc72d4047807639440238e611bb6136410e93771cba2da438783971c8638dc2cb852f2716394a028ce57078a013c72a403b9cbe0d7401d403d8796091201dc03b1cc2035c012403b9bb638dc2978e5109ae16dc01e8d2d1c1e00ec8fb8c1f1c4a09d403c83150b8a390c2cb8af70e1e078c729403d807a38dc7288ddb011e1f748e68203062e1d640c991ad191202ec49a403d923e39448648e0e8077394448f8ddb007615c4012819900a213e473080612192025471b91f704ea01e490e92bb0a4600f4113403b923e376c7288e0f1c6e00ec5e5408b852602ca01ec02315420c541438130805739fc6f283bb1d29006e059816f011600845ac8b530412006c092933d0f621b945428075007a038200dc08b02de0e9c35a802100560834011801b019e01040768c1f247611dc64d845707ed022e5a9816f16ae2a1407580b3007b02ec1458aca80570bbc0b78b53041200f40158b5713fe044a015c2ef02de2d4c0108b590be600aa044c0bb0326063c0944001813a2c24039823b000228bc0fd8089000228bc039809d161208ec010899b0a1a1c145834089961a1a7c3e88a66800300044f2823b013a2c2403980bd160e1aac70387b10dca0222039caff015e0274584823b00422c340398001145e2c1c045933d15721eac7f0879f03060e243d28b0480e7027458480730a22299a039c23b13ca01cc04e8b0900422c3434f88b9117a030c3b787db160e074c6ba90810af60e1c462803b017202dc29e853f0356283408b8382818708ec04e8b0900422c3434f87b1269e2c1a057caff015e27c411d8001145e07ec061899b013a2c245838b130cee000451780d30ada027458486a5160e060c1eb8b05071219b2061c99b013a2c2411d8ab90aaa16444f28001145e07ec5898b06817f317424c867b053902be4cd809d1612030c583409d815e021e05f8b0d04762c1c1398001145e4cf43d886e5013a0f6457f8087230502760008a2f160e02fc5868afd267a1ec4372809c817f00045178b07047600844cd84970f621b9404e8afd07b22bfc05e80eb14cd027611d808718b502269898a66800308ec000808780ea299a000c0bf161202740008b07010e008c139823b093642043d780b501761e5c55c808903e208d434a801708e20e2c5738b05160215f45814089817e08ec583808704e6126c0448aff1612420405d8ab90ada1eac3cf80b5013a032c23f819f03420f5c1c48804819700045838087004608341398181028a))) (q (q (ReplayFast.packedGroup 6 0x5400d80931c3e3a7c01482a105d2027200dc571075e006c6eb80911c79006e00283b50ae2031c5e58dd2802b00b402c9174802300141da85711b5200d44378011111d004e0048041064a06ac56785870b1a1ad400283b50ae2382c0e581fd047e32846d4803510de004606381cc801700240208325159e163435a800500920e7c0868e0a80130a2c003800b00122b3c2c685870d6a00440e583e3002600fc32340138d6a072c06a82db0026077c1d582f7001e027417487fd0455004e15e82e28023002c004858d0b0e1ad403f823f0c3e32840089287116e0592008c005076a15c401a813510dd003e03a8077015a1ff40ce400b80122b3c2c68587001e382c1f1800b0cc238ba005c58d0b0e2b3c005800f0012382c1f180830d6a00143ef8296801f002c0048acf0b1a161c35a9287116e09ec21d8aa10a2e219c01f800f034e0ae45488a0a801f11ec392400b80122b3c2c3858d000e1ad4002807f0c3e015c3058e0b021e05b442c805700fe0a5a004c58d001639d40058acf0b1a4a1c00480050b1a161c00783c3116e4a1c35a801115ca4864009851701fe11b2009c07f08f5004603f800f029e22dc9d28a90801f05b40058acf0b1a161c00386b5000a0f24007801100260a5c41f40138b3a0fcc246872480234a1c005858d159e002631782db02e60024637400f80fe17ea005c00b000a16341f2400b8b1a161c416800b250e05e40b6804504a6016c35a817302ce0b6c00283c7000e092c00786290cd60c9c954836b18dd003e03f860d158d002e2c68587000e092c35a862f243208fc272821f1175001e1ec8005800a001c04b800b1df609ec01e8422800f003c005834504f6004400380970b1a00144cd8acf0a26049a008c0050b0e0e9c1eb800b068a001c04b858d00c212ac4cd8acf2712144c169400f803e001404b800b0212163408883450056098c5674007801600141d38587000e01b41eb4007852a00142c6801f012e001c00791d30022002c16d809d159e1ff412b8abf027608aa008c3450017001400f800b183e0e9c127828900220f2c2b881d51592223c43786bf235e08c43e68e6b099a4782008c005003e002c60f83a719360a24133814307ae3f840f381df1066163c05485428017007c002800b1dba163c2c38011270a520491e83a707ae20cc44540118016012a007c0051fc20e9a005c005001e002c2c683dc80170014007802f0015003e0029385001e0044009938f226e3c1c1dd915e802724dc3178d068023003c9c2800500ba108413c400fa70a007c002923d001e108416983a70ac20f5c6a188330022455a007d23d003e001400783a3074e15841eb81ed1066441c008c1f9088e0344483400f8016520400f923d22ea4e14002857100220dfc89883a7235617f40558fe1001e266c2788251205d00469c29481003e48f48ba800b04ca362c008800507760dfc8898f69221e17f401891ab2712266c8868013095e1ad41e64011803e001400884f109de3b2c1bb899b074e1ad47f081ca802315c4055808d066e3be2005c01f000a15c4211938523a6001c40084d3290248f48ba822f0e1e1c5c38991af0db61c6c00580ab1bda03240278e848017001400f8423000e4e148e984ef034639c46ef83631cf5001e0528e1e800b1634145858f000e0e9c00f8005183e002c0458561004e39d4008866900de480a008c025183e072c042800d810e2b3a005c007003e04b4002801f089a0aaa002c007003e003400280ed05260c646ce800b0f062d9a002c00d000e007c91e81c1271e001402581870c5e0a4c4f84005a47a001c00f807b000a27e2006c007074e007c2b0800d0392382c2c7828b046e232a006c007001a0b540068007003e0054096800d002a001c127829300210056002843c8023007c694827101fa495c0538a22801b001c127801f0526002c21f88f500964e3c444862f05820bb4138400b874e0a4c003801f0ac2447c22294810d6a219c145859d11e200cc70582c701fa495c4ee4007874e158400d86b5013200342ce800700221b3a003c01b0d6a16341d38561001a17b4035859d0c6a0bdc158809705260a2c1e9801f0796010c06a80cd03b201a410c832505b60a54039839d1c06386c74d8015034614ec2a08359000e0874005870e8087163400f8e2f159d003604c80970b1a006c149828b05b6007c17d88cb001a001471780431a51026604b829301320bec2c6801f0136113204cc3a70b1a158400d86b5003e0bdc2ce8e75089a3af4330814a812f0a4c468401b816602d405783a700360f4ca4082bd01320d9c8d584ad0e5e0ec404b8212816b02cc05a837f015e0e9c1e982bd0132006ca40923d02a20d9c256872f0762025c16f40b5815e0e9c1e9858d003602cc15e809906ce350c256872f0762025c8a840b3803e16341ed80af02a2006c88f938f078a338c67c85b50f6a3e04700837f1ed502be1498304815b080403b81708037163414980ad05b6026c00f844d003502b600f83031ce9026e1d3801f0b1a39d41e9800d057a05f4378828d01cd006e145829300361ff454b8ad10372048c5c3406985ca0afa008c0112355010e1378271014e026a01ec58d07ba00be1bf83810189009e4788b8d0491007e03280690086009c001803d003e0ef414f40278526010c03483a7004e01040178045001e) (ReplayFast.packedGroup 5 0xc8446d400f800607fc00484990f621f6c3d787f1001e1814058400f8012000c0ff80bf0bf2007a006c003001a00043fe800d0bf200044818ace801b0c840078013001a0002009c7fd0005003e00688d10bf200044818003001229e42de8be6801b06ac001848103fe002424c87b10fb60a1c0068a7906162b12006c5f90ba600242de802919e214fc8b5850f14d1002e18a8a648013000c007800106420034005800900260c5418f80150bc6006a007d2570005001600f9450800700141158001002e2c44001800f0042266c192807c801f00041158207001e005c58882ff1655005e0018005127e003c5398511000a00041158207001e1ab48c087510fb615fc002822b001e00040298003000a000453989030456003c16e8aef154208cc01180250aa62c543a08017146601d400e8b2b19761d3c3a9871f0dce09a406e927523ee1c3c8d786bf02822c941cc8e3d06fa419200bc22b001e000c002800112060b745778aa10466008c55f8553162a034c33b85ed05b60064811829b0286036c00b86c7044a01140e88af9031a0c22012c22b001e0004103874b146d008e3568555089615ac132813c800b0014007822b14e60c84595869f050e512455f4005845607ec18f8a328007003c5398511045600140018001000e1ab41039357013e0202001c34500050016017822a800708ac0188b1b00060014025400380060254011837a80070194001835d001e045420c804b005a29cc45b8511008e43649e48e46800b0194001835d001e266c050850d02ea025420c86030fea1f6ca1e8abf004a518c02680051105009601290d0805b10ec4f5832b063e00b2011c023009608ac98d8031807600be03a8a72805b00040a8822b14e624e4038805080570a1c0e340298ba6517c8b6402794ce4b5450c4005800a0a3a012c0050421007e0028a248037001451a4015800a2bea009c005036d003e0028b26801b0014597400b800a234a004c00511a9001e03c8005801e0a2c0028007088e00140048007029a0a4c1644005852600141ec828b0016001c0064009801e307c0038013133601041498063001e00141458015079e29cc59986a707b2002200ac2930676004e0208065001e001c00283b50ae2163434b831d0bbe4c6c12d80370026000c16b835d0a52086c901818880274a1c1498007010d0046120822b034a1d1c121400f85b600141a283d90516002e003899b013a1aa43fe8a73045601d454d400994b229bc535935f14e5001e149800b0b1a0a2c0098009008206ac5678007000a0ed42b880110496003c1ed88890072233426c80c70122418a007c1ab05b600141da861f001e)) (q (ReplayFast.packedGroup 4 0x2862002c0010642002c0018009001e1dfc00281ff093215543d887db0f7a0e044cd80010efe01940ff84990f621b9406f80a30fb61aac9b187ab23d247e4297808f04424be42aa87af0f221edc0068115023606b4082813713a6085417c8180801f003c00180051336002c0ff800909321eb43f386fb0f561d048f487af0f2e06ac12382410022090c0c9935302b2498432b829b04be046408e902301ea212c11c827f01620154665400f862a0002006d259083a0d5404440018006495c000400b801600341438001000607fc00484990f6e1d54667800119760902006c321000607fc00484990f6e1d54006400b800607fc00484990f6e1d540058321001b2c2c000400b838e2b1452c80750012000c0ff84990f621b940e387ad0df64b540008a590016225c44987ab0e82037407080a3039e0c5455b81b325ee1a0408c83b88017019c02f4005800607fc00484990f621f6c00280b1023e0c2c0158000800b000c004800d0016001428585bf28a10036281855116c1002e00181ff0012126400683b500261eb43f381ab0202002c0134005800607fc0048499001a0ed4007801310ee21cc2fc80050b7217f45ff8b610a9e08b2009c0030f6e1d543d887db00122ef42878c8b0bb20004a2885510a9e16f42dc85bf002608b419088d68027) (ReplayFast.packedGroup 1 0xf30002000c002831f050e289a001c275000e0014001831f0349000e00480030d56082493c92f9063e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28967 : (runProg 6 (evenMask 217) (s28967,get4 s28967 0) p28967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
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
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 34] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 51] [30] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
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
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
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
  intro h26 h36 h44 h46 h84 h86 h88 h90 h94 h99 h100 h104 h106 h112
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28967 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R Z7304 u85 85),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z5028,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2108,Z6018,Z2108,Z2108⟩,⟨(R Z3094 u44 44),(R Z6743 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4220 u84 84),(R Z7597 u99 99),(R Z189 u100 100)⟩,⟨(R u88 Z1165 88),(R (R Z5243 u84 84) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6158,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3247 63),Z6860,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4524,(R Z7763 u46 46),(R u65 Z434 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5535 u26 26) u90 90) u106 106),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2647,(R Z6436 u46 46),Z2647,Z2647⟩,⟨Z3456,(R Z7015 u70 70),Z3456,Z3456⟩⟩,⟨⟨Z612,(R (R Z4780 u84 84) u112 112),Z612,Z612⟩,⟨(R u36 Z1834 36),Z5804,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6619,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3683,(R Z7164 u44 44),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3984 u84 84),Z7356,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5066 u84 84) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2189,(R Z6038 u70 70),Z2189,Z2189⟩,⟨Z3114,(R Z6763 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z256,Z4340,Z7646,Z256⟩,⟨(R Z1256 u26 26),(R (R Z5292 u84 84) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2511 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z6882,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z481,Z4612,(R (R Z7788 u44 44) u99 99),Z481⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6486 u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3517,(R (R Z7044 u82 82) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z648 79),(R Z4834 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1906,(R (R Z5847 u106 106) u112 112),Z1906,Z1906⟩,⟨(R u49 Z2932 49),(R (R Z6676 u44 44) u46 46),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3735,(R (R Z7186 u82 82) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4048,(R Z7392 u46 46),(R u1 Z45 1)⟩,⟨Z939,(R Z5144 u112 112),Z939,Z939⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z6082 u44 44) u70 70),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3152 127),(R Z6790 u85 85),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4388 u26 26) u90 90),(R Z7673 u44 44),(R u15 Z320 15)⟩,⟨Z1370,(R (R Z5428 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u113 Z2536 113),Z6246,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R (R (R Z6913 u46 46) u70 70) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z543 79),(R Z4672 u106 106),(R (R Z7813 u46 46) u118 118),(R u79 Z543 79)⟩,⟨(R Z1629 u30 30),(R Z5639 u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2770,Z6560,Z2770,Z2770⟩,⟨Z3589,(R (R Z7080 u85 85) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u94 Z713 94),(R Z4890 u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u104 Z1951 104),Z5943,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2982,(R Z6700 u46 46),Z2982,Z2982⟩,⟨Z3773,(R (R Z7248 u82 82) u99 99),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R (R Z7458 u85 85) u99 99),(R u65 Z126 65)⟩,⟨Z985,(R (R Z5218 u84 84) u112 112),Z985,Z985⟩,⟨Z2340,Z6124,Z2340,Z2340⟩,⟨(R u94 Z3213 94),Z6828,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4436,(R (R Z7736 u44 44) u99 99),(R (R Z378 u24 24) u40 40)⟩,⟨Z1401,(R Z5504 u112 112),Z1401,Z1401⟩,⟨(R u113 Z2569 113),(R Z6302 u85 85),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3393,(R (R Z6978 u46 46) u70 70),Z3393,Z3393⟩⟩,⟨⟨Z593,(R (R Z4737 u26 26) u90 90),(R (R Z7845 u44 44) u46 46),Z593⟩,⟨(R u36 Z1726 36),(R Z5732 u106 106),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u127 Z2840 127),(R (R Z6588 u46 46) u99 99),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3641,(R Z7132 u44 44),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z745 79),(R Z4959 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),Z5991,(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨(R u63 Z3025 63),(R Z6723 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3832,(R (R Z7270 u82 82) u118 118),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,Z7326,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R Z5039 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2130 u106 106),(R Z6023 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3099,Z6747,Z3099,Z3099⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4236 u84 84),Z7609,(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5261 u84 84) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6164 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6870 u46 46),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4542,Z7767,(R u65 Z446 65)⟩,⟨(R Z1470 u30 30),(R (R Z5539 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u36 Z2657 36),Z6455,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3463,(R (R Z7028 u44 44) u70 70),Z3463,Z3463⟩⟩,⟨⟨Z616,Z4802,Z616,Z616⟩,⟨Z1871,(R Z5813 u112 112),Z1871,Z1871⟩,⟨(R u104 Z2902 104),Z6627,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3699,(R Z7169 u46 46),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3996 u26 26) u90 90),(R Z7364 u99 99),(R u65 Z32 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z5093,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2212 u44 44),(R Z6054 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3118,(R Z6770 u99 99),Z3118,Z3118⟩⟩,⟨⟨(R Z268 u22 22),Z4360,(R Z7650 u118 118),(R Z268 u22 22)⟩,⟨(R Z1283 u90 90),(R (R Z5299 u84 84) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2524 49),(R (R Z6219 u46 46) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R Z6889 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z496,Z4628,(R (R (R Z7792 u46 46) u99 99) u118 118),Z496⟩,⟨Z1553,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1553,Z1553⟩,⟨(R u49 Z2701 49),(R Z6536 u99 99),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3542,(R Z7050 u82 82),Z3542,Z3542⟩⟩,⟨⟨Z669,Z4851,Z669,Z669⟩,⟨Z1913,(R Z5857 u112 112),Z1913,Z1913⟩,⟨(R u113 Z2947 113),(R (R Z6682 u44 44) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3756,(R (R Z7199 u82 82) u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4072,(R Z7397 u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z964 u84 84),Z5162,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2295,(R (R Z6088 u46 46) u70 70),Z2295,Z2295⟩,⟨(R u127 Z3164 127),Z6812,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4396 u26 26) u90 90) u106 106),(R (R Z7678 u44 44) u46 46),(R u79 Z335 79)⟩,⟨Z1381,Z5446,Z1381,Z1381⟩,⟨(R u113 Z2540 113),Z6256,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R Z6920 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z551 79),Z4692,(R (R Z7833 u44 44) u46 46),(R u79 Z551 79)⟩,⟨(R u88 Z1649 88),(R Z5649 u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2778 u22 22),Z6566,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3613,Z7101,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z728 15),(R Z4904 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5958,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R Z2990 u26 26),Z6706,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3795,(R (R Z7253 u46 46) u82 82),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4168,(R Z7487 u85 85),(R u36 Z148 36)⟩,⟨(R Z993 u24 24),(R (R (R Z5226 u26 26) u84 84) u90 90),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2344,(R Z6133 u99 99),Z2344,Z2344⟩,⟨(R u94 Z3222 94),(R Z6844 u46 46),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4456 u112 112),(R Z7740 u99 99),(R u88 Z396 88)⟩,⟨Z1411,(R (R Z5512 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2594,(R (R Z6316 u85 85) u99 99),Z2594,Z2594⟩,⟨Z3399,(R (R Z6996 u44 44) u70 70),Z3399,Z3399⟩⟩,⟨⟨Z600,(R Z4747 u112 112),(R (R Z7849 u46 46) u118 118),Z600⟩,⟨(R (R Z1760 u100 100) u106 106),Z5740,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u127 Z2849 127),(R (R Z6596 u99 99) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3649,(R Z7137 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4972 u26 26) u90 90) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z5998,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u127 Z3049 127),(R Z6728 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3848,(R (R (R Z7283 u44 44) u46 46) u82 82),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R Z7334 u99 99),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R Z5047 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2135,Z6027,Z2135,Z2135⟩,⟨Z3106,(R Z6754 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z201 1),(R Z4252 u84 84),Z7622,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5266 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z6874 u44 44) u46 46),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4593 u106 106),(R Z7773 u99 99),(R u65 Z452 65)⟩,⟨(R u94 Z1483 94),(R (R (R Z5555 u26 26) u90 90) u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u36 Z2666 36),(R Z6460 u99 99),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3489,(R (R (R Z7032 u46 46) u70 70) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4819 u26 26) u90 90) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1892,(R Z5824 u112 112),Z1892,Z1892⟩,⟨Z2912,(R Z6659 u46 46),Z2912,Z2912⟩,⟨Z3710,(R (R Z7173 u82 82) u85 85),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4014,Z7374,(R u1 Z37 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5108 u26 26) u90 90) u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2236 u99 99),(R Z6063 u70 70),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3122,Z6776,Z3122,Z3122⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4371 u26 26) u90 90),(R (R Z7655 u44 44) u99 99),(R Z272 u22 22)⟩,⟨Z1341,(R (R Z5309 u84 84) u112 112),Z1341,Z1341⟩,⟨(R u113 Z2528 113),(R Z6224 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R Z6898 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4640,(R (R Z7796 u99 99) u118 118),(R (R Z509 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5586 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),Z6547,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3560,Z7055,Z3560,Z3560⟩⟩,⟨⟨(R Z693 u46 46),Z4857,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1922,(R Z5869 u112 112),Z1922,Z1922⟩,⟨(R u113 Z2956 113),(R Z6690 u46 46),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3761,(R Z7228 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4100,(R Z7424 u85 85),(R u1 Z91 1)⟩,⟨Z969,(R Z5177 u106 106),Z969,Z969⟩,⟨Z2326,(R (R Z6095 u70 70) u118 118),Z2326,Z2326⟩,⟨Z3182,Z6819,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4408 u26 26) u90 90) u112 112),(R Z7682 u46 46),(R u79 Z344 79)⟩,⟨Z1388,(R Z5477 u112 112),Z1388,Z1388⟩,⟨(R u49 Z2544 49),(R Z6280 u46 46),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R Z6931 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z565,(R Z4710 u112 112),(R Z7837 u46 46),Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5720,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2811 63),(R Z6572 u99 99),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3617,(R Z7109 u99 99),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z734 15),(R Z4917 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z2006 104),(R Z5964 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3012 u106 106),(R Z6713 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3816,(R (R Z7259 u82 82) u99 99),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z158,(R Z4196 u84 84),Z7577,Z158⟩,⟨(R Z1046 u22 22),(R (R (R Z5230 u26 26) u84 84) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2383,Z6139,Z2383,Z2383⟩,⟨(R u63 Z3234 63),(R Z6848 u99 99),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z406,Z4484,Z7747,Z406⟩,⟨(R Z1418 u26 26),(R (R Z5518 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2598 49),(R (R Z6336 u46 46) u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R (R Z7003 u70 70) u99 99),Z3420,Z3420⟩⟩,⟨⟨Z604,(R Z4761 u106 106),Z604,Z604⟩,⟨(R u36 Z1770 36),(R Z5789 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2859,(R Z6600 u99 99),Z2859,Z2859⟩,⟨Z3661,(R (R Z7143 u99 99) u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z753 79),(R Z4984 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2086,Z6007,Z2086,Z2086⟩,⟨(R u127 Z3057 127),Z6732,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3860,(R (R Z7287 u46 46) u82 82),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3906 u84 84),(R Z7341 u118 118),(R u65 Z24 65)⟩,⟨(R Z810 u112 112),(R (R (R Z5059 u26 26) u84 84) u90 90),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2156,(R Z6032 u70 70),Z2156,Z2156⟩,⟨Z3110,(R (R Z6759 u44 44) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4316 u26 26) u90 90),Z7631,(R u65 Z238 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5282 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z6199 u82 82) u99 99),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3261 127),(R Z6878 u46 46),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z466,Z4601,(R Z7784 u99 99),Z466⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2684,(R Z6477 u46 46),Z2684,Z2684⟩,⟨Z3496,(R Z7037 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4823 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1899,(R Z5838 u106 106),Z1899,Z1899⟩,⟨(R u49 Z2926 49),Z6664,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3721,(R Z7182 u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4032,Z7387,(R u1 Z41 1)⟩,⟨Z924,Z5116,Z924,Z924⟩,⟨(R Z2241 u99 99),(R (R Z6068 u70 70) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3127 63),(R Z6783 u85 85),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4377 u26 26) u90 90),(R Z7659 u99 99),(R u15 Z305 15)⟩,⟨Z1364,(R (R Z5420 u26 26) u90 90),Z1364,Z1364⟩,⟨(R u113 Z2532 113),(R Z6231 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3316 u112 112),(R (R Z6907 u70 70) u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4660 u106 106) u112 112),(R Z7809 u44 44),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5621 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2755,(R Z6555 u46 46),Z2755,Z2755⟩,⟨Z3578,Z7065,Z3578,Z3578⟩⟩,⟨⟨Z704,Z4877,Z704,Z704⟩,⟨Z1931,(R Z5918 u99 99),Z1931,Z1931⟩,⟨Z2968,(R (R Z6695 u46 46) u118 118),Z2968,Z2968⟩,⟨Z3765,(R (R Z7234 u46 46) u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4124 u84 84),(R (R Z7444 u85 85) u99 99),(R u1 Z104 1)⟩,⟨Z978,(R (R (R Z5208 u26 26) u84 84) u90 90),Z978,Z978⟩,⟨Z2330,(R Z6103 u82 82),Z2330,Z2330⟩,⟨(R (R Z3202 u30 30) u46 46),(R Z6824 u44 44),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨Z354,(R (R Z4418 u26 26) u90 90),Z7686,Z354⟩,⟨Z1393,(R Z5484 u112 112),Z1393,Z1393⟩,⟨(R u49 Z2548 49),(R Z6287 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,(R Z6972 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z579,(R Z4720 u112 112),Z7841,Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5724,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2824 63),(R (R Z6583 u44 44) u99 99),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3632,(R Z7114 u46 46),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z741 15),(R Z4928 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2059 104),Z5978,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6718 u70 70),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3828,(R (R Z7264 u82 82) u99 99),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4200 u26 26) u84 84) u90 90),(R Z7592 u44 44),Z162⟩,⟨(R Z1153 u24 24),(R (R (R Z5234 u26 26) u84 84) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6154 u46 46),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3239 63),(R Z6853 u99 99),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4508,(R (R Z7759 u44 44) u46 46),(R u1 Z415 1)⟩,⟨Z1439,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1439,Z1439⟩,⟨(R u113 Z2624 113),Z6412,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,(R (R Z7008 u70 70) u99 99),Z3437,Z3437⟩⟩,⟨⟨Z608,(R Z4771 u84 84),Z608,Z608⟩,⟨Z1791,(R (R Z5798 u106 106) u112 112),Z1791,Z1791⟩,⟨(R Z2881 u24 24),(R Z6614 u46 46),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3670,(R Z7158 u44 44),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z759 15),(R Z5008 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2096,(R Z6012 u44 44),Z2096,Z2096⟩,⟨Z3071,Z6738,Z3071,Z3071⟩,⟨Z3864,(R (R Z7292 u82 82) u118 118),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R Z7306 u85 85),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z5030,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2109,Z6019,Z2109,Z2109⟩,⟨(R Z3095 u44 44),(R Z6744 u46 46),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4224 u84 84),(R Z7599 u99 99),(R (R Z190 u84 84) u100 100)⟩,⟨Z1174,(R Z5244 u84 84),Z1174,Z1174⟩,⟨Z2401,Z6159,Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z6861 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4530,(R (R Z7764 u46 46) u118 118),(R u65 Z437 65)⟩,⟨(R Z1445 u84 84),(R (R Z5536 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2652,Z6438,Z2652,Z2652⟩,⟨Z3458,(R (R Z7023 u46 46) u70 70),Z3458,Z3458⟩⟩,⟨⟨Z613,(R Z4782 u84 84),Z613,Z613⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R Z5807 u112 112),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u104 Z2891 104),Z6620,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3684,(R (R Z7165 u44 44) u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3992,(R Z7357 u44 44),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5069 u84 84) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2203,(R Z6040 u70 70),Z2203,Z2203⟩,⟨Z3115,(R Z6764 u85 85),Z3115,Z3115⟩⟩,⟨⟨Z258,(R Z4344 u106 106),(R Z7647 u44 44),Z258⟩,⟨(R Z1259 u26 26),(R (R (R Z5294 u84 84) u106 106) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2514 49),(R (R Z6215 u44 44) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R Z6883 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4614,(R (R (R Z7789 u44 44) u99 99) u118 118),(R Z483 u26 26)⟩,⟨(R u94 Z1542 94),(R (R Z5574 u26 26) u90 90),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6490,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3524,(R Z7047 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z656 79),Z4836,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1907,(R (R Z5849 u106 106) u112 112),Z1907,Z1907⟩,⟨(R u113 Z2940 113),(R Z6678 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3738,(R Z7187 u82 82),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4056 u84 84),(R Z7394 u46 46),(R u65 Z63 65)⟩,⟨Z940,Z5146,Z940,Z940⟩,⟨(R (R Z2292 u100 100) u106 106),(R (R Z6083 u44 44) u70 70),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u127 Z3153 127),Z6806,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4392 u26 26) u90 90),(R Z7674 u46 46),(R u79 Z328 79)⟩,⟨Z1371,(R (R Z5429 u26 26) u90 90),Z1371,Z1371⟩,⟨(R u113 Z2537 113),Z6248,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,(R (R Z6914 u70 70) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z544 79),Z4676,(R Z7815 u118 118),(R u79 Z544 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5643 u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2775 u22 22),(R Z6562 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3591,(R Z7081 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R u94 Z716 94),(R Z4894 u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 Z1952 104),(R Z5954 u70 70),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2987 u26 26),(R Z6702 u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3774,(R Z7249 u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R (R Z7463 u44 44) u85 85),(R u65 Z128 65)⟩,⟨Z986,(R (R (R Z5222 u26 26) u84 84) u90 90),Z986,Z986⟩,⟨Z2341,Z6130,Z2341,Z2341⟩,⟨Z3215,Z6840,Z3215,Z3215⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4440,(R (R Z7737 u46 46) u99 99),(R (R Z379 u24 24) u40 40)⟩,⟨Z1402,(R Z5505 u112 112),Z1402,Z1402⟩,⟨(R u113 Z2570 113),(R Z6310 u85 85),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3394,(R Z6979 u70 70),Z3394,Z3394⟩⟩,⟨⟨Z594,Z4740,(R (R Z7846 u44 44) u118 118),Z594⟩,⟨Z1737,(R Z5735 u106 106),Z1737,Z1737⟩,⟨(R u127 Z2841 127),(R Z6590 u99 99),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3642,(R Z7133 u46 46),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4966 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),Z5992,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨(R u63 Z3036 63),(R Z6725 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3842,(R (R Z7279 u46 46) u82 82),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R Z7330 u118 118),(R u1 Z16 1)⟩,⟨(R u15 Z768 15),(R Z5041 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2131 u106 106),(R Z6024 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3100,(R Z6748 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4240 u84 84) u112 112),Z7611,(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5262 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z6871,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4544,(R Z7768 u118 118),(R u65 Z447 65)⟩,⟨(R Z1471 u30 30),(R (R Z5540 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2658,Z6456,Z2658,Z2658⟩,⟨Z3465,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z617,(R (R Z4813 u26 26) u90 90),Z617,Z617⟩,⟨Z1873,Z5814,Z1873,Z1873⟩,⟨(R u88 Z2903 88),Z6628,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3703,(R Z7170 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4000,(R (R Z7365 u44 44) u99 99),(R u65 Z34 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5098 u112 112),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z2214 u44 44),(R Z6055 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3119,Z6773,Z3119,Z3119⟩⟩,⟨⟨Z269,Z4364,Z7651,Z269⟩,⟨(R Z1285 u90 90),(R (R Z5303 u84 84) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2525 113),(R (R Z6220 u46 46) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z6891 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4632,(R (R Z7793 u46 46) u99 99),(R Z506 u90 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2705 49),Z6539,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3553,(R (R Z7051 u82 82) u118 118),Z3553,Z3553⟩⟩,⟨⟨Z671,(R Z4852 u106 106),Z671,Z671⟩,⟨Z1918,(R Z5859 u112 112),Z1918,Z1918⟩,⟨(R u113 Z2952 113),(R (R Z6683 u44 44) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3758,(R Z7217 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z88,Z4078,(R Z7411 u85 85),Z88⟩,⟨(R Z965 u84 84),(R Z5168 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2312,(R Z6090 u70 70),Z2312,Z2312⟩,⟨(R u127 Z3166 127),(R Z6814 u46 46),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4398 u26 26) u90 90),(R Z7679 u44 44),(R u79 Z340 79)⟩,⟨Z1382,Z5455,Z1382,Z1382⟩,⟨Z2541,(R Z6260 u99 99),Z2541,Z2541⟩,⟨Z3326,(R (R Z6923 u70 70) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z555 79),(R Z4694 u112 112),(R Z7834 u44 44),(R u79 Z555 79)⟩,⟨(R u88 Z1650 88),(R Z5690 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2779 u22 22),Z6567,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3614,Z7104,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z730 15),Z4910,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1977,Z5960,Z1977,Z1977⟩,⟨(R Z2991 u26 26),Z6707,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3800,(R Z7254 u82 82),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z149,(R Z4173 u112 112),(R (R Z7488 u85 85) u118 118),Z149⟩,⟨(R Z995 u24 24),(R (R (R Z5227 u26 26) u84 84) u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2345,(R Z6134 u99 99),Z2345,Z2345⟩,⟨(R Z3224 u118 118),Z6845,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u104 Z397 104),Z4460,(R Z7743 u44 44),(R u104 Z397 104)⟩,⟨Z1412,(R (R Z5513 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u49 Z2595 49),(R Z6318 u85 85),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,(R (R Z6997 u46 46) u70 70),Z3412,Z3412⟩⟩,⟨⟨Z601,(R (R Z4754 u26 26) u90 90),(R Z7850 u46 46),Z601⟩,⟨(R Z1761 u100 100),(R Z5747 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u127 Z2850 127),(R Z6597 u99 99),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3651,(R (R Z7140 u44 44) u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4975 u26 26) u90 90) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),Z5999,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨(R u127 Z3050 127),(R (R Z6729 u70 70) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3849,(R (R Z7284 u44 44) u82 82),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R Z7338 u44 44),(R u65 Z21 65)⟩,⟨(R u79 Z789 79),(R Z5051 u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2144,Z6028,Z2144,Z2144⟩,⟨Z3107,(R (R Z6755 u82 82) u99 99),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4313 u26 26) u90 90),(R Z7626 u44 44),(R u1 Z207 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5278 u84 84) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6195 u82 82),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3257 127),(R Z6875 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z455,(R Z4596 u106 106),(R Z7775 u99 99),Z455⟩,⟨(R Z1499 u85 85),(R (R (R Z5559 u26 26) u90 90) u106 106),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u36 Z2667 36),Z6464,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3491,(R (R Z7034 u70 70) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4820 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1893,(R Z5828 u112 112),Z1893,Z1893⟩,⟨(R u49 Z2914 49),(R Z6660 u46 46),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3716,(R Z7175 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R Z7375 u118 118),(R u1 Z38 1)⟩,⟨Z917,(R (R (R Z5111 u26 26) u90 90) u112 112),Z917,Z917⟩,⟨(R Z2237 u99 99),(R Z6064 u70 70),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3123,(R Z6777 u118 118),Z3123,Z3123⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4372 u26 26) u90 90),(R (R Z7656 u46 46) u99 99),(R Z273 u22 22)⟩,⟨Z1343,(R Z5310 u84 84),Z1343,Z1343⟩,⟨(R u113 Z2529 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R Z6900 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4648,(R Z7804 u46 46),(R (R Z510 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5599,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2738 113),Z6548,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3561,Z7058,Z3561,Z3561⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4869 u106 106),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1923,(R Z5870 u112 112),Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R Z6691 u46 46),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3762,(R (R Z7229 u82 82) u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4106 u112 112),(R Z7428 u85 85),(R u1 Z92 1)⟩,⟨Z972,(R Z5179 u112 112),Z972,Z972⟩,⟨Z2327,(R Z6098 u70 70),Z2327,Z2327⟩,⟨Z3188,(R Z6820 u99 99),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4409 u26 26) u90 90),(R (R Z7683 u46 46) u118 118),(R u79 Z346 79)⟩,⟨Z1389,(R Z5481 u106 106),Z1389,Z1389⟩,⟨(R u49 Z2545 49),Z6282,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R (R (R Z6937 u70 70) u85 85) u99 99),Z3357,Z3357⟩⟩,⟨⟨Z567,(R Z4712 u112 112),(R (R Z7838 u46 46) u118 118),Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5721 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),(R Z6578 u99 99),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3618,Z7110,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4923 u26 26) u84 84) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2007 104),Z5966,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6714 u70 70) u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3817,(R (R (R Z7260 u44 44) u82 82) u99 99),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R (R Z4197 u26 26) u84 84) u90 90),(R Z7588 u99 99),(R u36 Z159 36)⟩,⟨(R Z1048 u22 22),(R (R (R (R Z5231 u26 26) u84 84) u90 90) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2384,Z6147,Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R Z6850 u99 99),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4488 u106 106),(R Z7754 u44 44),(R u1 Z408 1)⟩,⟨(R Z1420 u26 26),(R (R Z5519 u26 26) u90 90),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2610 49),(R Z6338 u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,(R (R (R Z7004 u44 44) u70 70) u99 99),Z3433,Z3433⟩⟩,⟨⟨Z605,(R Z4764 u112 112),Z605,Z605⟩,⟨(R u36 Z1773 36),(R Z5792 u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2860,Z6607,Z2860,Z2860⟩,⟨Z3665,(R Z7144 u99 99),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z754 79),Z5003,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2087,Z6008,Z2087,Z2087⟩,⟨(R u127 Z3061 127),(R Z6733 u85 85),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3861,(R (R (R Z7288 u46 46) u82 82) u118 118),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3919 u26 26) u90 90),Z7342,(R u65 Z25 65)⟩,⟨Z811,(R Z5060 u84 84),Z811,Z811⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z6034 u70 70) u82 82),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3111,(R (R Z6760 u46 46) u82 82),Z3111,Z3111⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4320,(R Z7632 u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨Z1235,(R Z5283 u84 84),Z1235,Z1235⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6200 u82 82) u99 99),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3263 127),(R (R Z6879 u46 46) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z472,Z4604,(R (R Z7785 u99 99) u118 118),Z472⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R (R (R Z5568 u26 26) u90 90) u106 106) u112 112),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R Z2694 u100 100),(R Z6478 u46 46),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3498,(R Z7040 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4824 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1900,(R (R Z5839 u106 106) u112 112),Z1900,Z1900⟩,⟨(R u49 Z2927 49),(R Z6667 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3722,(R (R Z7183 u44 44) u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4034 u112 112),(R (R Z7388 u44 44) u46 46),(R u1 Z42 1)⟩,⟨Z926,(R Z5123 u112 112),Z926,Z926⟩,⟨Z2278,(R Z6071 u70 70),Z2278,Z2278⟩,⟨(R u63 Z3128 63),(R (R Z6784 u85 85) u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4378 u26 26) u90 90),(R Z7662 u44 44),(R u15 Z308 15)⟩,⟨Z1366,(R (R Z5423 u26 26) u90 90),Z1366,Z1366⟩,⟨(R u113 Z2533 113),(R Z6232 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R (R (R Z6908 u70 70) u82 82) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z519 15),(R Z4661 u106 106),(R (R Z7810 u44 44) u118 118),(R u15 Z519 15)⟩,⟨Z1606,Z5623,Z1606,Z1606⟩,⟨Z2761,(R Z6556 u46 46),Z2761,Z2761⟩,⟨Z3581,(R Z7066 u118 118),Z3581,Z3581⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4885 u106 106) u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1934,(R Z5935 u44 44),Z1934,Z1934⟩,⟨Z2971,(R (R Z6696 u46 46) u118 118),Z2971,Z2971⟩,⟨Z3767,(R Z7235 u82 82),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4132,(R (R Z7449 u46 46) u85 85),(R u65 Z115 65)⟩,⟨Z979,(R Z5211 u84 84),Z979,Z979⟩,⟨Z2331,(R Z6104 u82 82),Z2331,Z2331⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z6825 u46 46),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z364,(R (R Z4419 u26 26) u90 90),(R Z7687 u118 118),Z364⟩,⟨Z1394,(R (R Z5490 u106 106) u112 112),Z1394,Z1394⟩,⟨(R u49 Z2549 49),Z6290,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,(R (R Z6973 u70 70) u99 99),Z3378,Z3378⟩⟩,⟨⟨(R Z587 u44 44),Z4724,(R Z7842 u118 118),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5725 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),(R (R Z6584 u44 44) u99 99),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3635,Z7115,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4930 u84 84) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2060 104),Z5982,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z3018,(R Z6719 u70 70),Z3018,Z3018⟩,⟨Z3829,(R (R Z7267 u44 44) u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z172,(R Z4204 u84 84),(R Z7593 u46 46),Z172⟩,⟨(R Z1154 u24 24),(R Z5236 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6155 u46 46),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3241 63),(R (R Z6854 u99 99) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4512,(R Z7760 u44 44),(R u1 Z421 1)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5529 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2633 113),(R Z6416 u99 99),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R (R Z7011 u44 44) u70 70),Z3452,Z3452⟩⟩,⟨⟨Z609,(R Z4773 u84 84),Z609,Z609⟩,⟨(R u36 Z1821 36),(R Z5799 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6615 u46 46),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3672,(R Z7159 u46 46),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z760 15),(R Z5025 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2104,(R Z6014 u46 46),Z2104,Z2104⟩,⟨Z3082,(R Z6739 u99 99),Z3082,Z3082⟩,⟨Z3866,(R Z7294 u85 85),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,Z7320,(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R Z5032 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2121,Z6020,Z2121,Z2121⟩,⟨(R Z3096 u44 44),Z6745,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4228 u84 84) u106 106),(R (R Z7601 u46 46) u99 99),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1181 u85 85),(R Z5259 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6160,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z6862,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4538 u112 112),(R Z7765 u46 46),(R u65 Z440 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5537 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u36 Z2653 36),(R Z6443 u118 118),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3460,(R Z7024 u70 70),Z3460,Z3460⟩⟩,⟨⟨Z614,(R (R Z4799 u26 26) u90 90),Z614,Z614⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z5811 u112 112),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u88 Z2892 88),(R Z6623 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3686,(R Z7166 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3994 u26 26) u90 90),Z7359,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5071 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2204,(R (R Z6042 u70 70) u85 85),Z2204,Z2204⟩,⟨Z3116,Z6767,Z3116,Z3116⟩⟩,⟨⟨Z260,Z4348,(R Z7648 u46 46),Z260⟩,⟨(R Z1260 u26 26),(R (R Z5296 u84 84) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2515 49),(R (R Z6216 u44 44) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4620,(R (R Z7790 u44 44) u99 99),(R Z484 u26 26)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6534 u99 99),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3536,(R (R Z7048 u44 44) u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z657 79),(R Z4845 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1911,(R Z5851 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2943 113),(R Z6679 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3739,(R (R Z7190 u82 82) u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4064,(R Z7395 u118 118),(R u65 Z65 65)⟩,⟨Z941,(R Z5158 u106 106),Z941,Z941⟩,⟨(R (R Z2293 u100 100) u112 112),(R (R Z6086 u46 46) u70 70),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R u127 Z3154 127),Z6808,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4393 u26 26) u90 90) u106 106),Z7675,(R u79 Z331 79)⟩,⟨Z1375,(R (R Z5430 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u113 Z2538 113),Z6254,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z545 79),(R Z4680 u112 112),Z7816,(R u79 Z545 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5647 u112 112),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2776 u22 22),(R Z6563 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3595,Z7097,Z3595,Z3595⟩⟩,⟨⟨(R Z719 u70 70),(R Z4899 u112 112),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1955,(R Z5955 u70 70),Z1955,Z1955⟩,⟨(R Z2988 u26 26),(R Z6703 u118 118),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3793,(R Z7251 u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z141,Z4160,(R Z7465 u85 85),Z141⟩,⟨Z990,(R (R (R Z5223 u26 26) u84 84) u90 90),Z990,Z990⟩,⟨Z2342,Z6131,Z2342,Z2342⟩,⟨(R u94 Z3216 94),Z6842,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4444 u106 106),(R Z7738 u99 99),(R u104 Z386 104)⟩,⟨Z1403,(R (R Z5509 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u113 Z2575 113),(R Z6312 u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R (R Z6980 u70 70) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z595,Z4742,(R Z7847 u44 44),Z595⟩,⟨Z1757,(R Z5736 u106 106),Z1757,Z1757⟩,⟨(R u127 Z2846 127),(R (R Z6594 u99 99) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3644,Z7134,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4968 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5994 u99 99),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u63 Z3037 63),(R (R Z6726 u44 44) u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3845,(R Z7280 u82 82),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,Z7331,(R u1 Z18 1)⟩,⟨(R u79 Z785 79),(R Z5043 u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2133 u106 106),Z6025,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3101,(R (R Z6749 u82 82) u85 85),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z199 1),(R Z4244 u84 84),(R Z7619 u46 46),(R u1 Z199 1)⟩,⟨(R u88 Z1217 88),(R (R Z5264 u84 84) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6174 u82 82) u85 85),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6872 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4546,(R Z7770 u99 99),(R u65 Z449 65)⟩,⟨(R u94 Z1479 94),(R (R Z5541 u26 26) u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u36 Z2664 36),(R Z6458 u99 99),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3467,(R (R Z7030 u44 44) u70 70),Z3467,Z3467⟩⟩,⟨⟨Z618,(R (R Z4814 u26 26) u90 90),Z618,Z618⟩,⟨Z1874,(R Z5817 u106 106),Z1874,Z1874⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6655 u44 44),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3704,Z7171,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z35,Z4006,(R Z7367 u99 99),Z35⟩,⟨(R Z887 u22 22),(R (R Z5102 u26 26) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2218,(R Z6056 u70 70),Z2218,Z2218⟩,⟨Z3120,(R Z6774 u44 44),Z3120,Z3120⟩⟩,⟨⟨(R Z270 u22 22),Z4368,(R Z7652 u99 99),(R Z270 u22 22)⟩,⟨(R Z1286 u90 90),(R (R Z5307 u84 84) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2526 113),(R Z6222 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R (R Z6892 u70 70) u99 99),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4634 u112 112),(R (R Z7794 u99 99) u118 118),(R Z507 u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5584 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),Z6540,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3555,(R Z7052 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z676,Z4853,Z676,Z676⟩,⟨Z1919,(R Z5863 u112 112),Z1919,Z1919⟩,⟨(R u113 Z2953 113),(R (R Z6684 u44 44) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3759,(R Z7221 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4092,(R Z7413 u85 85),(R u1 Z89 1)⟩,⟨(R Z966 u84 84),(R (R Z5174 u106 106) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2318 u46 46),(R Z6091 u70 70),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3175,(R Z6816 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4400 u26 26) u90 90),(R (R Z7680 u44 44) u118 118),(R u79 Z341 79)⟩,⟨Z1383,(R Z5457 u106 106),Z1383,Z1383⟩,⟨(R u49 Z2542 49),(R Z6274 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z6924 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z556 79),(R Z4696 u112 112),(R (R Z7835 u44 44) u118 118),(R u79 Z556 79)⟩,⟨Z1659,(R Z5718 u106 106),Z1659,Z1659⟩,⟨Z2806,Z6568,Z2806,Z2806⟩,⟨Z3615,Z7106,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z731 15),Z4912,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2001 u40 40),(R Z5962 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2992,Z6708,Z2992,Z2992⟩,⟨Z3810,(R (R Z7255 u82 82) u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4176 u112 112),Z7568,(R u36 Z150 36)⟩,⟨Z1037,(R (R (R (R Z5228 u26 26) u84 84) u90 90) u106 106),Z1037,Z1037⟩,⟨Z2347,(R Z6135 u99 99),Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R Z6846 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4468,(R Z7744 u46 46),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1413,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1413,Z1413⟩,⟨(R u49 Z2596 49),(R Z6320 u85 85),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3417,(R Z6998 u70 70),Z3417,Z3417⟩⟩,⟨⟨Z602,Z4757,(R (R Z7851 u46 46) u118 118),Z602⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5748 u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u127 Z2852 127),(R Z6598 u99 99),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3654,(R (R Z7141 u46 46) u99 99),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4977 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2083,Z6000,Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R Z6730 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3854,(R (R (R Z7285 u44 44) u82 82) u118 118),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R Z7339 u46 46),(R u65 Z22 65)⟩,⟨(R u79 Z790 79),(R Z5053 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2145,(R Z6030 u70 70),Z2145,Z2145⟩,⟨Z3108,(R Z6756 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4314 u26 26) u90 90),(R Z7627 u46 46),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5279 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6196 u82 82),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3258 127),(R (R Z6876 u44 44) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z459,Z4597,(R (R Z7782 u44 44) u99 99),Z459⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2669,(R Z6474 u44 44),Z2669,Z2669⟩,⟨Z3493,(R Z7035 u70 70),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4821 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1894,(R Z5833 u112 112),Z1894,Z1894⟩,⟨(R u49 Z2920 49),Z6662,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3718,(R Z7176 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4024 u106 106),Z7376,(R u1 Z39 1)⟩,⟨Z922,(R (R Z5112 u26 26) u90 90),Z922,Z922⟩,⟨Z2238,(R (R Z6066 u70 70) u99 99),Z2238,Z2238⟩,⟨Z3124,Z6778,Z3124,Z3124⟩⟩,⟨⟨Z300,(R (R Z4374 u26 26) u90 90),(R Z7657 u99 99),Z300⟩,⟨Z1344,(R (R Z5418 u26 26) u90 90),Z1344,Z1344⟩,⟨(R u113 Z2530 113),(R (R Z6227 u82 82) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4651 u106 106),Z7805,(R (R Z511 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5601 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2743 113),(R Z6551 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,Z7062,Z3572,Z3572⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4870,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1924,Z5872,Z1924,Z1924⟩,⟨Z2961,(R Z6692 u46 46),Z2961,Z2961⟩,⟨Z3763,(R Z7232 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4108 u112 112),(R (R Z7429 u44 44) u85 85),(R u1 Z101 1)⟩,⟨Z973,(R Z5187 u112 112),Z973,Z973⟩,⟨Z2328,(R Z6099 u70 70),Z2328,Z2328⟩,⟨(R (R Z3200 u30 30) u46 46),Z6821,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨Z349,(R (R Z4411 u26 26) u90 90),(R Z7684 u46 46),Z349⟩,⟨Z1390,Z5482,Z1390,Z1390⟩,⟨(R u49 Z2546 49),Z6284,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R (R Z6943 u70 70) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z573,(R Z4714 u112 112),(R Z7839 u46 46),Z573⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5722,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6579 u99 99),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3619,Z7112,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z737 15),(R Z4924 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z2013 104),Z5968,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6715 u70 70),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3823,(R (R (R Z7261 u46 46) u82 82) u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z4198 u26 26) u84 84) u90 90),Z7589,(R u36 Z160 36)⟩,⟨Z1129,(R (R (R Z5232 u26 26) u84 84) u90 90),Z1129,Z1129⟩,⟨Z2394,(R Z6150 u44 44),Z2394,Z2394⟩,⟨(R u63 Z3237 63),(R (R Z6851 u44 44) u99 99),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4500 u112 112),(R Z7755 u46 46),(R u1 Z411 1)⟩,⟨Z1427,(R (R Z5521 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u113 Z2621 113),(R Z6340 u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,(R (R (R Z7005 u46 46) u70 70) u99 99),Z3434,Z3434⟩⟩,⟨⟨Z606,(R Z4769 u84 84),Z606,Z606⟩,⟨(R u36 Z1774 36),(R Z5796 u106 106),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2870,Z6608,Z2870,Z2870⟩,⟨Z3666,Z7149,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z755 79),(R Z5005 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2089,(R Z6010 u44 44),Z2089,Z2089⟩,⟨(R u127 Z3062 127),Z6735,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3862,(R (R Z7290 u82 82) u118 118),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R Z7353 u99 99),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5062 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z6035 u70 70) u82 82),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3112,(R Z6761 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z249,Z4324,(R Z7643 u99 99),Z249⟩,⟨Z1247,(R Z5284 u84 84),Z1247,Z1247⟩,⟨(R u49 Z2509 49),(R Z6203 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R Z6880 u46 46),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z477,(R Z4606 u112 112),(R Z7786 u99 99),Z477⟩,⟨(R u94 Z1536 94),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2695 u84 84),Z6482,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3500,(R Z7041 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4825 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1901,(R Z5840 u106 106),Z1901,Z1901⟩,⟨(R u49 Z2929 49),(R (R Z6674 u44 44) u46 46),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3724,(R (R Z7184 u46 46) u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4036 u112 112),(R Z7389 u44 44),(R u1 Z43 1)⟩,⟨Z934,Z5125,Z934,Z934⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z6078 u70 70),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3140 63),(R Z6785 u85 85),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4379 u26 26) u90 90),(R Z7663 u46 46),(R u15 Z309 15)⟩,⟨Z1367,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1367,Z1367⟩,⟨(R u113 Z2534 113),(R Z6234 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R (R Z6909 u70 70) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z531 15),(R Z4663 u106 106),(R Z7811 u44 44),(R u15 Z531 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5628 u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2764,Z6558,Z2764,Z2764⟩,⟨Z3582,Z7067,Z3582,Z3582⟩⟩,⟨⟨(R u94 Z709 94),(R Z4886 u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1943,(R Z5938 u46 46),Z1943,Z1943⟩,⟨Z2977,(R Z6698 u46 46),Z2977,Z2977⟩,⟨Z3769,(R (R Z7236 u82 82) u118 118),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4134 u26 26) u90 90),(R Z7450 u85 85),(R u65 Z116 65)⟩,⟨Z980,(R Z5213 u84 84),Z980,Z980⟩,⟨Z2338,Z6106,Z2338,Z2338⟩,⟨Z3209,Z6826,Z3209,Z3209⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4420 u26 26) u90 90),(R Z7733 u99 99),(R (R Z376 u24 24) u40 40)⟩,⟨Z1399,(R Z5491 u106 106),Z1399,Z1399⟩,⟨(R u49 Z2550 49),Z6291,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,(R Z6974 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R Z588 u44 44),Z4728,(R (R Z7843 u44 44) u46 46),(R Z588 u44 44)⟩,⟨Z1712,Z5726,Z1712,Z1712⟩,⟨(R u127 Z2834 127),(R (R Z6586 u46 46) u99 99),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3637,(R Z7116 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4933 u84 84) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2066 104),Z5984,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3023 63),(R Z6721 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3830,(R (R Z7268 u46 46) u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z178,(R Z4208 u84 84),Z7594,Z178⟩,⟨(R u88 Z1161 88),(R Z5238 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2398 u112 112),(R Z6156 u46 46),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3242 63),(R Z6855 u99 99),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4518,(R (R Z7761 u44 44) u118 118),(R u1 Z424 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5533 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2635 113),Z6419,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,(R (R Z7012 u46 46) u70 70),Z3454,Z3454⟩⟩,⟨⟨Z610,(R Z4775 u84 84),Z610,Z610⟩,⟨(R u36 Z1822 36),Z5802,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6616 u46 46),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3680,Z7160,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z761 15),Z5026,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2105,(R Z6015 u46 46),Z2105,Z2105⟩,⟨Z3086,Z6740,Z3086,Z3086⟩,⟨Z3868,(R Z7295 u85 85),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3877,Z7322,(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R Z5036 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2128,(R Z6022 u118 118),Z2128,Z2128⟩,⟨(R Z3097 u44 44),(R Z6746 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4232 u84 84),(R Z7604 u99 99),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5260 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6163 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6869 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4540 u112 112),(R Z7766 u118 118),(R u65 Z441 65)⟩,⟨Z1447,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1447,Z1447⟩,⟨(R u36 Z2655 36),Z6454,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3462,(R (R (R Z7027 u44 44) u46 46) u70 70),Z3462,Z3462⟩⟩,⟨⟨Z615,Z4800,Z615,Z615⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z5812 u112 112),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6624 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3697,(R Z7167 u46 46),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3995 u26 26) u90 90),Z7361,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5088 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2211 u44 44),(R Z6050 u70 70),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3117,Z6769,Z3117,Z3117⟩⟩,⟨⟨Z262,(R Z4356 u112 112),Z7649,Z262⟩,⟨(R Z1282 u90 90),(R (R Z5297 u84 84) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2518 49),(R (R Z6218 u46 46) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z6885 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z486,(R Z4624 u106 106),(R (R Z7791 u46 46) u99 99),Z486⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2700,(R Z6535 u99 99),Z2700,Z2700⟩,⟨Z3539,(R (R Z7049 u46 46) u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z660 79),Z4850,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1912,(R Z5853 u112 112),Z1912,Z1912⟩,⟨(R u113 Z2946 113),(R Z6680 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3741,(R (R (R Z7193 u82 82) u85 85) u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4066 u26 26) u90 90),Z7396,(R u65 Z70 65)⟩,⟨Z960,(R Z5161 u112 112),Z960,Z960⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R Z6087 u46 46) u70 70),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3162 127),Z6810,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4394 u26 26) u90 90) u106 106),Z7677,(R u79 Z334 79)⟩,⟨Z1376,Z5435,Z1376,Z1376⟩,⟨(R u113 Z2539 113),Z6255,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,(R Z6919 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z550 79),Z4684,(R Z7817 u118 118),(R u79 Z550 79)⟩,⟨(R u94 Z1645 94),(R Z5648 u112 112),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2777 u22 22),(R Z6564 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3596,(R Z7098 u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z727 15),(R Z4900 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1961 104),(R Z5956 u70 70),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2989 u26 26),(R Z6704 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3794,(R (R Z7252 u44 44) u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z147,(R Z4164 u106 106),(R (R Z7466 u85 85) u118 118),Z147⟩,⟨(R Z991 u24 24),(R (R (R Z5224 u26 26) u84 84) u90 90),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2343,Z6132,Z2343,Z2343⟩,⟨(R u94 Z3219 94),(R Z6843 u44 44),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4452,(R (R Z7739 u99 99) u118 118),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1404,(R (R Z5510 u26 26) u90 90),Z1404,Z1404⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6314 u85 85) u99 99),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3397,(R (R Z6992 u70 70) u99 99),Z3397,Z3397⟩⟩,⟨⟨Z599,(R Z4744 u106 106),(R (R Z7848 u44 44) u118 118),Z599⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5739 u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u127 Z2847 127),(R (R Z6595 u99 99) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3645,Z7136,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4970 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z5996 u99 99),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u127 Z3045 127),(R (R Z6727 u46 46) u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3847,(R Z7282 u82 82),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,Z7333,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z5044,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2134 u106 106),Z6026,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3105,(R Z6752 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z200 1),(R Z4248 u84 84),Z7620,(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),(R Z5265 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6186 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),Z6873,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4592,(R (R Z7772 u46 46) u99 99),(R u65 Z450 65)⟩,⟨(R u94 Z1480 94),(R (R (R Z5552 u26 26) u90 90) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2665,(R Z6459 u99 99),Z2665,Z2665⟩,⟨Z3488,(R (R Z7031 u46 46) u70 70),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4815 u26 26) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1886,(R (R Z5819 u106 106) u112 112),Z1886,Z1886⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6658 u46 46),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3706,(R Z7172 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4008,(R (R Z7368 u99 99) u118 118),(R u1 Z36 1)⟩,⟨(R Z888 u26 26),(R (R Z5104 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2219,(R Z6062 u70 70),Z2219,Z2219⟩,⟨Z3121,(R Z6775 u46 46),Z3121,Z3121⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4370 u26 26) u90 90),(R Z7654 u99 99),(R Z271 u22 22)⟩,⟨Z1287,(R (R Z5308 u84 84) u112 112),Z1287,Z1287⟩,⟨(R u113 Z2527 113),(R Z6223 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R (R Z6897 u46 46) u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4636 u112 112),(R Z7795 u99 99),(R (R Z508 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5585 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),Z6546,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3559,(R Z7053 u85 85),Z3559,Z3559⟩⟩,⟨⟨Z682,(R Z4855 u112 112),Z682,Z682⟩,⟨Z1920,(R Z5864 u112 112),Z1920,Z1920⟩,⟨(R u113 Z2955 113),(R Z6686 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3760,(R Z7226 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4098,(R Z7422 u85 85),(R u1 Z90 1)⟩,⟨(R Z967 u84 84),(R Z5175 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2319 u46 46),(R Z6092 u70 70),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3177,Z6817,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4406 u26 26) u90 90) u112 112),(R Z7681 u44 44),(R u79 Z343 79)⟩,⟨Z1387,Z5458,Z1387,Z1387⟩,⟨(R u49 Z2543 49),(R Z6276 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R Z6929 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z557 79),Z4700,(R Z7836 u44 44),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5719,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2808 63),(R Z6571 u99 99),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3616,Z7108,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z732 15),(R Z4914 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2002 u40 40),(R Z5963 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3002,(R Z6711 u118 118),Z3002,Z3002⟩,⟨Z3813,(R Z7256 u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4180,(R Z7573 u44 44),(R u36 Z154 36)⟩,⟨Z1038,(R (R (R Z5229 u26 26) u84 84) u90 90),Z1038,Z1038⟩,⟨Z2382,(R Z6136 u99 99),Z2382,Z2382⟩,⟨(R u63 Z3233 63),Z6847,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4480,Z7745,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1414,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1414,Z1414⟩,⟨(R u49 Z2597 49),(R (R Z6330 u44 44) u85 85),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R Z7000 u70 70),Z3418,Z3418⟩⟩,⟨⟨Z603,Z4759,(R Z7852 u118 118),Z603⟩,⟨(R Z1763 u106 106),Z5750,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2855,(R Z6599 u99 99),Z2855,Z2855⟩,⟨Z3656,(R Z7142 u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z752 79),Z4980,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2084,Z6006,Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R Z6731 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3858,(R (R Z7286 u44 44) u82 82),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,Z7340,(R u65 Z23 65)⟩,⟨(R u79 Z792 79),(R Z5058 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2146,(R Z6031 u70 70),Z2146,Z2146⟩,⟨Z3109,(R Z6758 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4315 u26 26) u90 90),(R Z7629 u46 46),(R u65 Z233 65)⟩,⟨(R u88 Z1228 88),(R (R Z5281 u84 84) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z6198 u82 82) u99 99),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3259 127),(R Z6877 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z463,Z4600,(R (R Z7783 u46 46) u99 99),Z463⟩,⟨(R u94 Z1530 94),(R (R Z5563 u26 26) u90 90),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2678,(R Z6476 u44 44),Z2678,Z2678⟩,⟨Z3495,(R (R Z7036 u70 70) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4822 u26 26) u90 90) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1896,(R Z5834 u112 112),Z1896,Z1896⟩,⟨(R u49 Z2921 49),Z6663,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3719,(R Z7178 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4028,Z7385,(R u1 Z40 1)⟩,⟨Z923,(R (R Z5113 u26 26) u90 90),Z923,Z923⟩,⟨(R Z2240 u99 99),(R (R Z6067 u70 70) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u63 Z3126 63),(R Z6781 u85 85),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4376 u26 26) u90 90),(R (R Z7658 u99 99) u118 118),(R u15 Z302 15)⟩,⟨Z1345,(R (R Z5419 u26 26) u90 90),Z1345,Z1345⟩,⟨(R u113 Z2531 113),(R (R Z6228 u82 82) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z512,(R Z4652 u106 106),(R (R Z7808 u44 44) u46 46),Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5604 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6552 u44 44),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3575,(R Z7063 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u94 Z703 94),(R Z4872 u112 112),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1930,(R Z5879 u70 70),Z1930,Z1930⟩,⟨Z2965,(R (R Z6694 u46 46) u118 118),Z2965,Z2965⟩,⟨Z3764,(R (R Z7233 u44 44) u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4112,(R Z7431 u85 85),(R u1 Z103 1)⟩,⟨Z974,(R Z5189 u112 112),Z974,Z974⟩,⟨Z2329,(R Z6102 u82 82),Z2329,Z2329⟩,⟨(R (R Z3201 u30 30) u46 46),Z6823,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨Z353,(R (R Z4417 u26 26) u90 90),(R Z7685 u118 118),Z353⟩,⟨Z1392,Z5483,Z1392,Z1392⟩,⟨(R u49 Z2547 49),(R Z6286 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3373,(R Z6970 u70 70),Z3373,Z3373⟩⟩,⟨⟨Z576,(R Z4716 u112 112),(R Z7840 u118 118),Z576⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5723,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2821 63),(R Z6580 u99 99),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3620,(R Z7113 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z739 15),(R Z4926 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2029 u99 99),(R Z5970 u85 85),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6716 u70 70) u85 85),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3826,(R (R Z7262 u82 82) u99 99),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z4199 u26 26) u84 84) u90 90),Z7591,(R u36 Z161 36)⟩,⟨Z1141,(R (R (R Z5233 u26 26) u84 84) u90 90),Z1141,Z1141⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6151 u44 44),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),(R (R Z6852 u46 46) u99 99),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4504,Z7756,(R u1 Z414 1)⟩,⟨Z1430,(R (R (R Z5525 u26 26) u90 90) u106 106),Z1430,Z1430⟩,⟨(R u113 Z2622 113),Z6410,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3436,(R (R Z7006 u70 70) u99 99),Z3436,Z3436⟩⟩,⟨⟨Z607,(R (R (R Z4770 u26 26) u84 84) u90 90),Z607,Z607⟩,⟨Z1783,(R Z5797 u106 106),Z1783,Z1783⟩,⟨(R Z2880 u40 40),(R Z6611 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3668,Z7151,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z757 79),Z5006,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2090,(R Z6011 u44 44),Z2090,Z2090⟩,⟨(R u127 Z3063 127),Z6736,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3863,(R Z7291 u82 82),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3976,Z7354,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5064 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z6036 u70 70) u82 82),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3113,(R (R Z6762 u82 82) u118 118),Z3113,Z3113⟩⟩,⟨⟨Z251,Z4336,Z7644,Z251⟩,⟨Z1254,(R (R Z5288 u84 84) u112 112),Z1254,Z1254⟩,⟨(R u49 Z2510 49),(R Z6204 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z6881 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4608 u112 112),(R (R (R Z7787 u44 44) u46 46) u99 99),(R Z480 u26 26)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6483,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3510,(R Z7043 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z647 79),Z4827,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1905,(R (R Z5843 u106 106) u112 112),Z1905,Z1905⟩,⟨(R u49 Z2930 49),(R (R Z6675 u44 44) u46 46),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3733,(R Z7185 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4040,(R Z7391 u44 44),(R u1 Z44 1)⟩,⟨Z938,Z5139,Z938,Z938⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R Z6079 u70 70),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3151 127),(R (R Z6789 u46 46) u85 85),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4380 u26 26) u90 90),(R Z7665 u118 118),(R u15 Z314 15)⟩,⟨Z1369,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1369,Z1369⟩,⟨(R u113 Z2535 113),Z6242,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,(R (R (R Z6912 u44 44) u70 70) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z539 79),(R Z4664 u106 106),(R Z7812 u46 46),(R u79 Z539 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5636 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2767,Z6559,Z2767,Z2767⟩,⟨Z3585,(R Z7079 u85 85),Z3585,Z3585⟩⟩,⟨⟨Z710,(R Z4888 u106 106),Z710,Z710⟩,⟨(R (R Z1950 u40 40) u46 46),Z5942,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2979,(R Z6699 u46 46),Z2979,Z2979⟩,⟨Z3771,(R Z7237 u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4136 u26 26) u90 90),(R (R (R Z7457 u46 46) u85 85) u99 99),(R u65 Z117 65)⟩,⟨Z984,(R (R Z5215 u84 84) u106 106),Z984,Z984⟩,⟨Z2339,(R Z6112 u85 85),Z2339,Z2339⟩,⟨(R u94 Z3210 94),(R Z6827 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4424,(R Z7735 u99 99),(R (R Z377 u24 24) u40 40)⟩,⟨Z1400,(R Z5495 u112 112),Z1400,Z1400⟩,⟨(R u49 Z2551 49),(R Z6298 u85 85),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,(R (R Z6977 u44 44) u70 70),Z3392,Z3392⟩⟩,⟨⟨(R Z590 u44 44),(R Z4734 u84 84),(R (R (R Z7844 u44 44) u46 46) u118 118),(R Z590 u44 44)⟩,⟨(R u36 Z1723 36),(R Z5728 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u127 Z2837 127),(R (R Z6587 u46 46) u99 99),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3639,Z7117,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z744 79),Z4957,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2072 104),Z5990,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u63 Z3024 63),(R (R Z6722 u70 70) u99 99),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3831,(R Z7269 u82 82),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4212 u84 84),Z7596,(R Z188 u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z5240 u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2399 u106 106),Z6157,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3244 63),(R Z6858 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4522,(R Z7762 u44 44),(R u1 Z426 1)⟩,⟨(R Z1443 u90 90),(R (R Z5534 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2645 u99 99),(R Z6434 u46 46),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3455,(R Z7013 u70 70),Z3455,Z3455⟩⟩,⟨⟨Z611,(R (R Z4777 u84 84) u106 106),Z611,Z611⟩,⟨(R u36 Z1828 36),(R Z5803 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6618,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3682,(R (R Z7163 u44 44) u46 46),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z762 15),Z5027,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2107,(R Z6016 u46 46),Z2107,Z2107⟩,⟨(R Z3092 u44 44),Z6742,(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z3873,(R Z7299 u85 85),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28967 ok28967)
