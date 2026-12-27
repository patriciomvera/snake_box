import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s31745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 1044932977064558628) (lf 57349)) (node (lf 319523) (lf 6420223621556246741008) (lf 319523) (lf 319523)) (node (lf 129207314768011) (lf 8265096200508301541416) (lf 129207314768011) (lf 129207314768011)) (node (lf 1908841) (lf 990889780932476978) (lf 1908841) (lf 1908841))) (node (node (lf 756683911430455428) (lf 3482023) (lf 9002812842170206535722) (lf 756683911430455428)) (node (lf 7315267627) (lf 1008885488885170192) (lf 7315267627) (lf 7315267627)) (node (lf 101553901350691461298487368) (lf 7600959378354602573878) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129722499121) (lf 9127100424) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114908697059465) (lf 116559171977240) (lf 108863597101106) (lf 114908697059465)) (node (lf 101717107957927) (lf 116553870311448) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 109959485194312) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 765688905688498188) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 1008916278633300040) (lf 129757136912476) (lf 10537361555)) (node (lf 1026930679425286276) (lf 1116978477548535836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827031) (lf 74773166325768) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 9932505108) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3195211) (lf 13288128548) (lf 1335443)) (node (lf 8486322024707362447522) (lf 7600842263873569800208) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162629) (lf 92367299149864) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 1044943972181205062) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624369291) (lf 3441021) (lf 936846584397054000) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 85770228695064) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 50033618231379) (lf 954863184882860086) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 909801896485978120) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 954870333855924252) (lf 134152767569976) (lf 12013723795)) (node (lf 3825541145) (lf 1008923970718318616) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439179) (lf 117656066375756) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 101164465455116) (lf 8389615675) (lf 8389615675))) (node (node (lf 86322065875085) (lf 113262784905294) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 981870488995971100) (lf 127008023060679) (lf 127008023060679)) (node (lf 942115) (lf 882782499154460684) (lf 942115) (lf 942115)) (node (lf 3522833) (lf 108861583835156) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 1062970465587003428) (lf 13221568645)) (node (lf 26940786647049) (lf 7379535378184181071888) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858267791) (lf 7822320302841473335342) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 1099000918718709842) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771571798154) (lf 783715955024183312) (lf 1098986069003108400) (lf 85771571798154)) (node (lf 3288670225) (lf 95662612267032) (lf 3288670225) (lf 3288670225)) (node (lf 8929188018558074372242) (lf 8265069188806141919290) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566549) (lf 7674737322161552801800) (lf 8389566549) (lf 8389566549))) (node (node (lf 85771907383428) (lf 1008898686447255592) (lf 129755526299716) (lf 85771907383428)) (node (lf 12550758555) (lf 7822176177757792567324) (lf 12550758555) (lf 12550758555)) (node (lf 68725718605909) (lf 1008919574550937678) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025498824900700) (lf 8117504218126684389388) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 778273) (lf 123156241973344) (lf 778273) (lf 778273)) (node (lf 57729796874309) (lf 819747496258879528) (lf 57729796874309) (lf 57729796874309)) (node (lf 1597603) (lf 9932890132) (lf 1597603) (lf 1597603)) (node (lf 3490079) (lf 9003074038853966594068) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 107763280150566) (lf 13355901063)) (node (lf 127554691580040) (lf 1008885487811264528) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750412361) (lf 954858786031042606) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941732) (lf 630578717038575624) (lf 1941732) (lf 1941732))) (node (node (lf 13892706439) (lf 89619862257680) (lf 1062964968028782640) (lf 13892706439)) (node (lf 7852204083) (lf 900822184887795736) (lf 7852204083) (lf 7852204083)) (node (lf 121510330785989) (lf 109959484899400) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 8707529812508821061644) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759285257) (lf 95668451377198) (lf 8707854105766852788298) (lf 31337759285257)) (node (lf 614467) (lf 819740901605031964) (lf 614467) (lf 614467)) (node (lf 123709890977949) (lf 9150593984532266614870) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 945837291111481364) (lf 2056431) (lf 2056431))) (node (node (lf 1826959) (lf 954842291477086224) (lf 1826959) (lf 1826959)) (node (lf 936859236700815496) (lf 900812291967615016) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443613413) (lf 1062972118746890278) (lf 16443613413) (lf 16443613413)) (node (lf 3309873) (lf 1098971775351734308) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1044936275599491108) (lf 1106053)) (node (lf 335909) (lf 756683907336044560) (lf 335909) (lf 335909)) (node (lf 1053962173196812426) (lf 8265105207707556298792) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528037642281) (lf 909834883244310596) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900812294115631238) (lf 3375481) (lf 8560172049193664806954) (lf 900812294115631238)) (node (lf 3288637453) (lf 79173159616528) (lf 3288637453) (lf 3288637453)) (node (lf 101553901350691461164236816) (lf 9150485880549023481910) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 111225344864161882050265136) (lf 747672308155727880) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 720655664502898824) (lf 123158389325848) (lf 9002947954557074407474) (lf 720655664502898824)) (node (lf 100617327796375) (lf 136347495530520) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 1008919572671742028) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 828739301008605196) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627475) (lf 119859854393420) (lf 134156257230956) (lf 12550627475)) (node (lf 47834058006599) (lf 9150512887853136592924) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944728738600452128) (lf 945830694914506760) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293443) (lf 1098959680723877908) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3457359) (lf 990902974870536228) (lf 872488965)) (node (lf 1384489) (lf 783705507516235792) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 7822239238048180518958) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 13556768842) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42333143932939) (lf 3359103) (lf 1098976173398310960) (lf 42333143932939)) (node (lf 131403384971407) (lf 92364077334552) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222074355730) (lf 1008906379606097974) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 1044909887320358920) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 783718705078321192) (lf 8560181070686570725444) (lf 14161436819)) (node (lf 12416639145) (lf 119854284357656) (lf 12416639145) (lf 12416639145)) (node (lf 138003407855819) (lf 123152819290188) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 7674728317161321299980) (lf 16846315707) (lf 16846315707))) (node (node (lf 14832345243) (lf 116555749425187) (lf 14832345243) (lf 14832345243)) (node (lf 8486466157489772093634) (lf 1116978477548830748) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990885) (lf 14966423564) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 8560226080294565445652) (lf 3473689) (lf 3473689)))) (node (node (node (lf 882786900221427845) (lf 3539287) (lf 8707628905994274553894) (lf 882786900221427845)) (node (lf 57727112224777) (lf 837748703044780048) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717199) (lf 900815591307804718) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 15570108511) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 837759150552727568) (lf 1044943972181000240) (lf 3154255887)) (node (lf 11216124826914795094032) (lf 95665028186136) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51132995625029) (lf 8265105217603160948794) (lf 51132995625029) (lf 51132995625029)) (node (lf 136355885498596) (lf 8560226073697495678984) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 954848892909928580) (lf 1116985077504344104) (lf 8707908145663846449220) (lf 954848892909928580)) (node (lf 1126002723126591642) (lf 756690506821730332) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718605853) (lf 963886876006727764) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 120955675049996) (lf 1056863) (lf 1056863))) (node (node (lf 188431) (lf 136350381572208) (lf 188431) (lf 188431)) (node (lf 12101532530700077023240) (lf 9150404808059149271080) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7852597349) (lf 111057050353700) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 11140382756) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666230281) (lf 3178857) (lf 127554489745446) (lf 22541666230281)) (node (lf 3959808043) (lf 8265069165716397735952) (lf 3959808043) (lf 3959808043)) (node (lf 53331750412305) (lf 9150548926545760272430) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 666607514862911496) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175854089) (lf 1116971880478695440) (lf 15838576688) (lf 26939175854089)) (node (lf 3825508373) (lf 102262098051096) (lf 3825508373) (lf 3825508373)) (node (lf 117112149942421) (lf 8265096218100487585864) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 828739301008506892) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345598996) (lf 1008906383028650038) (lf 120960238452816) (lf 10330428900450345598996)) (node (lf 1663171) (lf 7822320292945868685340) (lf 1663171) (lf 1663171)) (node (lf 1008927827197329564) (lf 1008926170815397978) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153058960071049438) (lf 1062930883167944724) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 2214830097) (lf 79172353589264) (lf 2214830097) (lf 2214830097)) (node (lf 1044949476249731208) (lf 954855485617045544) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7047274567) (lf 14966669354) (lf 7047274567) (lf 7047274567)) (node (lf 3522869) (lf 108856349163556) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 936856480001851428) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 8264898028930557345808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 8265123222106065813544) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751456828358694338600) (lf 990899676537126980) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5033385995) (lf 3473785) (lf 8560226092389193351210) (lf 5033385995)) (node (lf 1351106279309082636) (lf 819740897712504856) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 123709085524113) (lf 100063074943030) (lf 123709085524113) (lf 123709085524113)) (node (lf 1990771) (lf 8707610875103090622472) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155217544) (lf 13087146008) (lf 134152364916786) (lf 936836693155217544)) (node (lf 1107986675685179542) (lf 113257214492696) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 999917328870719638) (lf 981901273039798348) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 9395634188) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618171440365453450) (lf 13087146060) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834057990151) (lf 9150539909450900865052) (lf 47834057990151) (lf 47834057990151)) (node (lf 1153045214564942032) (lf 990866691188293640) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227913) (lf 97866467393556) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 1062963868517138468) (lf 1409392645)) (node (lf 57727112241189) (lf 7379517363785671557136) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625468941) (lf 819750798014988334) (lf 59929625468941) (lf 59929625468941)) (node (lf 1925227) (lf 1062960569982378058) (lf 1925227) (lf 1925227))) (node (node (lf 5167521805) (lf 3539327) (lf 1062950674377408560) (lf 5167521805)) (node (lf 130853629149326) (lf 981877083783626776) (lf 130853629149326) (lf 130853629149326)) (node (lf 133605361361107) (lf 100063880544310) (lf 133605361361107) (lf 133605361361107)) (node (lf 9224480056519836713138) (lf 8707664918298619166728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704425491) (lf 878304193193394216) (lf 8117477227315245695044) (lf 5704425491)) (node (lf 136351858475176) (lf 123153624596504) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029675162) (lf 8322416716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1130536563082215610) (lf 8707745985290935238668) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10537312397) (lf 116561319788628) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489704943750) (lf 7379481348182792060968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990887) (lf 1062972117002059788) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 120956211920916) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 936839987327270950) (lf 4765048839)) (node (lf 57728185999369) (lf 8043681215233716191248) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297806) (lf 95665028431918) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194637) (lf 16375513183) (lf 7584194637) (lf 7584194637))) (node (node (lf 5301985295) (lf 107212048007184) (lf 990902974870536240) (lf 5301985295)) (node (lf 133603213631667) (lf 100060658843672) (lf 133603213631667) (lf 133603213631667)) (node (lf 46734814781461) (lf 1116994970223247418) (lf 46734814781461) (lf 46734814781461)) (node (lf 136355885383892) (lf 129751499767816) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 5838675991) (lf 92367298781224) (lf 120959567364166) (lf 5838675991)) (node (lf 516151) (lf 7822203199355556839452) (lf 516151) (lf 516151)) (node (lf 68725987057741) (lf 1008922872280514644) (lf 68725987057741) (lf 68725987057741)) (node (lf 974959) (lf 9003001976861882023948) (lf 974959) (lf 974959))) (node (node (lf 1319067) (lf 702640708586242064) (lf 1319067) (lf 1319067)) (node (lf 128107132035271) (lf 837761897184313384) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 1826852) (lf 7315693637) (lf 7315693637)) (node (lf 3440941) (lf 828755793682972708) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760605869319544422404) (lf 3342697) (lf 891806189405732906) (lf 79791760605869319544422404)) (node (lf 129205167055019) (lf 9150539902853831098384) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388905489) (lf 9150593962542034059310) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943791) (lf 747672307484622856) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398537) (lf 92369915805720) (lf 1098999263142838320) (lf 44533509398537)) (node (lf 1387172460663029796) (lf 954873077803057176) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 134705007206549) (lf 8265105225299742343240) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 936825693676011532) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1116999922186387510) (lf 8707854109065387671632) (lf 1269787)) (node (lf 97926681115943860034904130) (lf 9150485866255372320796) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123160135106716) (lf 119855089844314) (lf 123160135106716) (lf 123160135106716)) (node (lf 8658067553) (lf 8707610881700160389140) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830161) (lf 6420169578360718196752) (lf 6509830161) (lf 6509830161)) (node (lf 58829174300683) (lf 1116985074618302504) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577798375) (lf 114355585286192) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 127550328537124) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1044942872669356068) (lf 1597575)) (node (lf 127005338443943) (lf 6715398548333900709904) (lf 127005338443943) (lf 127005338443943)) (node (lf 59929625469003) (lf 1008898683024703528) (lf 59929625469003) (lf 59929625469003)) (node (lf 136904835915945) (lf 945864779774967878) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476770955) (lf 3244411) (lf 8707854088174666743850) (lf 11476770955)) (node (lf 1433647) (lf 954848888546885656) (lf 1433647) (lf 1433647)) (node (lf 123159329751184) (lf 927841586313281590) (lf 123159329751184) (lf 123159329751184)) (node (lf 8255332435) (lf 8560054936911655288840) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 7674728341350577111096) (lf 10134659219)) (node (lf 3825655833) (lf 1008922871206674456) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278219) (lf 116556554731596) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 1098955282677366796) (lf 2056315) (lf 2056315))) (node (node (lf 10478164982626875818004) (lf 1008919579315667022) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821732469624815622) (lf 963856089681149980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564843680) (lf 1099000913752653832) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408145) (lf 9002839851673342902292) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 14764703780) (lf 4630683653)) (node (lf 31338833174537) (lf 8264961079325340647440) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 837765195719196718) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960235) (lf 14966997074) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 756683904920084496) (lf 13153894448) (lf 86321394720901)) (node (lf 3288719377) (lf 92367298560024) (lf 3288719377) (lf 3288719377)) (node (lf 133605092909203) (lf 900822187572265018) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121131109) (lf 7305793433487435923464) (lf 8121131109) (lf 8121131109))) (node (node (lf 5704458261) (lf 927848736896958504) (lf 8707800059272789360708) (lf 5704458261)) (node (lf 11585104751532957843482) (lf 6420223628153316507676) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332555817045) (lf 8265105228598277226574) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227619436) (lf 111060070252556) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 8117288054694580748428) (lf 117660831416406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 783718701655769128) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 882786897200971796) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 8707854076080038838292) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 1062940778772693030) (lf 13355786375)) (node (lf 128104447402121) (lf 900799098633388048) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523156041) (lf 8265069182209072152622) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906717924) (lf 1099000919389798492) (lf 15906717924) (lf 15906717924))) (node (node (lf 13892722831) (lf 963877532305375248) (lf 990906273405468720) (lf 13892722831)) (node (lf 1089971177395601554) (lf 1008906378532012056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045589) (lf 981894675969966152) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896951) (lf 666609713080860684) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 963865988708352046) (lf 9003074066341757288518) (lf 12282159239)) (node (lf 2105505) (lf 7379517370382741323804) (lf 2105505) (lf 2105505)) (node (lf 68725718556701) (lf 116556554960980) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 81367081975828) (lf 2105591) (lf 2105591))) (node (node (lf 1269911) (lf 837748699420622864) (lf 1269911) (lf 1269911)) (node (lf 114912455598217) (lf 7600959370658021179432) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 828753597277077542) (lf 6778560549) (lf 6778560549)) (node (lf 3440943) (lf 11408850980) (lf 3440943) (lf 3440943)))) (node (node (node (lf 92918464454789) (lf 3375473) (lf 1062942977795948586) (lf 92918464454789)) (node (lf 1053944578863022218) (lf 9150548910053085855760) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192777) (lf 1116988373421981742) (lf 62128917192777) (lf 62128917192777)) (node (lf 1076488969238724782) (lf 828737101985251336) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 82209907429036952849072136) (lf 107214597963800) (lf 101167015591986) (lf 82209907429036952849072136)) (node (lf 93694038668630720082395158) (lf 109958679560216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 1008916275210747976) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445950943288) (lf 1062926485121433612) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959644179) (lf 102265521045562) (lf 134154512400466) (lf 3959644179)) (node (lf 125908377215173) (lf 963856087936237596) (lf 125908377215173) (lf 125908377215173)) (node (lf 778327) (lf 136347764326512) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 882786895388868628) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319057) (lf 8043483056850111528976) (lf 1319057) (lf 1319057)) (node (lf 99740291179273090748661770) (lf 927833889731887144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 129749620613168) (lf 16040911015) (lf 16040911015)) (node (lf 3440955) (lf 882803388063301668) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 1062947375842476068) (lf 90117)) (node (lf 1368227) (lf 6715371526736136437776) (lf 1368227) (lf 1368227)) (node (lf 1053962173398212802) (lf 954855487496159272) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642341) (lf 882806688410271800) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 900799099506311300) (lf 3506545) (lf 101166478721066) (lf 900799099506311300)) (node (lf 2885984269) (lf 9150593946049359642640) (lf 2885984269) (lf 2885984269)) (node (lf 101553310987325458780586000) (lf 7822320307239519846454) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 1044909887320260616) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88520417976457) (lf 116553870237720) (lf 8707755013380910923826) (lf 88520417976457)) (node (lf 101717107957911) (lf 119852807847960) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672278) (lf 1117002667073142856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554745) (lf 6789167508031340363788) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361547) (lf 109964250021960) (lf 134155183489116) (lf 10537361547)) (node (lf 8412670170696942895236) (lf 85770229088284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827023) (lf 74771018940424) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 990873288056373268) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3244363) (lf 1044943972181000228) (lf 1597587)) (node (lf 8486285992611741450374) (lf 7822203192758487072784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 1116985074887098408) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 1062958370959122502) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624500363) (lf 3473789) (lf 11945787440) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 783718697226534936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 63227757764691) (lf 8265105215404137693238) (lf 63227757764691) (lf 63227757764691)) (node (lf 16443662547) (lf 936823494652854280) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 1008913529384468508) (lf 9003056044246666379320) (lf 14161207443)) (node (lf 8120639529) (lf 117655261069336) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439131) (lf 1008926169741606988) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 8707691942095406694412) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361557) (lf 963886881576763476) (lf 10537361557) (lf 10537361557)) (node (lf 118210990497927) (lf 1008892085954936860) (lf 118210990497927) (lf 118210990497927)) (node (lf 106994141370981130044981282) (lf 909804096918732812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375385) (lf 8707754996888236507156) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 1062977062656868388) (lf 10000375941)) (node (lf 57727649128485) (lf 837748700628860944) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 8265042160611307880494) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 14764728412) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771370446980) (lf 878297594512916496) (lf 945864778902454320) (lf 85771370446980)) (node (lf 7583703081) (lf 927837185984806936) (lf 7583703081) (lf 7583703081)) (node (lf 8929206032956583854226) (lf 8265096210403906191418) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320661) (lf 108860778528776) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954848892909928580) (lf 1008913530189774888) (lf 134153572876356) (lf 954848892909928580)) (node (lf 16845856939) (lf 7895963154052764991516) (lf 16845856939) (lf 16845856939)) (node (lf 51133398294557) (lf 1117005965339525198) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 8560226075896518934540) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 123158389456992) (lf 221207) (lf 221207)) (node (lf 44535120437257) (lf 7896026211044618059816) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 14966489108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 91262686642212) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 8707745999584586399782) (lf 13356032135)) (node (lf 1044936279962468488) (lf 79172354015248) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843434569) (lf 9150539919346505515054) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 8117197971152999383048) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 107212048302096) (lf 1098993765584617520) (lf 13892968591)) (node (lf 3422855189) (lf 102259682131992) (lf 3422855189) (lf 3422855189)) (node (lf 134705007206611) (lf 7822347338732888768584) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 747674506507878412) (lf 16712130775) (lf 16712130775))) (node (node (lf 31338296188937) (lf 927841589735833654) (lf 9003056054142271029322) (lf 31338296188937)) (node (lf 680003) (lf 9150404801462079504412) (lf 680003) (lf 680003)) (node (lf 121510733455517) (lf 1008923972597448790) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056415) (lf 9932406804) (lf 2056415) (lf 2056415))) (node (node (lf 999887088542466190) (lf 963849490866044944) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8560226109437932765320) (lf 9150485872852442087464) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 882798991828877354) (lf 15906676933) (lf 15906676933)) (node (lf 3326257) (lf 97859890708516) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1062950674377408548) (lf 1138821)) (node (lf 303109) (lf 7600815242275805528080) (lf 303109) (lf 303109)) (node (lf 44535388921925) (lf 963862686750916648) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129453998121) (lf 945863680263340100) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900812294115631236) (lf 3408249) (lf 8707746001783609655338) (lf 900812294115631236)) (node (lf 7315267621) (lf 1116971880747565072) (lf 7315267621) (lf 7315267621)) (node (lf 123709085573321) (lf 900819989354315830) (lf 123709085573321) (lf 123709085573321)) (node (lf 111225898279995991998988336) (lf 6567788562548890320904) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7674566190327676371080) (lf 7516479512) (lf 120958225186866) (lf 7674566190327676371080)) (node (lf 828762948696850582) (lf 8322121752) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 135804116164759) (lf 113257214492748) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641238713) (lf 882782497342357516) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111123) (lf 123156241842252) (lf 9003056064037875679324) (lf 14698111123)) (node (lf 56630151028807) (lf 8043735265026314502172) (lf 56630151028807) (lf 56630151028807)) (node (lf 12987084341976450695200) (lf 1004418174752014344) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 7231925398996240449556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 1062960569982205988) (lf 1409359877)) (node (lf 26940786663461) (lf 9150368766067990708240) (lf 26940786663461) (lf 26940786663461)) (node (lf 59929625468997) (lf 8264961095818015064110) (lf 59929625468997) (lf 59929625468997)) (node (lf 9150634525732254580904) (lf 14966931530) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1140957189) (lf 3383707) (lf 936849882931986480) (lf 1140957189)) (node (lf 131403384938639) (lf 927833887449874456) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953392339) (lf 9150593966940080570422) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 1062924286098276360) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 819747502097350696) (lf 8707755023276515573828) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1117012562409111576) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 1117015860944044108) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 107761535320076) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682645) (lf 116555749425219) (lf 121506840682645) (lf 121506840682645)) (node (lf 7896134315035445444742) (lf 85770229383196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876163) (lf 1044912086343999500) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 8707800032884510294036) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3490139) (lf 828753594659766310) (lf 1105927)) (node (lf 31339370061833) (lf 9150422809263519252496) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532684431) (lf 927837185985052718) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 15571083368) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 878304191582781456) (lf 1062958370958917680) (lf 5301739535)) (node (lf 1466419) (lf 1116988373152940056) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 9150548933142830039098) (lf 64327672045651) (lf 64327672045651)) (node (lf 136355885498580) (lf 8707800026287440527368) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 116558702747780) (lf 1116999921246863400) (lf 9003074065242245660740) (lf 116558702747780)) (node (lf 1532061) (lf 9150341751067296202780) (lf 1532061) (lf 1532061)) (node (lf 53332555767885) (lf 9150548947436481200212) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007735) (lf 129751768203276) (lf 1007735) (lf 1007735))) (node (node (lf 778263) (lf 136352529055856) (lf 778263) (lf 778263)) (node (lf 114912455614661) (lf 819747499480105000) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 115455096930340) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 1044926379994693668) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 129753513033766) (lf 40133852274697)) (node (lf 3959775243) (lf 927820695592353808) (lf 3959775243) (lf 3959775243)) (node (lf 62127843434513) (lf 8265123225404600696878) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 6567707497755597504520) (lf 7584210991) (lf 7584210991))) (node (node (lf 26939175837705) (lf 1116999919636250640) (lf 16375513136) (lf 26939175837705)) (node (lf 7852204069) (lf 1116994970222805016) (lf 7852204069) (lf 7852204069)) (node (lf 134704470319253) (lf 954873079682203720) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 882782497342259212) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428896601853558792) (lf 100066497790006) (lf 127557308317776) (lf 10330428896601853558792)) (node (lf 1728707) (lf 8043681221830785957916) (lf 1728707) (lf 1728707)) (node (lf 1008927827197329564) (lf 9150593986731289870426) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105473) (lf 1098959680723779604) (lf 2105473) (lf 2105473))) (node (node (lf 6509830173) (lf 1116971880478343184) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 981877083783921704) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 1062942977796333610) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 114354578391076) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 945863679390810148) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 756683909751963664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458688581) (lf 981877085260431400) (lf 51132458688581) (lf 51132458688581)) (node (lf 108807751488355205487591464) (lf 1044942872669577284) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5033517067) (lf 3506553) (lf 8707800044979138199594) (lf 5033517067)) (node (lf 1351139265060618276) (lf 900805692213133336) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 123159329751240) (lf 1116992771199696950) (lf 123159329751240) (lf 123159329751240)) (node (lf 7852679251) (lf 765686706665242632) (lf 7852679251) (lf 7852679251))) (node (node (lf 1812111379) (lf 136352529055768) (lf 8707854092572713254962) (lf 1812111379)) (node (lf 1107986125593821334) (lf 1117005965339246616) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553951382) (lf 1008922871206674508) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 990868890009862156) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1286173) (lf 136352529055820) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848834) (lf 954848891231698972) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1013431976714698912) (lf 1044909887320743944) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 8707664924895688933396) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3293521) (lf 1098992666072973348) (lf 2483134469)) (node (lf 31339370061863) (lf 819734302119346192) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535523139655) (lf 7379535394676855488558) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 14966980688) (lf 7315742795) (lf 7315742795))) (node (node (lf 42333143932933) (lf 89619861536784) (lf 1098979471933243440) (lf 42333143932933)) (node (lf 130853629116558) (lf 1008898681950502936) (lf 130853629116558) (lf 130853629116558)) (node (lf 120410819158163) (lf 1116992771468492854) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007157) (lf 9002812823478508863496) (lf 2007157) (lf 2007157))) (node (node (lf 1946361877) (lf 92369916100648) (lf 8707773037675025088580) (lf 1946361877)) (node (lf 67623924883483) (lf 136347495825432) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224371956933029609626) (lf 136347764326476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732019293) (lf 9002893890470824935436) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121506572181645) (lf 1008923975214694486) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646665) (lf 783718699239850024) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 81370236092436) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 127553281785876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 11140464678) (lf 9597689991)) (node (lf 89462576903014139050622984) (lf 8265042144118633463824) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8781650092566125265038) (lf 1116988373153185838) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501005) (lf 16376389748) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956875) (lf 927831143100301328) (lf 1062960569982206000) (lf 9731956875)) (node (lf 133603213598867) (lf 927841584031383576) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158293) (lf 102262903799866) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 134149546344456) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 107213659013160) (lf 127556637229126) (lf 5838921751)) (node (lf 516143) (lf 8264925057125391384604) (lf 516143) (lf 516143)) (node (lf 53332555702301) (lf 9150593983432754987092) (lf 53332555702301) (lf 53332555702301)) (node (lf 974943) (lf 8707908114877520871436) (lf 974943) (lf 974943))) (node (node (lf 1319063) (lf 756683904919994384) (lf 1319063) (lf 1319063)) (node (lf 114912455614601) (lf 9150422822457658785832) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 127550328922148) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 882798990016725028) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605869320014209028) (lf 3195245) (lf 936842186350526506) (lf 79791760605869320014209028)) (node (lf 837765199679471754) (lf 954842294161932304) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192781) (lf 1008901982364893230) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 765686706262540296) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907356971112272592904) (lf 107213658325016) (lf 1062977062656868400) (lf 82209907356971112272592904)) (node (lf 1387172460663029780) (lf 963880277192015896) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 134704470204565) (lf 8265123239698251857992) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440295481) (lf 9395535884) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1946378259) (lf 107214598537270) (lf 8707908152260916215888) (lf 1946378259)) (node (lf 97926681079912863791333380) (lf 900805695703154716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 1117015860944175200) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 93468420816916) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813393) (lf 6715317483540607893520) (lf 10805813393) (lf 10805813393)) (node (lf 58829979607051) (lf 92367298854952) (lf 58829979607051) (lf 58829979607051)) (node (lf 15638257863) (lf 778288) (lf 15638257863) (lf 15638257863)) (node (lf 3522871) (lf 129749620228132) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 1062957271447273508) (lf 1204363)) (node (lf 100617059360903) (lf 6862972500923845558288) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688525) (lf 9150593959243499175976) (lf 51132458688525) (lf 51132458688525)) (node (lf 128108608430249) (lf 13288333382) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624254603) (lf 3375485) (lf 8707908131370195288106) (lf 13624254603)) (node (lf 26941189349415) (lf 1008892084880637976) (lf 26941189349415) (lf 26941189349415)) (node (lf 1008921229322158224) (lf 8265096208204882935862) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8255332403) (lf 8707628889501600137224) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 900827138327379996) (lf 8707746009480191049784) (lf 10403094675)) (node (lf 8120639543) (lf 116555749425176) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 981902372551442508) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615731) (lf 8707664920497642422284) (lf 8389615731) (lf 8389615731))) (node (node (lf 10478164982626875817996) (lf 113260637323342) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 118211393167559) (lf 9150548916650155622428) (lf 118211393167559) (lf 118211393167559)) (node (lf 843877) (lf 666609717040283660) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 107762072190996) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 15570108452) (lf 4630814725)) (node (lf 57728185999399) (lf 819734304535265296) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858300615) (lf 9150422825756193669166) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846266603) (lf 1004423677276291154) (lf 16846266603) (lf 16846266603))) (node (node (lf 702640716170477700) (lf 756694357259911184) (lf 990899676335603760) (lf 702640716170477700)) (node (lf 7583703087) (lf 819750793317302296) (lf 7583703087) (lf 7583703087)) (node (lf 133605361344659) (lf 954865381221695546) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121131093) (lf 7674728314962298044424) (lf 8121131093) (lf 8121131093))) (node (node (lf 5704491029) (lf 954870334661230632) (lf 115461874925636) (lf 5704491029)) (node (lf 12550824107) (lf 7379454319987958022172) (lf 12550824107) (lf 12550824107)) (node (lf 53332555817037) (lf 8265123242996786741326) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020102025499227619420) (lf 8117477196528920117260) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270363) (lf 1008926174237950042) (lf 270363) (lf 270363)) (node (lf 57729796874311) (lf 9150368779262130241576) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 891794096455729172) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 9003001981259928535060) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 1098969576328527910) (lf 11208351879)) (node (lf 128105521160329) (lf 927820693310636048) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412365) (lf 7896161322331974303790) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906717924) (lf 1062977062656868447) (lf 15906717924) (lf 15906717924))) (node (node (lf 11745222795) (lf 981891930814890000) (lf 1044949469739221040) (lf 11745222795)) (node (lf 1089973376418857106) (lf 100063074762776) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 1008916274136842312) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 666609713886167052) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 1008901984982138926) (lf 8707800062571324244042) (lf 14429642887)) (node (lf 17181376672) (lf 819740899189112860) (lf 17181376672) (lf 17181376672)) (node (lf 68725718491165) (lf 1117009264142909524) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105583) (lf 882786895388770324) (lf 2105583) (lf 2105583))) (node (node (lf 1269903) (lf 900799095143333904) (lf 1269903) (lf 1269903)) (node (lf 128106595131529) (lf 7822320299542938452008) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 882796792805621798) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 990885382684229668) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110510650499205) (lf 3408241) (lf 1098971775351783466) (lf 110510650499205)) (node (lf 8633913991695749628042) (lf 8265123208911926280208) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750363153) (lf 837769593765707830) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913457) (lf 882780298319003656) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 82209907429036952849055752) (lf 102265520603160) (lf 8707691962986127622194) (lf 82209907429036952849055752)) (node (lf 93696104730989123407855654) (lf 1117002666804314136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098995421161226388) (lf 9150593976835685220424) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259515448) (lf 1098955282677268492) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3959644171) (lf 1116994973108994106) (lf 8560280157574954451026) (lf 3959644171)) (node (lf 117111478853765) (lf 981870486714155036) (lf 117111478853765) (lf 117111478853765)) (node (lf 778319) (lf 1826879) (lf 778319) (lf 778319)) (node (lf 2105593) (lf 909808493555744788) (lf 2105593) (lf 2105593))) (node (node (lf 15100813457) (lf 702640714223419408) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 9150512894450206359592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 129757338239024) (lf 16577781959) (lf 16577781959)) (node (lf 3473723) (lf 891810587452260388) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 936849882931986468) (lf 286725)) (node (lf 1400995) (lf 6862945479326081286160) (lf 1400995) (lf 1400995)) (node (lf 981897982089117834) (lf 9150539916047970631720) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500738633) (lf 909828286174543928) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7379454313395251101828) (lf 3539313) (lf 8707691958588081111082) (lf 7379454313395251101828)) (node (lf 7315218469) (lf 1008885489690476560) (lf 7315218469) (lf 7315218469)) (node (lf 101553901350691461298487312) (lf 8265042165009354391606) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 111225898279995991999184976) (lf 1062924286098178056) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114908697043081) (lf 116561319460888) (lf 9002902918560800620594) (lf 114908697043081)) (node (lf 101717107859607) (lf 123151745384472) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248573974) (lf 954876376337989708) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775456441) (lf 8707628891700623392780) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550643867) (lf 116561319460940) (lf 129757942218856) (lf 12550643867)) (node (lf 1026937276495052932) (lf 8265069172313467502620) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1843297) (lf 882780300131205128) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 1044916484390125588) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 1062958370958917668) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 8043564121643404345360) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625501773) (lf 7379517380278345973806) (lf 59929625501773) (lf 59929625501773)) (node (lf 1117020816129425608) (lf 1062972120894373958) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 1044932977064558640) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 819747494782369816) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222141603906) (lf 963870383332311094) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 9127198728) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 107212853608476) (lf 7674737355146901635140) (lf 12013756563)) (node (lf 8120639513) (lf 1117010363385823256) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139083) (lf 119854284357708) (lf 138003542139083) (lf 138003542139083)) (node (lf 114248065300118170422165562) (lf 9002839847275296391180) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10537361549) (lf 981901280086278228) (lf 10537361549) (lf 10537361549)) (node (lf 127008023109831) (lf 9150593952646429409308) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 945832893937762316) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 9002902902068126203924) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 1099005860212703268) (lf 13221601413)) (node (lf 31338833158153) (lf 7822257235954015617040) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717255) (lf 900815590502498350) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250187) (lf 14967079004) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771571798148) (lf 819744752043212816) (lf 13288128560) (lf 85771571798148)) (node (lf 7583703057) (lf 954858784151683096) (lf 7583703057) (lf 7583703057)) (node (lf 8929206034056095482002) (lf 954865383100809274) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205973) (lf 8560181037701221892104) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 116558702747794) (lf 92369916395560) (lf 8560280149878373056580) (lf 116558702747794)) (node (lf 16845856923) (lf 8043537106642709839900) (lf 16845856923) (lf 16845856923)) (node (lf 68725718605901) (lf 113258020077646) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056887) (lf 8707800028486463782924) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 1117015863829921888) (lf 221199) (lf 221199)) (node (lf 57729259970569) (lf 8264961092519480180776) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 1062930883168428052) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 828753594659684388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3228003) (lf 8707755006783841157158) (lf 1122313)) (node (lf 127555698237576) (lf 1116971880478769168) (lf 127555698237576) (lf 127555698237576)) (node (lf 44535523123217) (lf 954858786836348974) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584211051) (lf 8707493781512778776584) (lf 7584211051) (lf 7584211051))) (node (node (lf 7600842263877932630150) (lf 1116971880478433296) (lf 14764703792) (lf 7600842263877932630150)) (node (lf 7852154917) (lf 954865381221548056) (lf 7852154917) (lf 7852154917)) (node (lf 121510330785941) (lf 8265069196502723313736) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 765688905285795852) (lf 16712130743) (lf 16712130743))) (node (node (lf 84626873552489231146975240) (lf 954870335600754742) (lf 9003074068540780544074) (lf 84626873552489231146975240)) (node (lf 1614019) (lf 819740902410338332) (lf 1614019) (lf 1614019)) (node (lf 123709890928797) (lf 1117010363386036310) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023663) (lf 990873288056274964) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 981863889643962384) (lf 1318945) (lf 1318945)) (node (lf 1044945627757707400) (lf 900812292772921384) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547845) (lf 909820589593149482) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 101158828245028) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1098979471933243428) (lf 1204357)) (node (lf 1368103) (lf 7822176171160722800656) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 9150548923247225389096) (lf 51132727140427) (lf 51132727140427)) (node (lf 66527500509225) (lf 13154115652) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1138699) (lf 3424633) (lf 8707755008982864412714) (lf 1138699)) (node (lf 7315267597) (lf 756690501989793816) (lf 7315267597) (lf 7315267597)) (node (lf 114912858284177) (lf 954863182198439990) (lf 114912858284177) (lf 114912858284177)) (node (lf 111225898279995991730552880) (lf 91268592222216) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 936836693155233932) (lf 10939662360) (lf 127555295051826) (lf 936836693155233932)) (node (lf 1107986675685277862) (lf 954876376337989656) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135804116066455) (lf 113258019799116) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185273) (lf 909804095509233676) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627467) (lf 123158389325900) (lf 9003074078436385194076) (lf 12550627467)) (node (lf 43435608825863) (lf 8265096193911231774748) (lf 43435608825863) (lf 43435608825863)) (node (lf 106390194929471084095471648) (lf 9127583752) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178761) (lf 7305712375291212873748) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 13959299108) (lf 2483101701)) (node (lf 31338833174565) (lf 783705508321542160) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458639373) (lf 819750797209681966) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117020816129196200) (lf 990902975072010314) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1946296333) (lf 3408255) (lf 12348489776) (lf 1946296333)) (node (lf 96218677297294) (lf 954855485616750616) (lf 96218677297294) (lf 96218677297294)) (node (lf 133605092925651) (lf 1008906380411404342) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315699) (lf 1098953083654111240) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 878301994170105896) (lf 7674755369545411149892) (lf 1220629)) (node (lf 136901614297257) (lf 123152819290136) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675210) (lf 123153624596556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 8117450174931155845132) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805813389) (lf 116561319690324) (lf 10805813389) (lf 10805813389)) (node (lf 8486430125394151096454) (lf 1116978477817331740) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876131) (lf 1062926485121654796) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 9002947938064399990804) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3195229) (lf 891803990382477350) (lf 2617319431)) (node (lf 57728186064937) (lf 837748703850086416) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125297862) (lf 954858784151928878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 15838576735) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301723147) (lf 900827137522073616) (lf 936859778536783920) (lf 5301723147)) (node (lf 3959873587) (lf 95665833492504) (lf 3959873587) (lf 3959873587)) (node (lf 51132995624981) (lf 1008908578629353530) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004498644) (lf 120955406614536) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1237015) (lf 92367298560035) (lf 8117504250012521594950) (lf 1237015)) (node (lf 1523868) (lf 756690507627036700) (lf 1523868) (lf 1523868)) (node (lf 68725987057749) (lf 8265123246295321624660) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007727) (lf 134149814779916) (lf 1007727) (lf 1007727))) (node (node (lf 516111) (lf 13087244400) (lf 516111) (lf 516111)) (node (lf 128106595147973) (lf 7379535391378320605224) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 122609640030244) (lf 7047258149) (lf 7047258149)) (node (lf 3375405) (lf 1062940778772611108) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40134926082057) (lf 3228009) (lf 8707908129171172032550) (lf 40134926082057)) (node (lf 7181131819) (lf 9150512881256066826256) (lf 7181131819) (lf 7181131819)) (node (lf 53331750395977) (lf 9150566940944269787182) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449731119) (lf 8707529810309797806088) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361882121) (lf 107212048400400) (lf 1044956066809086000) (lf 44531361882121)) (node (lf 7852204053) (lf 109956263641112) (lf 7852204053) (lf 7852204053)) (node (lf 134705007206597) (lf 9150539933640156676168) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 891789696731217932) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345598984) (lf 107214598438966) (lf 129756331606096) (lf 10330428900450345598984)) (node (lf 1613893) (lf 8265042150715703230492) (lf 1613893) (lf 1613893)) (node (lf 123160135155868) (lf 1008926171620704346) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067577) (lf 747678905225494548) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214797329) (lf 79173158895632) (lf 2214797329) (lf 2214797329)) (node (lf 50033081294923) (lf 1008898681950797864) (lf 50033081294923) (lf 50033081294923)) (node (lf 6912794663) (lf 1098971775352168490) (lf 6912794663) (lf 6912794663)) (node (lf 3408183) (lf 393252) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 13153894436) (lf 1204359)) (node (lf 100617059377319) (lf 9150341744470226436112) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710789) (lf 9150566937645734903848) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205353373736) (lf 1062957271447494724) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9597722763) (lf 3187075) (lf 129753781469226) (lf 9597722763)) (node (lf 1351139264657915916) (lf 85767007469592) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1008921229322158224) (lf 100063880249398) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986896979) (lf 7231889363602151653384) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570207763) (lf 13087244312) (lf 8707908135768241799218) (lf 5570207763)) (node (lf 1515577) (lf 963886874261880856) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 116555749425228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 1044912086343614476) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10477894764999764770828) (lf 13087244364) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98530627489893313900199942) (lf 8043744272225569259548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564941984) (lf 1062924286098661384) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 101165002326036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 14093533220) (lf 4630618117)) (node (lf 26940786663433) (lf 7600878292670588829712) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028331806795) (lf 7822257252446690033710) (lf 61028331806795) (lf 61028331806795)) (node (lf 8255266891) (lf 1062972121565462608) (lf 8255266891) (lf 8255266891))) (node (node (lf 5167620109) (lf 107212047581200) (lf 909834881834975280) (lf 5167620109)) (node (lf 1071952929991475342) (lf 92366493253656) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 133605361377491) (lf 7822320309438543102010) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 101164197019656) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 107213658619944) (lf 8117504248913009967172) (lf 46731190542357)) (node (lf 11585104751532957909034) (lf 8322416664) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956382669815962) (lf 8265096221399022469198) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 8707754992490189996044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832345237) (lf 1008923977362178134) (lf 14832345237) (lf 14832345237)) (node (lf 44535120453701) (lf 7822203205952626606120) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 81370236190740) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 129752305074196) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 990883183661023270) (lf 10134560903)) (node (lf 101716168335497) (lf 900799097828081680) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092016033906830) (lf 95665833738286) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630988) (lf 1044956066809110620) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956871) (lf 927848735286345744) (lf 1098989367538040880) (lf 9731956871)) (node (lf 837769598262853778) (lf 954863182198259736) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045637) (lf 927851479636213832) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 8707908112678497615880) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 819750800632234030) (lf 129755660517446) (lf 12282159251)) (node (lf 1515681) (lf 783712104586002460) (lf 1515681) (lf 1515681)) (node (lf 68725987057693) (lf 1008922873085821012) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 9003074034455920082956) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319055) (lf 783705503086870544) (lf 1319055) (lf 1319055)) (node (lf 128106595147913) (lf 837761897989619752) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 129749620613156) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 891806189405683748) (lf 3359023) (lf 3359023)))) (node (node (node (lf 92918464454791) (lf 3244397) (lf 11408900138) (lf 92918464454791)) (node (lf 1053944579064422562) (lf 8265105194513416765456) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750395921) (lf 1116988373153480750) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911023) (lf 74770012209160) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429028706310520840) (lf 95668450738200) (lf 1099005860212703280) (lf 82209907429028706310520840)) (node (lf 1387172460662915092) (lf 981894675969933336) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1098999269653364932) (lf 981894677446475848) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528306077753) (lf 990868890009763852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 954870335869190202) (lf 127557442535506) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 927827290380402716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794719) (lf 123153624727648) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 8707628896098669903892) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319069) (lf 7600761199080276983824) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385855918146) (lf 7822347321140702724136) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638257831) (lf 1826864) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 134148203610148) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 1098986069003108388) (lf 1335435)) (node (lf 127005875364007) (lf 7379481334988652527632) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 1008898683830009896) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835899593) (lf 14966898758) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3391869) (lf 9003074050948594499626) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 85769423388696) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123159329702032) (lf 954863184077553718) (lf 123159329702032) (lf 123159329702032)) (node (lf 7718199347) (lf 801715503818473480) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 107212853313564) (lf 8707800052675719594040) (lf 12013707411)) (node (lf 31339772715033) (lf 1117009263874179096) (lf 31339772715033) (lf 31339772715033)) (node (lf 67626072629275) (lf 1008923970718318668) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615723) (lf 7231952416195958210572) (lf 8389615723) (lf 8389615723))) (node (node (lf 10478164980977407000588) (lf 113262784806990) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127007486189767) (lf 8265123215508996046876) (lf 127007486189767) (lf 127007486189767)) (node (lf 942181) (lf 76972189581324) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 8707745989688981749780) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3293523) (lf 15838576676) (lf 9463472261)) (node (lf 57727112241161) (lf 9150404794865009737744) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967755) (lf 900815588086579246) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726091) (lf 1044950569250971730) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 756683906732064784) (lf 1044942872669356080) (lf 702640716170477700)) (node (lf 62125695688745) (lf 837765192095219736) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929206034056162730178) (lf 981886979388571706) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727329300565) (lf 107761266884616) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 117108525670547) (lf 963877533915988008) (lf 120959433146436) (lf 117108525670547)) (node (lf 12550824091) (lf 756690504405811228) (lf 12550824091) (lf 12550824091)) (node (lf 68725987057755) (lf 1008919573745631310) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227553884) (lf 8707773006888699510796) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 270359) (lf 1008926176385433690) (lf 270359) (lf 270359)) (node (lf 44535120453641) (lf 783718702461075496) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990851) (lf 909808494965243924) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 8707908119275567382548) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 8707664934791293583398) (lf 13355835527)) (node (lf 101166412513416) (lf 954842291477512208) (lf 101166412513416) (lf 101166412513416)) (node (lf 62127843434573) (lf 8043735274921919152174) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941738) (lf 1099008059235991647) (lf 1941738) (lf 1941738))) (node (node (lf 13892706443) (lf 1008895936393117712) (lf 1062963868517138480) (lf 13892706443)) (node (lf 3825623077) (lf 1116992771199516696) (lf 3825623077) (lf 3825623077)) (node (lf 12544308438262509879364) (lf 109958679593032) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986667575) (lf 7231790286609372577804) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 95668451278894) (lf 127556905664586) (lf 14429905047)) (node (lf 565315) (lf 7822239228152575868956) (lf 565315) (lf 565315)) (node (lf 105181121531399715726983244) (lf 8265123247394833252438) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105567) (lf 891794094777729044) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 79169937670160) (lf 1826971) (lf 1826971)) (node (lf 128107132035209) (lf 8043681228427855724584) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 11140849702) (lf 16443580645) (lf 16443580645)) (node (lf 3522863) (lf 1044928579017981988) (lf 3522863) (lf 3522863)))) (node (node (node (lf 110512261111941) (lf 3441009) (lf 7674647268860702900266) (lf 110512261111941)) (node (lf 3288686629) (lf 981863891120898064) (lf 3288686629) (lf 3288686629)) (node (lf 62127843385361) (lf 9150422830154240180278) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 909801896485879816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 109964249595928) (lf 9002839868166017318962) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 109959484866584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 1008916276016054344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259417144) (lf 8560036924712169029644) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107389979) (lf 109962102145096) (lf 9003056058540317540434) (lf 6107389979)) (node (lf 1026937276696404162) (lf 1008892084881031196) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1843423) (lf 129757338239039) (lf 1843423) (lf 1843423)) (node (lf 2105569) (lf 936830091722620948) (lf 2105569) (lf 2105569))) (node (node (lf 1843361) (lf 9150287701274697891856) (lf 1843361) (lf 1843361)) (node (lf 129207314800843) (lf 927833890537193512) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 11946156082) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 936846584397053988) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 12348489764) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 7379454313390888255504) (lf 1466531) (lf 1466531)) (node (lf 1053955576127045770) (lf 954855488301465640) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642313) (lf 891820484734795844) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900812293645844612) (lf 3252619) (lf 7674728333653995716650) (lf 900812293645844612)) (node (lf 7315218445) (lf 1116971880479064080) (lf 7315218445) (lf 7315218445)) (node (lf 101553901350691461298454544) (lf 900819988549009462) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111225898279995991999184944) (lf 1098953083654012936) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 114909770817677) (lf 123156241842200) (lf 8707800049377184710706) (lf 114909770817677)) (node (lf 135802102669479) (lf 7516815384) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 981897974504865868) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283625) (lf 801717702841729036) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698127515) (lf 119852807847971) (lf 134155988795496) (lf 14698127515)) (node (lf 1630279) (lf 927827292662120476) (lf 1630279) (lf 1630279)) (node (lf 12987084341976450695248) (lf 909801897895477256) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3285391) (lf 1062930883168043028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3440975) (lf 1098987168514752548) (lf 1089541)) (node (lf 8486322024707295297670) (lf 8264925050528321617936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140365) (lf 819750794793762862) (lf 51132727140365) (lf 51132727140365)) (node (lf 1117020816129425576) (lf 945866978798223434) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1155085) (lf 3539325) (lf 1062947375842476080) (lf 1155085)) (node (lf 131403384971431) (lf 900812289282998296) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 8265123229802647207990) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 990866690986606600) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 108864805060676) (lf 14161240211)) (node (lf 66524279021593) (lf 1008926169741606936) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733373595) (lf 119855089664076) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 7453367388276404027404) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 1008922875703066708) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393151111) (lf 1008892086760243228) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925349) (lf 9396019212) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 114359142055956) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3473751) (lf 1099008059235991588) (lf 13221666949)) (node (lf 57728185999397) (lf 8264979093723850162192) (lf 57728185999397) (lf 57728185999397)) (node (lf 113813078204559) (lf 9150485876150976970798) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 15570108479) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 878301992559493136) (lf 990900775847247920) (lf 1171471)) (node (lf 62125695639569) (lf 1008901980485435416) (lf 62125695639569) (lf 62125695639569)) (node (lf 1744981) (lf 9150539925943575281722) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 114358336749576) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558232961156) (lf 107213658914856) (lf 8707854102468317904964) (lf 116558232961156)) (node (lf 102816351084699) (lf 8264898035527627112476) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398229021) (lf 8265105231896812109908) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 9002956940865608237068) (lf 1056879) (lf 1056879))) (node (node (lf 778267) (lf 1117015865977405536) (lf 778267) (lf 778267)) (node (lf 57729796874249) (lf 819747498674798632) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 6375735332) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 936839987327189028) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271623) (lf 3309923) (lf 114360350015526) (lf 13745036271623)) (node (lf 1400875) (lf 79173159321616) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 8265105211006091182126) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 666607514057605128) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 1116982327450206224) (lf 15570108464) (lf 1187857)) (node (lf 7852154901) (lf 1008908577555300376) (lf 7852154901) (lf 7852154901)) (node (lf 134704470319301) (lf 927851481917931592) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 76969035464716) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330320810210796666888) (lf 963870386754863158) (lf 8707809073069113884752) (lf 10330320810210796666888)) (node (lf 1630403) (lf 7600959364060951412764) (lf 1630403) (lf 1630403)) (node (lf 123160135155924) (lf 117656066588758) (lf 123160135155924) (lf 123160135155924)) (node (lf 1958111) (lf 1044916484390027284) (lf 1958111) (lf 1958111))) (node (node (lf 2214830105) (lf 1008885487810838544) (lf 2214830105) (lf 2214830105)) (node (lf 1044949476249747592) (lf 927833887450169384) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1099008067021611204) (lf 11409285162) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3424565) (lf 107756703318052) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 909834881834975268) (lf 1335429)) (node (lf 30239724216359) (lf 7895963147455695224848) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162635) (lf 963862687556223016) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807456308923179341512744) (lf 14966882372) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033271307) (lf 3449251) (lf 8707773023381373927466) (lf 5033271307)) (node (lf 7315169293) (lf 783712100156669976) (lf 7315169293) (lf 7315169293)) (node (lf 123709085573265) (lf 1008906378532192310) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225898279994892218925104) (lf 8560036922513145774088) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 936836693155233928) (lf 7516741656) (lf 129754318340146) (lf 936836693155233928)) (node (lf 1107986675685277846) (lf 1008919572671741976) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1108007568553951430) (lf 963886874261880908) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284712) (lf 936825693676109836) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698373275) (lf 10939662412) (lf 9003074085033454960744) (lf 14698373275)) (node (lf 56630687948871) (lf 954848890426392604) (lf 56630687948871) (lf 56630687948871)) (node (lf 12987084341976450596896) (lf 14966390792) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211529) (lf 7674647256766074994708) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 1044949469739221028) (lf 4630585349)) (node (lf 22542605918217) (lf 6863008529720864587792) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 9150404811357684154414) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020815994978472) (lf 1044946171204460618) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 42333143965709) (lf 3441023) (lf 1044936275599491120) (lf 42333143965709)) (node (lf 130853629149350) (lf 963862685005709336) (lf 130853629149350) (lf 130853629149350)) (node (lf 118211795902611) (lf 1116992771199991862) (lf 118211795902611) (lf 118211795902611)) (node (lf 16309182643) (lf 7674647250169005228040) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946329107) (lf 837761900606865448) (lf 111063828348996) (lf 1946329107)) (node (lf 16711622825) (lf 1117015860944044056) (lf 16711622825) (lf 16711622825)) (node (lf 8191345281055680184474) (lf 136347495825484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 8560172032700990390284) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832378013) (lf 1117009268907638868) (lf 14832378013) (lf 14832378013)) (node (lf 8486466154191170060422) (lf 6862972514117985091624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 1062926485121916940) (lf 1925351) (lf 1925351)) (node (lf 3244315) (lf 115458653700116) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4764803079) (lf 3244381) (lf 909818389160394790) (lf 4764803079)) (node (lf 57727649128457) (lf 900799095412162576) (lf 57727649128457) (lf 57727649128457)) (node (lf 8191291231262545068174) (lf 1008901980485681198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389533805) (lf 15839518828) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301723143) (lf 89619861962768) (lf 13556596784) (lf 5301723143)) (node (lf 102816619585683) (lf 900819985864507416) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158341) (lf 9150593969139103825978) (lf 64327135158341) (lf 64327135158341)) (node (lf 134706416615636) (lf 127552476479496) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3691192343) (lf 92369916493864) (lf 8560226107782356140102) (lf 3691192343)) (node (lf 516155) (lf 7379481341585722294300) (lf 516155) (lf 516155)) (node (lf 53332555767837) (lf 981901275321548884) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 8707854071681992327180) (lf 1007711) (lf 1007711))) (node (node (lf 86441664369572614215221262) (lf 136352529088632) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 110514274869385) (lf 8264979106917989695528) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 778276) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 801734195516096548) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79791760605864921497911300) (lf 3309929) (lf 882798990016774186) (lf 79791760605864921497911300)) (node (lf 102816082649227) (lf 954842293356625936) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843418185) (lf 1008901981559586862) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943823) (lf 9002677715489687502856) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398541) (lf 107212852920344) (lf 1062970465587003440) (lf 44533509398541)) (node (lf 7852040213) (lf 927851479636181016) (lf 7852040213) (lf 7852040213)) (node (lf 121510330671253) (lf 954873080487510088) (lf 121510330671253) (lf 121510330671253)) (node (lf 9150697582724241866934) (lf 909804095509135372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345582600) (lf 1116992774085738550) (lf 134154378182736) (lf 10330428900450345582600)) (node (lf 46734412161093) (lf 900805694897848348) (lf 46734412161093) (lf 46734412161093)) (node (lf 121510666338460) (lf 1117012562409291866) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658067569) (lf 91269397528596) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830169) (lf 6198808649475800924176) (lf 6509830169) (lf 6509830169)) (node (lf 58829979639883) (lf 92366493548584) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040927463) (lf 107758515421232) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 120952453464100) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 990899676335603748) (lf 1335431)) (node (lf 96218610196615) (lf 756683910557270032) (lf 96218610196615) (lf 96218610196615)) (node (lf 42336231399437) (lf 981877086065737768) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915977) (lf 909835982755938374) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 3219847) (lf 134151828045866) (lf 10403029131)) (node (lf 1351139265060569100) (lf 927827290380009496) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 114912791167120) (lf 8265069186607118663734) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986896947) (lf 7674611221371986198536) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570453523) (lf 878294296783290396) (lf 9003074055346641010738) (lf 5570453523)) (node (lf 3825655849) (lf 981901273039798296) (lf 3825655849) (lf 3825655849)) (node (lf 9076798001593970114710) (lf 1117009263874179148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968632) (lf 1062926485121531916) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85837127537679366701088780) (lf 1008919577168183374) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217785703672605851654) (lf 8265105201110486532124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445746397716005126304) (lf 1062972116733624328) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375377) (lf 8707691946493453205524) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 990907372917112868) (lf 2483200005)) (node (lf 57727649128487) (lf 7822239221555506102288) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929465358) (lf 8264979110216524578862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7181262891) (lf 14093639762) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720907) (lf 878287698908119056) (lf 936856480001851440) (lf 86321394720907)) (node (lf 3288719401) (lf 1116985074618007576) (lf 3288719401) (lf 3288719401)) (node (lf 120410953375891) (lf 8265042167208377647162) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389599349) (lf 8560117987306438590472) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677893637) (lf 927833893154439208) (lf 8560226106682844512324) (lf 1677893637)) (node (lf 11585104751532957909018) (lf 136347764326424) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 954876378217087054) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 7674755338759085572108) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832345229) (lf 117660831318102) (lf 14832345229) (lf 14832345229)) (node (lf 57729259987013) (lf 8264925063722461151272) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 828743701672427540) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 134150351650836) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 1044926379994775590) (lf 11208302727)) (node (lf 128105521160359) (lf 9150485859658302554128) (lf 128105521160359) (lf 128105521160359)) (node (lf 1712209) (lf 7822347324439237607470) (lf 1712209) (lf 1712209)) (node (lf 15906717924) (lf 1062970465587028060) (lf 15906717924) (lf 15906717924))) (node (node (lf 11745239183) (lf 954870333050617872) (lf 13959299120) (lf 11745239183)) (node (lf 1089973376620322978) (lf 963870381587218456) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995510293) (lf 954873077803089992) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 9003074032256896827400) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 837765199141748782) (lf 8707908146763358076998) (lf 14429642899)) (node (lf 2105529) (lf 9150368772665060474908) (lf 2105529) (lf 2105529)) (node (lf 68725718556749) (lf 1117009263874408532) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105595) (lf 765693303332306964) (lf 2105595) (lf 2105595))) (node (node (lf 1826977) (lf 819734300642705424) (lf 1826977) (lf 1826977)) (node (lf 128107132035269) (lf 900812289551695912) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 134155384815652) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 936842186350477348) (lf 3408175) (lf 3408175)))) (node (node (node (lf 110510650499207) (lf 3285391) (lf 990885382684278826) (lf 110510650499207)) (node (lf 1053937981793255562) (lf 963849492611383312) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843418129) (lf 95665834033198) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040714415) (lf 801715503818375176) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849072140) (lf 100066497314840) (lf 1099008059235991600) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 1008916274136809496) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 981894678251782216) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13872528070710259515496) (lf 1044912086343516172) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107144219) (lf 1008908582051905594) (lf 129756465823826) (lf 6107144219)) (node (lf 97926681115943859833552900) (lf 954848888547278876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778331) (lf 1117015861212676192) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 828743699055116308) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813469) (lf 7822122127965194256400) (lf 15100813469) (lf 15100813469)) (node (lf 99739700883462732043010058) (lf 8265069178910537269288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911047) (lf 120952655151152) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 828760191729549348) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597579) (lf 3162443) (lf 936857579513495588) (lf 1597579)) (node (lf 6715398561535624495238) (lf 783705505100316688) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132727140421) (lf 1116985074618597416) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835899561) (lf 990900776048754758) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 3416479) (lf 828760191729549360) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 1116978477548142616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 9150539923744552026166) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 828737101985349640) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 927848736091652124) (lf 129754720993336) (lf 14161191059)) (node (lf 66524279136281) (lf 116556554731544) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357895706) (lf 117655261069388) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 7674674273965792755724) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164982626875768844) (lf 1117005968225271886) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 113812943986823) (lf 9150566931048665137180) (lf 113812943986823) (lf 113812943986823)) (node (lf 876647) (lf 828739303625916428) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 9002893894868871446548) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 16375513124) (lf 10000343173)) (node (lf 31339370061861) (lf 819734305340571664) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405666967751) (lf 7600959373956556062766) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726059) (lf 1062964968028889170) (lf 15906726059) (lf 15906726059))) (node (node (lf 79174300680324) (lf 878294295977984016) (lf 1062957271447273520) (lf 79174300680324)) (node (lf 62125695688721) (lf 900815587817930776) (lf 62125695688721) (lf 62125695688721)) (node (lf 8043744303020015894674) (lf 102262098198586) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 8560172030501967134728) (lf 8389566565) (lf 8389566565))) (node (node (lf 117108525670533) (lf 981891932425502760) (lf 127556503011396) (lf 117108525670533)) (node (lf 16845856947) (lf 7600815248872875294748) (lf 16845856947) (lf 16845856947)) (node (lf 53332555816989) (lf 9150593980134220103758) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020088513050675347548) (lf 9002920912068589207564) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 270351) (lf 119859854573658) (lf 270351) (lf 270351)) (node (lf 57729259986953) (lf 7379517376979811090472) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 945837291984273428) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 9003056024455457079316) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 8560118003799113007142) (lf 11208417415)) (node (lf 127555698237606) (lf 981863889644388368) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535523155985) (lf 8265096203806836424750) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906717924) (lf 5460866824533992112136) (lf 15906717924) (lf 15906717924))) (node (node (lf 11745222791) (lf 1008913528579162128) (lf 1098992666072973360) (lf 11745222791)) (node (lf 3825623061) (lf 100063880069144) (lf 3825623061) (lf 3825623061)) (node (lf 12544308438262509764628) (lf 1117002666804346952) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130803) (lf 8559955859918876213260) (lf 16712130803) (lf 16712130803))) (node (node (lf 963870385950048390) (lf 1116988376039227438) (lf 129755928952906) (lf 963870385950048390)) (node (lf 581699) (lf 8264961085922410414108) (lf 581699) (lf 581699)) (node (lf 123709890978005) (lf 1008923971792142422) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056439) (lf 936830091722522644) (lf 2056439) (lf 2056439))) (node (node (lf 1237135) (lf 927820693310210064) (lf 1237135) (lf 1237135)) (node (lf 1044949476249747652) (lf 8265042157312772997160) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241477) (lf 14966636582) (lf 15638241477) (lf 15638241477)) (node (lf 3178801) (lf 1062942977795899428) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110512261177481) (lf 3457393) (lf 8707664936990316838954) (lf 110512261177481)) (node (lf 3288686605) (lf 9150566924451595370512) (lf 3288686605) (lf 3288686605)) (node (lf 62128917192721) (lf 900819986133090358) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 936823494652755976) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114908697059469) (lf 113260637044760) (lf 9002893911361545863218) (lf 114908697059469)) (node (lf 93696104730989123407757334) (lf 113254932774936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 1117002666804641864) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872528070710125199416) (lf 8707610877302113878028) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85232590957988797898440714) (lf 981894680869027912) (lf 127558113624156) (lf 85232590957988797898440714)) (node (lf 954873085387358340) (lf 85769423781916) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1827035) (lf 666607518017028104) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 945837291111579668) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 702640715028725776) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 8043735271623384268840) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 14966734898) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 11945787428) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p31745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81c16b42db840e0b6a13dc20504f50ec61b383b0875b0d9c1d643a986ce0ea21d5c3670755101e1b4840689870dac261450f8b02143a288c5810a2116562be85948a6b15fc29a45318afe14c2297c57f0a5d14ce2bf85328b2715f42c945918afa16422cbc57d0b2d484e1b39212897b0dac25e5243840a490a2e0c5c124a547862c091e0a3fb081c8fe51b7808a46da8e5c203239546ce02391b2a4f717743645279821e016c1115277807a020293ac1f906b549ce0b4927190b21e9e44787a68bf3087c11285f9056149be08f8148a4db0ab406f80d701011ef63de81cea4d7177431392698b621b223e5c88f0f951fbe44787eea4cf178c1c252658ed20aac0f1521380c617fc1d8513b81be036c012437586ba0dd2830c47324253ebe7d784d3099e3e6a7d7cfaf09b644ea7b7d06109b63dba809c1eb10c206643dcc8030f713d867b090131eb6133480b458f8aea163a931c041070549862fa862aa4bf2164446c88f111949762ba81eb0a9e162a92dc5f50c4d49662c086e90742145292bc3e507d210ec1d8525586d219242e152538b660064112525180ae0202927c11f0985493600880190101492e7b2903780ae089225ec57f0b0212f27b2c5fd0bf21da2260c36b023e13027b0d0371ec213247b2503789ae134481b524986d61302923c5e9009e1844038924590de1e4e4298792a48719240518278a4831db435b873aa47b19d433885c2a2a70fa41f2843f0761449e8a9913f077e449a8a9c3c50772454a79dc77d06b53cb679d923d1e5a10547a7523d9e7648f42098f30a47f0f142e58374a47b106479dcf3d1e7610ac793523b8ebe1d5c38a52399a4a34c429e8d289dab3a4475582371da948de20d8417228d48d636586a309ed48ce2e88376901b214c40647318b5e16c439851398bfe44e23b1c7610ec60e6c22652318cd60d4c15f80c9054148be44e889f10f548b606b810ca45719ac327868aa45315d43bb847f0b19489e1ae84210ba20dca912c5db2035488e1b385830b020ec28d4c1fb235116663be85988e1b1c143868768a443193c3288d2c8b3315f40fe8598a43f036408545d7a43e175c2e9914aa43f406c2e7901ca43b04a426242fd86a20bf23c7c78f100d486e0178372a4330d9c02e80e30761485e04d8404a42b160433080250302078a909c47f08ce296a3eac8ab0fa93db67ac822f1ed9065e2ba858d032e484642b87b3913e1eca907c1f92353035c08740c59fd641441178ea28183030400580c48447080c111515b8136101a89cc203235144b686e841521993cde3bd832b06b53ca679b91391e5244b279bcf37082e10547a24f37a2b610bc79b520d8bba1c2c313411183f20442794c41d082a3ca28e1c58301c6470a204c09b081111461b382b308a2018c1d851718e4e12c42985135a26a44e42168f44a26b10ac2188f289e833d048b8842f2269482e31e865a90bb217c42e520983f2043a903c351041e19ac15181c905fd481602191c5004905f6391817d066d480e2be85650b2948060238380a3ff185c38751fd8d5e04a416c51fb81ae07e408451ed8bda01441cc478f912e1e3a890c043028143e608e8716a10707ec3be849123993e5680391ed224216b42d482ef05ca3e5487c811d05b60cec84182831e421c5e02181b102811c4e38b87590e2547e607380bea3ef210c45587a2a3eb16ac2d283d3075947ce02a8053001247bc8f8c34103c521d64438874a3df06b408180baa3db401c2f0911f051642b28f5c28f200d47a6376815d061d207e40f88951009479e009800b010547962ea803909b60dda8f1c6ad0e5e0b6a8f0c6ed02ba144a8efc7010e0e1da28eec0450701476e0a886d523b305b48ebc6fd23ab1eac42f8892a3a707540e982b30eca0c428e8c351029e1b5c17f86fd02971fac4558888828b052c0068144a39f473c14582891cc9473e730828d1d09022e04c80ba8113022c0048088a39b15f42cc51c786d2471a8e5c5f504ae0c1402f8224a39347140a051c78c92028c20351c5823604640f151b98a1a1bba3e2d1b90f89470e33b8450a383160c33b8454a343081c8d051bf8cc2078a3e4c58308a11e2e3c587c89033214c40c51bd83620312408c895103d1e063c088108003001400085eb042146ee40891b9912a21a28d9c365236521ae40988209077106485d47878f0e20ea3c1c78310d546de2ef91b690271e0c40951b786ca0f5c1c051b58bba177c80e51b38bca13cc1c251b19dd6177c77b51af912a1f128d6c0fb2357216c3cec8810f3919860ab815b0049197633085a70cb905660ac8155004946a60318224839b07340e2872106721cf48d3c7f51156226a83cc11d05b11b4603a807900491b2e36885a90d953c067828f01051e41e2782c28b051209f478251a584060a9413951a3a07a3fb41468ef29df7411c7fa828d1df5468608e86a505b13b0e1db83c51d85467e10185b105a2089a8cec4130a3226228cdd19b214e1a0c88a519b8d0219f48525195a32a397c8cb919999b611fc527519788f2118c6845195a32a34a4531847b19b946568c8919399f211d452a519188da11c422c8a689cbf11bc239845d19c900de02d805f03c500ce0228384806300c40198029005a3b62019c0311cce00cc72f4031805600c401b8e609e933d247a5842d23013d26217842b1e91) (ReplayFast.packedGroup 6 0x1c84453819a8f3705bc3cd80f2a437193c162847f0ee248a490d88af90b61d3445753278e3e29fa992c04d0bd64742991c7b90e754c860ed8532a63f085415981df06214c7616b82d5024a45c292bc4ab23c105ce0719256825f04bc0b952db86324b6a98dc065041a1804131531980ee009298bc0a304ed4c5601f91ef00494c4e8f78080a623481c940530f83b6043a986c04106fd4c2e32487c8a61317ec1d7512da25a42da983c5b70d994c164228858a6070564198530187360f7a97fc5a708114ba632692e8a5fb07548e652fb908621542c752f98172485297bc1810306009297ac14f02d90c2618482d8a5e7163c938816ea5e33c4c78584131e194bbe20b90bea5db1b9c3b452eb87da19b421b46a98d521da2150c66d0541106e975842d083642d2975d0bb082e4342974c0c90cd62212973c69f0d994b962aa87710b194b8e0ba87210671207640e885aa5c31df40fb8597036e49fa96fc8450a094b762b08594a51b4a3434552db83e201ac96cc58f24e205b290dc777243648a296bc04506fd4b5615682b30ce209e23cdc7a70f354b4e03580fb246346ac2c74797858a032413480f724621f543cb52d182b20c42967c07f02214a962aa92a4a59b1cbc29a417382e60662952c1eb08fe0b140569229254a216c0e2879d01ed4b2e29a8533095615c2964c3890dba20060a985048e53010c05e42d38e52062416983488a3f19343b7855b02ee1c7c1f6873d1002147a963c7b50f4e05a23dec7b30f79229e39e87b98f72229a962c0d9021d4b0e0a681e2a5830e742e152bf80ae088a95ec7710aa2194c95dd21b0b194ae62fa8222a56f07dc8e652b588ae1662959c5ff075d4ac60ed810a9003200445252a583d64a92944c721112a19ac13488790faa1fd494482a0839b1c8439e81cd11361f5415052af8736113a956c13503311d1e1cd84530d1f1d9428a46898d1e1d1c34452ab90ba163a954c74d0d154a9e06b82b0a54b48a4951d21103354a863ce80f8a53f05d40cd529d8136030a94dd2110b194a66334838908714a5e05a8651052d4a563d987a4a5270c541ad529189224a3e0fd91cca51b4a142c7528b83ee1652944c1c506714a1e2c6928590ba220a3d0c7a101f1495e33b82b0854719b4151524b8bea40da923c5df06f948fe07c87a10d1948de3c3880aa467219c432522ba502486e39e920790ce215a8ffc78910a947ce0fa835aa35b07c423a80b1235a16328f7c05300aa078a8e8c0070f7d221607b868b0f431e844425135802602027a0c39b0a2922c632780ad1e2d22be43b868a915b1fd419b48ab82521abc16d48a986d2495a44fc5e10cad227600991f28bf3080c2fc4899877e491a44bc2032495065e0f58196857b0af4903458b8eea162a44ac76f2455223e18f91d0910f44d47a04881883a48da43fc02f247d0e161b4838490bf0d74919485386ba486a425c03d23dd200e37091fe85430d4c15043fb86c20fea2c6c5750b190e4e1af839287330d7c1cc42ff86a20bfa109c20104250846100821085470d4c151429d86a60a721fcc36107f10bee1a882fa85f30d4417c4335869e0cd214fc353053d0dce1ae837286e30d741b8437786ba0dda1cac35f07290e5e1af8396894b0d8c25244a986c612a228fc5770a3d10de2bd84368f77200c3dd47ff90061ffa3f9c8030fe51fa640187e88fbb200c3ee47ad90061eb23d0c8030f41073e42f81ce9083217c42047b790be1eda415c85f1055200642f884a8f3f217c3cf47ab90be1eaa3f1c8010fc51e564008794800f214c003483390a620ca41ec853107921de440887e90532204414481d910220723edc8810fb51f4e44087d28fcf223c3f34845911e2112433c89f11391fde44f87f68fcb227c3f247cf913e1f3a3e1c8ab0f851e264558788908722ac4214825915620923fac8ab0fe91fae45587ea90a321dc4284725910e1c920bfc88702fd213e443884e9063221c4184823910e208a417c897105d1f0644a87c08eff22543bf4835912a20d23aac8b10ea92196456875490c722bc3aa47c391521d52392c8990e49168e43285a28f83218c2d147bf90ce168a0e7c7c1039d1eee3e181ce8f5f1efc0e747898f76073a0bfc7af02fd001e3c480068f0b1e14003477f8efe001a941c04709de494a19bc34f066d0ce61a783388a0715e428145058af2141221cc57b0871465e237919687ef0d841fb43f586c20fd2253c363094d4a062ba858a8b0f15d42c345898aea1622933c36524cd498e1b292629e7707f479d5037840640da019c365006549561029254a49f0dac92752258bbe4892914c1f1245149fe0fc922ca42f0da490b521d8d5e4872204c369081147961ae91e4a40707dc90151f580b247d28f1c20723c505f61a7817ca2b70da48ad51ed86be47b2900c365240147761b291dca2e315fc8b844558b061152139c20504e509de102827684eb081413a527d86d200ca1c1c36507050e061b283808a5b15fc296437f86ca0dfa929c36507090df61b2837c880b0da4202440386d2100a83cc20720f1113e2c1844e889b160c22644538b06114a112c203044908861018220844f080c1134279840a09e28d2c09d23490b5610382d485b3081c16c44c586d6131225fc36b097d087e101821e875f0d9c1d745178b02145a28ac5810a29144e2c0851285af)) (q (ReplayFast.packedGroup 6 0x21ae2f4860e87f321ac1fc54238362030aa10c02f06ea1e3c037540984ea502413947af8fde1ebaa0fc5af0cad50760a89389283747540b454198c7a456aa0bc5e10d8d01c60278070a82b195ca09c5b70d9113ae351811f09d64922a08c04f02c201c2a07c2d705aa16c400a8226a81b0b1444252ab8012494a40bc00d24a51fc695587f08f0f1e1c40b540b8bfe018c11354098b5e004c1135263879e498aa03c5df07ae4802a02c0130179500e2ef9282887710ec8e343938bd20e4aa00c52108114ffe02c83aea7fb17942768032a7f701041c053f98bbe00ca9fbc01b028d4fd62ee86cca7e71a8c36753f1813209ca9f7c3bf0bd2013c1cc53ed8be60eba9f5c11f028d4fa602083db07014f9e0209252a7cb015c10f53e3869e1c843e153df8b620eb49ef53e1840a080c15753df8972145a354c6ad0d514f76390873ca7b717948ee53d98c7e195a9ebc1d90a694b063e4845307fa4b029eac49907d14f4e36a81510a094d5e0f880cb26ae163a9e8c6d502a21dd40f781690f461e9c3d5884310b2224c282858f0dfa0e1c22b860107c54f3e0c7872f0a614d263b89348a79b1de438853cb81a6035401253c98aca1de494553c783fa164a375c6eb06254f1636e815305fd4f0e0fc93ab865e4eaa9e0c34b25a94efe13492e2a77b15540cd53bb82a21b5428153b98fde1fe29dbc7f710c94ed62ad8beca7670c9c75b53b19572193c55a53af848a3fc29d6d2070e814eae3bd835a9d6f3adc9d59009048242ba9d5c24f04923f9275bce9f1d6e090c73c53a98b1e47ac3f98860a40b02641029204a74f026406153a58dae0c7c37c53a38a92150c6aa53a188f211845c3539f88ce2dba951c1eb02ee14fc9519280a70f0c7c9c351eb863e053c36b82fe9e2b3c54147828d1fe13c5678a828b1ded3c268f58f0905163ba29cecf230512402a9cdd04321e60a247a95221a44235d43298d28a733138c29a53978c0e308a9cac64f2575468e8d19393a7260a3c1458f10a72743a41448f4aa723193c3a0538f82ba145a9c6c71f25754e2e0f7816ca7131b5437d5387829e4dca898cf2d110244c42179160824f049c09181e2a2bf457c7a5841722814e162a885530a762e829bcd3790ca22cd29c1c28d20814e06255850ea6ff4dfc2a8855515294dfe585855315414df622a8492a6f7194458553798ca6193c5834f499e9244f29bbc0b517514dd65a382c317454dce3ba92d983de4b629b8c0090026030a9b7c1f70aca164a97ac18503c5165e2b08596a33f01ac97a4309a33e0c229b6c7770c9e1c7c29e873ca61709dc337930aa6d74dac6b98a8708d2350a9b5d36b08fe11ac69f536b9506119c53653678cee038c229533982a64ce29b1c15f03c54d7603f810ea67709dc04e809902194cde99b8d2f08b6350a99bc47308f2337a993d32715062a1c2398a64a64f4c9c23a847f1a5d4c9e6b984771a554c9635286cca5d30b040568ee6915f156c326876f03d611cc97288af257518be0f4876f015e4ba2316c62d0b4a18ba8d5d2e5235603da98ec0df04360aca918c1f1246203e296ec03d017547fe2558512916315d40a891ff0b1d1c6e458818b05a902a638d80a88427013410951138cee4cea474c2ad03be0c4a472c06b02d922c68fe935d05ad1d163be85948e3b191c13c471b858a05f632e80e98c9e43a2054c0a9069634bc07485510aae35cc6ab812f8efa480a074ccd101d23cec32e8d2f0ca602c40978caf059a0c543be87211666053c38d873d0e7e1d1436082fd1aae1fb42b287f7222605f498e8d6e8e37226c3fa817d25ba35ba097c329183e0b0499b81b71e2d03a666887211a5e35cc0f88475257902ce0e18338815303a43b788b113fa2994326855b01522a0c060865d016a3d3c4f5813303ce067c77087b7028a22942af93270e7902a64fe8a650ab6193447288e90ede07ac23993632576216442b885b0e961d3438d871d0f4e1fbc3d9886710ee1a2c34287410d7e4d9c18a936b147a27ac0978133029e067c0b282ff016602a4992536b862a0ca44f58a150266093c9b4c199038605929b3ca6513fa030432e80b5033e0bb479153658266079c0cc536383d611cc97248b181d2030432e82c511612e0638f873c916322c45c0864d01623c5a9b0c0c126bf197478b53298f561fc2963d2c7033d3ab616681758e4205d419b9329033136b61728eac81d32a1c5d48d2f03d202bc2ad935f1ae63cec18a80c10cba194c6d78dad1e2e0b0460f8329166632bc099814f033e3b843da87b1028a1e9c0b280e90f123d3c2af81771add4d7e5438ba91a5e156c05781e908ea4b9442b87b3033e04cc59951e385b6478c3578530a6bb1ab4298535b855a09bc0ac5359a3de020a167c2cf22754d5e21b93559052216a9a9c2cd213d4d46166817ca68f054c9a3534f851203ca9a6c11d05a94d2e0ae8514a6934a04903873aa68f15e41a786dd059a4d1617e93438fe61d520e6c26903994aee3b892baa6830acc10b821b06614cfe3af8530a67b0dac1b4852ea677038c15953398dba0bf296dc47b25b54cde60f820905823fba99ad1c3248605ca999c01502813eee360813b1f754a5694a8194a6631dbc0f4864f015a221296fd2df104d4cbe3db8198a65b076c3e4531f86520d6c3ac875b263d4cae3dc819aa6531edc3fe48a782ea) (ReplayFast.packedGroup 6 0x45d696a8272a2bb47140a4514f81ba113a894c6ed269544962f785f10ed144262ef93e8a20b177c8ee4f8d8ac63e327d2c6d705f93e3e04c809505613e362558ec49d9345748bf851922e93b160c385309d8307dc2c94ebf8b6616ac3124ebb80c20eaa75cc01502ae4f7a72cc6390bb6170a729c25b011139062fb83ac9c771d942c0815b0a2a38ce02e81e29c3b464470e8a6108ca342270ec47b08c2296a6efcddf08f611e42368a629bbf377c540846f14c1377e23e84711a51363e23a847f19b9362e1258251275d35ee6ef8d7b1b1e0efc6c54d7b9bbe35ec75d83bb1d7d377e70e8d8f1bbe362a70ecd7b1d71377e6c783c72249362e6c591369b1f0f0c6c74dd78bd608426e6cdcd05c60bbc8844dcd9f5a0b947c74d999b320b941718fa49b333e3417791049b1f0f141dc914e9b170f1c1de91289af735ec76483b71d8135ee1e083b51d892e5635482da96f3160c06c81e2909f213c41c48998aea15e46b0483f953e04e45c8483d8a9e3ec2179c2cd05e5205e33785c290271d843e447bf8c9e1dbc3454745819611ac33484388d3307f43a24695813209e233dc1eb033516863ba93888b3b103c2198d0a87331dd40f792fb2775001e0038131a91e36a2018c57d0b0215fc5bc8b950a762e5a003c031008a179492980070b9a3742003c0311c3a520c71594791c72001c1af949d02621a6431a87bf03fe3742098c03109e6370c2f28e1d27fa3914a418e2b28f238e428c81311c6651d46c7802b009e4f6c1d9800710de04542638d7b0d6652742b9859d094e37d441f8837049e1e5440986110c1e50441cc86d50ee61bec33d94808b3b51e471c86990d2a16742798dc327fa3914a418e2b0a3235ec2f286b3293a15cc9ed83b3026238cca3a8d8f1bea093c308860f0ee619ec431888d0df60ba46e841318afe160c0984007806251e471c84f31b86045426393fd1c8a520c71585190bca38742bf8583107a205c2d093db0766001c7198131886604c2003c793008a0d7ca3a8d8f1bea013c015824f000e01bc04691f8902f0454a184495a42e38aa018c0312949078635184c48063383c0188e1d2942172c01c8375100e1e0c0f0849489bb223437d4495a93a183c6e882431be9078624a8e1d1bbe0e1c30084dd07be37d402b876703c215f42c1867f1c9e178432b84990b5e18fc03f82b1044513762be85831bea1a0c2498e3281f30b1c07c44959c3a0e1c30083e51c1e00c4a5085cb00720dd44038783101e1e544028781007200c42e58e1d1b1e523424a942b1c65133635286c8897f4bc45c644bd86760c3a251c84311110fc63ba92a282631034683407188ba2fda018c03100e2383c26d8e5280e301c4263948880e300c42688e0e8063131c01885a90bca12f40388dd709a63732038c031098e16a425e85e5099a178ca3d80708063131c018804124ce00cc6e880719b520a3c7274031898e38742c0857f28ca00cc0188817097d00c60188d8b09a652546cc4031825a00c4263947106da374402783bf0a6e0d7ca4e81ff0b9a092409c807111321e343ca878110e2512c1cc860f0daa1dcc17782e902621bec3bf88931082137425187c107e238aa266c4cd1cb2134c71d44cd89b213347205465898e52cca328e4509b2394aa59ce45099a38e2a58c4c70bca00caa57c1b10e5152b612a9036a95746bc3c654a98b6e16a432f54a7813209daa52cdc3291e36a4a51c0430362528a40dc7951035515e264841328ad50962e682432849528ea4c80c2a9430edc707549f85b20d22a4ec5eb0bd23872a4dc6bb1ab1526600d8140a92f04740a0439788660e5a712c5eb009a08f41084de18b02160c027804d1c4a484c6f054958afa15fc2768566a927002c13c54918f46210c282548f9bea0a246e8548d849e37d224ac04f076e172c2be8583092a039ca104e1d8b02160c6ef92131c39522e02b8086a913519471c54878d4a521608e82daa90715fc2c192168def1bdca40c88d10c50e5e02885ed072d51fe92f86fca8fb49cc94051db864e476aa3dc57d0afe06dc2b4547989ce5192a3bc5a5283d51d61ec93faa8e71a9416d54718afe160c20284030016169c929546f88b6119c58340cf95fe11cc58840cd819a033c3bf546d911a1bf290ec5810afe4872a35cb310d6e2cba150c0d1054151a62c0857f1a3614f46904b158b022c52942d2850d19519e39193b726a1519635184bca43b0dac90e54638afe160c31e8402a8c31dc43a052f1972614f45c5441b88364bc2a2fc5510df6497c94053a18406097a959c06325654e7e2ba854d0d6a162c92f86fa96cf4e849cf8b66a5630744958545d80a208429a2c6d7268939ae1418e9a9ccf39ac17282e71ccd39ae73582ef1ced516e32b85af0c7618e4386942ca8b317cc1d654578a323442a2ac63d080d514e13b85af044551462b38571289f061c29a544d85ca3e4aa25c5e9077e013c1cb544986020892109c5eb0425510ea218f4ca88f17a41df8610a88b123c1d65443a3120a3c81f544186020b629c7c6ed271d50fe1d483b100b20fa2a1ec043029250ee00d80c2a87314849275437803602faa1ac03d018550ce2f093f2a8631464253478b8f16203aa17c00d003602f2a16c5db0c4950ae1e385e9009e183c037846b072d509e2f49426a85301bc922860ea84f0eeca12c6830c1d))) (q (q (ReplayFast.packedGroup 6 0x110c1aa81cf0f89407e9d795468f8b54ec33b8a6b05321664540901f07663f5c3e2501faa7619dc52a9195203d287622183150b4e169450e826106520cbca78949b2746552424594f90cf2473c15380eb29d55526a5c9530a747169c130949b0b4a4e8aa78c0f11cc20a9ca9f4a1d8582110ca9d867717f2287424c8699294a468a912c6c5156a04e46014a1d8582166460c84692059110e2e282c50586110c1d98a1d29c2177430e862107a22854a7886991412529432891cf1df6489481286bb29b553c616282c30576110ca708621140219dca785547a07a0a047ec4f679ece19fc7b454f18932287616182bb058a537c3108a010b3219dc5088a0b08ce40b2221c2bb058a53c422185df092e19dc21f94dd143953ae77282811df1475e9cd824f239d467e36b91d7233d4e8ea7394eb04c2169c2d2953706523f549d182269fbb16949d794e71fab54fca6a82811fba0efc7ea5545809a1e3a221c2bb058a169c2d2876706aa5514197832904c2539ca758679143a089c515844329aa0024009805f0c0e3c54a7b81e29fbf3f7c13f8ef8aa8b169416182bb058a280450395451c7653543278a16aa8b16949d794e729aa19fcaa1c2811fb93f1e73f8fc7206608d460f86b71841533606d94ccaa83300c1608a6e8f8b169c2e28e7f205e526c7e3824f0bd638943e2860e9cc3398407894a72a7f3a14739c2811ce5536614682811dc953267338e86a93740c4761828d054e529c778501f8b4a39fc8178ec3077e4ebc71d901ea6ab29ac5408fd788b6298a761d03105023f5a75ed459001253223c2ca9d06962ba20e7d4b92a7505fe35b949a826f1dd40f8846908724d542c741139d9e3b0c75e40a983b653641564091815235e2033c6b70eda032c2bd81ed0df6224c44487ab1056073c9f187c302d205b421b811301221c7c099813700ce05fc3c2553d831e061c1a6553baa76284c15b8a28aa770ae41608bb8aa7327a415c8ac8aa6f295415c8c448fd31fa43aa5535867a0b6a9adcbe105822952167c2cf03be4d6a167c7670eca078c1678312aa672d84a97c1ef2a5d54c615c8c75185a2b2463781f12a5f1b5c0a787752a5d0fb61f68f3ca863147c53f506b9da246148a0943120d552ce2d385a5205252fc24694b2aa5f163c42c95298f4e1fbc4469528aa5b1c849a3542b805650aaa95c1452a3954a67d2816905ce1bea7d5c78d00dd3ea67d58fa8aa4f19dc2495525859a3e92a91c677092e1662a90d16b0cfe45b271dc6771c7552f624794bc9f571a0c3408fbc9f533eac33f8fa8aa3f07cc249810eaa3b04e435d8fbf0cfe3f02a8dc1390d760bd2a8cc64f0d6e463aa8bc1fb092554563b686b70df5544e0058013010d22763b3803d010222749365511a07608dc7e4550f8eea54360f7858eaa13089c004805f2a1150160049404aa1712340875509a9ca2de2a83c49129795416036860d1d05540e8219025076e406aa7fc3550b4e169406b927f298653fca2494752a030cec34a54ff9ed2411ca7ec2e7200553c6a78903ca9f708d47e454f9818206dc34c54f7834a02ea8dec043237953d62478598a97f169c2d294bea9e710fca6e54f18d0240b2a77c00929c938ee72083a90026037c71d92d506820ab2a76c7c7103247b2a75c677092d538e0438767002647bca719474a9d30c1411254dfa9d21a04a6f54e9a0861a0c81854e7887e018c1d654e5812e069406154e386824b52a70d03d0cfe40eaa6ad04329aa3a12a6fc67f205d5376740901507724082a6dc04f2841207640e858ea97b07ec2d385a5235252f2a6cc341013e4b52a6bc34104f153561df9024a9a71d9c16c82d7067a04840f154b3a96619e2a68d1871f660b9c88654cf836a0512a66c0990559532e0db84fea99307540d6808b0559531e09994c5a4e6163aa61c76703624722448d465112140a681494c183be0422a5fd20f297b043c06c8678a977491403754b98cee1262a5bc6f523111c960d680c08b471c942d154b58b4e52cea3a869501320d2c06154ab82664b1e0f392c6a94b06dc06054a18a8a45861f69160a93b1d6c3b2870e9dab093c76a5495a8fe163a814c5a70b4a45940848b7901ae19e280bc6d70df9403e81490170832403a814c415085640a2a46c8590dae51b2a44c6d726851e3e017878ea9070f5402c9458a9030f74044478f80de1e3c429547b8ee61b5ca3cc6850dfa223443e547581ae0ab2a38c85b28cb21dc3424eef885e10547775433813202fa8b2c1d103b6042220bd14b22ca105c7aa5431805e0f14a15c04d1c4a52ac0375411807a02fa9f4cbef0ca6308221ec43d22b54f7e02c83ac800317ac1e0860f10d221bc8d7880d00020dca8fac43f23e94ebe2d385a5275d4ef60f98108a75f0a9c11193a3802609da90cc2a704e9114690c8450a5e707bc97948b183de22c29a0c0df26814b4e0f692d2a73f1db49cf538d8a7a4e329abc46926ad0c2602f8308a7373c549cd53918ede4e4297dc1eb2779467e0f6919e8c5f11dc3174fbb8ab23eea72cc5ef1cb1363e23d8d8ea5e314fc9d152eb81a24baa94cc4632531162e2ba858a912b0aec44a52678bb2499a972c4e32865084e11e82128b2f07dc2cb529d83d64b9243fc35d10fd499e01d83729cc303bc0788e60a3f3011494e51919d6e08fc1268e82913b02640298057113a) (ReplayFast.packedGroup 6 0x41fe171907ea0c714cc8318c12a2c305dc9958b80a0cb3b448a083b922a9418e2a391609d23418c8328e90aa773a6c9d78e90a0cb0ee48324eb38186539404c922528e939be2d385a5016e06940db819f278e123c33c416582660592733ce671cde0b8c75955038eb607e493a803d0186539404c922524d94bd6a9e8532833f07e43ad927501ae48949e0419d833a06ec0cf47b58d6e1dbc3da87b7111a229492087410e96540a7dcc8a5170122b6326876f0e4211cc2a892bb27ba3ee40dd889b05c622b210dc457239906063b3815925ea078c96a818104360092502c1cf140a4e4aa9bc77525e554c629b869882df1bfc44987ab02d705bc0de816a9dbf3b7c33f8ee0a6d307a42aa929d2a12216442b80eb0f4e1ecc9b4552383860662a83d2030d95281650281cea44b1d843b3875b0eca39849324a05841246f4a838a05051609f491280c0aa370b3483f52258d66169c1a58c210d2a2f447ba8721244a0b8c19a8c1f0fea1db4a80c89b0e712816a8386b3237a169c145827d058a281406052078aaa4a749039390940b0d2c50b8695140a1dbc7ba872105c61ce48d383349f273e4c17782e3213a540488b4f939f823dd4172869506763e4aa83d507018154262aa929d2422067aa83c5a7069606c434a828b04fa3dd4177909caa0719fc37c54ff858a281a4f7c2c3058a27baa7dce7100c619dc72044bd897a089aa7bd251058a3d5aa79c2811fa153c60c486d0a9d7181ca8c54d9807a0d6c93a9135109508ce12682331f95073e0e791a2a96b31d415c8a86a4a34944192831b13ad494651e831913d53f7e50a82c5183d3f7655a8725864a307a0e7c1cf0eb60d6c93a87249f9f27c409989d49eaf3d5c192831b15b53d5e65783191665283616282c314193bc65fc8fdd18313bbe02f8224839f073c8d1489da9b23f7a0e7c1cf1de2096c2ee85a7007a49441ee861d113a03f403b8eef06aa16ac2d38331298653fc7ab93af0d2a02a41674f5785021694a3a8f571fc251241738fce913b073c778825b113a2802928c03d06aa096c92853598a02057a778d1a31de2073c9ac807904aa169ca5a8eeea9d3409c7ae82e71ff54d669ac91a2a9ab157c34c5359839e3bc49ac807d0b4e53527e3cfc72035538e63b82b9151102460488a86a6b34d648d154dd812e53daa6ad54729371a54a1fc34b01154d668f3803d29ee479c3b3803d10964d620c1c183031a0d328a9c2bb0586454c3038bba9ddb3bb49cd83b72a060a34775501f954e04cc59d4eed9dda0a348124ef1a03e073c7789303820a468a778cef1039d475e11b8fcd051a3b8a778cef1140354ec16282bb0586280280fc1cf0b4e169480f835523ae19e406c8eef021949463b3808729ca47ba8ebc3550b561d9c06b927f007a4944198943f03c60c148eb9302a87f49fc9d1c03d29c9494693f803d239e035c33b83550b5616943b087670eb61d94195870f112e1794054947507be078c04c8661287d473e06b8355239d475e04c9474a39f522ca71501f839e537ca9d8ef1913a468a75eca6305822fba44ec03d24a22272406d031051a3bc20e7c5a70b4a073c75e85df203e188430f880d0cf20364a5e920908ae10fca6e8fd3862a0ca462382bb19fe2be467c952f190d311e6218c47157e54bc6124fc785023f4a406cebd039e407c310920f1f8e20328dacd150c9e3462406c1cf1d7a407c14c861f0c4208a42ee80e70b8a473c67f82c91a021f8435b880d208e46d4743865310a5473e81e91b18c9e1944670501fa362407c50e93e9207946c61618443207931168a98be1056e31128a9c2bb05862ec27e3c5df0b4a5374a738e3b020e468a75ecebd0b4e3f1caa3900fa94e468a7e3c261054e551a77cd50920513b560c783489d7b073c2d385a529c23af433c8355205252fca53848d1f8d3af6a7081cf0b56169c2d287610ece19dc06b8ebd2a0e0d548fd915b1daa3be49d78695015252cc1a581e30012011402191530bce0f94284815d0a6a0cc42b686c5201e3d8468a4ed58cee169c06b950723f6456c1aa85ab0b4a1d9c5f7901f015252cc0f18009017201148a985e7201e15c40ae86c506613af6a7081cf0b4e16941aa91fb1d7a3be49d78695013238ec1a58ed520561f14a6e502b9a02194c66e500fa01e40ac80d841320813b5676a90429fbb116c5f74fc7887e3be47ea8be09df354fc127954320853af6a5f85a517c23f7471d93e929a939c6031822297ff39c411b8e8297eb2ffc5fa8c0717d2147c5a04e6180be53a23e2c0450185110e327865117e5073e2d385a50886073c2ef87c51cc2188412b8a5529ba468c75e8eefa94e551a75ec6771d7a38ea772c7610ece1d6c3b291cb24c939860e787c50886284c80f8a1da9f63a023e2c5df08860c542d385a50f8a188430f8329143a1664a91867929e654da50ec5a7143a3984a984a1d8cee465424d902c8f8b0b042ef85dd0c02110c2d385a52a7619dc3e2861d143a1a645f794a5016246c477c8eef0502471c7724a1d858254ec33b8bf9183211a424c949b1f8d1f161aa8be10c5a537419591391c75073e22183150eb628740e78261041a0ca419789e914762a1c8f587ed0fca546c53787c506f2179c1f486b308ae0bd4a9781331502480c4fd47c594aa4e8c74083c72075073e2218a13039e1a64a5291d6839f)) (q (ReplayFast.packedGroup 6 0x295a41fc133107d449e96f8438a20f07cc5bc508da76e0cd2845c1511cde418e8fb816ca093119c423c1ef28e120a60ab84c28f5b053c1c486dd0a0a211c42488290f5a4a640df816ca053181c8b54e6f82a239ba808c1c3032d3dc60a78fa49e6b07ac94f4ef9829e3be277fcb8707122e6277cc133103139be1c486d50a0936660f793a898871ddc2c7488f9b3253a240cc1e7252a05a23f1c77328f1044e89381128f8f181c447438d9cfe40441e2902e842304cc0ce41cf8c0e51c2039c5ad0b5616a43b3875b039e01cc7b8828b05121f1c3f1807f00ea01e462180d724ea07e4194825b04aa534ca3a821115f22b3c1c68f1b059a0b8c5708ee1069647221c6c10528920b8c8cd9106842316b47b88c430eb61f8c039927504aa169403f867727be0a643e381cf05120a2c0738229071a2c4416487df235e40a4108438d8eb649d412d83290b4a01fc33b93df0b5220641db85e5071920663ad927504b654fa3f1c5ad039e09f41458f7100e616a43f1862104c2206406b82a7042a3c140fc94d31d664caa40cc5ad00e61f8c310826104ca3be47b847e38b5a073c13e828b1ee201cc2d487e301ae20640fc832923f63acca698e6f04c20a9c9954e6f8b4e3acc2ee8f92988f02a40f1481984ca09742ee82a7213a0bac84247e38b5a3dc43ad8c4724e91f1e2d681cf04fa0a2c7b880730f8e01fc3108261298616b40e780731ee21f1c03f827d0516169c2d28679091a206408847c78b5a073c144827d05163dc40738073045216943e3939318860a6433b82c90fbe1f8c8d788711cde09549ef90291dfe17b479a502984aa01e406b8edfa99a3a469e080c29cdf16a40fc80d70652534c11485a70b8a169490791fb1d223acc7c985dd04c20a9ca738e6f21353a467488261054e3b7a748c299045216942ee85df04ae38ec74885ed22b20b948814fd3809e52ec4354c478b5a3dc40398c471df2098276fc5a51d36426c1df9049211a539c8494c478b4e169433c85ad1ee252f40e7828904fa0a2c03985df0c3e311c7e981f908ae52fa623c5a7188e529c0888e651e6210fc76f4c479d36412484583b9212610fc8464c438b5a073c144827d05163d2c2d38819a94e42523e3d3930f8e16b419780728f8f311c9c982bb0b5a073c144827d05163dc403982290b5216943b381f9065240a4621867701ae534ca9d807504aa4f7c05481e32a7e3bfc7a98f1b1e6a1a0c2f687c710320e3417185e51dc2418c8e2935923d9550e8e2815eaa7f04148b68683230954ee13094c3854e4252621c2bb0b5a073c144827d05163dc403985a70b4a19e477c953f04c2530c7a9906b091e310c3038c70a9870414a539092a05307e42d385dd04b640a4a5f80ff1f263ace02194c2988f4e4c2d68073065e4e4c18a85ad039e3dc403985ab0ece54ec0fc8329188e035c759826128ea02a403a81e3029a01949d780d70cee07e43bb92d92716115c3418467266e1eac93f8c811126512417793a49d6719dc2c28eb2988f4e4c2d68073039e3dc4a9d8329062a0aec144827d0516169c3318ef904c20194623953f88ae1a0c83594a72135311e0f7877725b2311c0a78c2e988f1614a388607188d3be62d385a50cf207e419482551df13ace13e828b04aa124c759553b83de4e4c2d681cf05163dc403986630c02096c0fc94bf08ae51c2a9ac48f251d51c63bb94710b1d545e767867f1da153d60ac830f296704940f1545d87124552a24c767020a48147d453af8eee11e496c539988ce4e1a9c9c5ad1ee247d63ad92749ee3073c7b89392a3ab1dd4847c16d23aa1bea83fc48b0b3141e60999508a0d73d4c3418f449dbf0ee479a488f8ee6223a1c6cf5505ca0bbc78d90791dbd084677f8f35071a0e2c10850639e8a47d41dbcf531e620edc79a505da9a60d227b8c0731ee2073a824c3c7078641727b8c28b1ee1019e36b814f00cd3dc62d485a70eb609f4060834b03ea06c434a835b1eea0ca416b907e9d67098415390930d06426a737c86b211917b62f6945c80e701cc8d14a059f660b8c88647e1824a54d2105c1092a2e0442039ca05039e1694145827d00e608ac120953b1ee2169c2d294a7257e4122039c75b140a07e493a81cf04fa0a2c07385a70b4a01cc73794f50cf20a64a818eb300120114021820b275e1f826ebcb3f16862d2c1c4860722ad1f867c985dd20d51e4e0998fbc84171694a24947480e728140e7827d0516169c2d28dd718322fbc0398679294e0364105803d020a424c2368be10f26030c04d908f089e102c1e7908a8f2706dc61085512131082e0fc94bf1d36123421f94b317c101ce3ad81f924ea09f414580e70b4e16943b082990cee0b248ad8bf90fc2082c3c9819f16923acc02280431f26177483195031d36422c84d83c500e5418e5a48bef0d2a0d048318571273215b2039ce9b1eea04cc039419f816e06940cf4dd7839e09f41458a050b4e169415d8dd70cf2529c5db8bb308e6424c082848d087e3a6c5d894b3a11a0efc1dc905da136177c8454dd78b4a375c7b8c03d2a06539405b819e9baf19dc3ad81f924ea039c2d394bf09260ecca9f947529661a5419d802700863dc46eb8e6d05c63ac26ebc5a7009a01bc3c691af1bae3e4c2ee911505c63ef27b8cf7105c64172a9fc5a5275e4894a72800900865126a24932b9eea) (ReplayFast.packedGroup 6 0x189aae0c5ef0c4956fe31c865aab7b0ca493a55bb863e54ba40bc673102d56e62818858a7274e4c21c55b79126222441587eb08724e4c17f55b5862a3cea0b3d27102cd56ce008801f018545763b3915c9f673ed433f8fb2ab6307f49d555af89623b12ad6c4b51d8944fe1b7913e8da319dc3b2923d1d721b42ad5c55f22e156a6a678698ab4f124403f91a8ab17562c7374503911a140c3599388ab4b04e435d955ca98f053c0f78319298d568e35986b0ab432224acfc6b30df5567625685130a1e056c1d6559b86d60d9c287559982ba0c4c8f09597840e0dac35785c28d1f074c347559586b6074caca536383f2035c98f87671d2202a4004800d26c54c7e194931f042a474aacac51527be0eb410b825cab271d6c3b293878c461c5298dcd99270e4c6c80b4e91a8ea01fc8fd80991d214a6636a8777292a1bf40df889310564a62ac8c03d010d140e36e81530ec21d9442287ef0a0551b636a815103de163c96c8859049e51b2a15c1ef2aa250ac42c558fa32212b41e883d52b1e144a939c2e71ffd49760f7813524e64972ac7c1d3021d5636249920eab171b5442188890df956269c7836b095a48f20b7c13902dd5446102820328e941a68349510ab0f07bcaa88859108a1e9c36a81510a0a4dcc0b48391005601ba0b7c6bb02dd41a612190688a07140c99c849f2b0b0b2c3585583833e47ea834c22b20d1560635186ccaaf71ad43269188a32312b42875031895a4782125d19104963ada761d0311d8554062a88c3f8d6e1dd4abd4c338eea1b5c37d88931112217441587eb0b1e06fc0de84390bda0bfa3f4c6d70fd130963b68c3f184a30cc61e857b0dae1c849f186532a0155fe3299548aafb1aec35b8c06aaf7161c920c85910ae223443386fb0e96490277cd53d0a6933de2188f2a90531454414850e99c3027413b4b7399c2322c67b8ef916e5340e68186bb19dd55e635d8d32a01f403caa355779a6654bc64a501183de2fcc6119011169955ae29a81d90a2d2d0609c8b40a0630a2c8185547aad6551aabacc7318f254bc618512783de053c84847b982a6449a0ccc7b9033155ce35b86c118c5556e3608fc0a127556c44d5031a12609f48184ef982ee02d477c554d8ca6558c0f78bfb08b64af43908bd3069655345a5557184d2425aab1c6b72ac5137e2ab836f02721b0426f873e9083155c1b781390d8255bc26fc4df10822292ab7c5570d821d02108c0b5042151c635b9470a24f0e2436e9126aadb04cc5a04fd59faa55ae13e828b212955a613b809d02113a3e121822b1d1d559e3b892d8aacb090481d545f8eda15440f793490e96517aab1c76d1f9549e695f92789f9715440f79310846b093c11a82411f953a6e13e8e9a9e0b09d444ecf05113955863ba86b70aa21bec3a58736aa3709a4a8d555f83ce04ccaaed41b0df527ce4f98a33033b02d4099819caab71b5c9f15559862a0ca437d86d713ad404605a8553202148ce3299232aaaf1db435b855b0ca61d0426ec4dd114130de61582cd186d55563b686b7033b194c2ad819d0f721d02aa9c7750ca61adc2a887408f3707b405681330f3555463ba858ea68b15ec39082cd029e4d12848d2730b11404609983250eea4044a625087a1220f14843554f82ba0c4aa9bc4612a6d553609980b52a11552e0f3876d0aaa4c469889460aa931dd435b93aca97b52f460c4a2f8dae28baa9fcac9056e2ad2551c2c305762a8aa9dcabf158e53ec55d552582a6140a9d6c555275a4a72a82c463275d53ee23c93aea5ab533496a5233a4661ce2a76c2c3058a274aa74c6b7240d52fea5f8b48a9cf30841608a88a9a704cc09c8b8e80e71974039542b829e1e9c446816d049e405a824c1ef0eee40cc1618a0b20920b14501814f27323664a1594c4a6871b5c1a88663069633346ba82cd0e421db49a18fa4a9930b042348bf8a98707d40485369975204cc9b48d78a02729ac51d8fd72a5d31ee3ba81ef2a5e163c63d8cb12026215a075c7752a5e03ac5b04a478cc60d2c5238a8528cf1c849f186b72a0128be39093e32a0100a60f787770cc654bc014858f0696215c5178a3f2027219c35b87210e7103ae0f7858f10ae1ecc09994c525e6070c0758194946b0d44a334847a0261632014c7772a5e27cc51a858f108e04cc42a8857298a4bcc41287b30392070c0a88439032a00a440d52a38ec2198c5098c19183e2fe45a480ad0eea11a409992a30b1e4d5c609885707d614cc3d98537033952fe16089faa97b0b045404a0b858a282a9f7c2c5142148460f781ed142140ce1618fde9ebf48449404b5d971a54bc5ae4dcd9b9a40cc7af82e71ff9206e02793ef103601ba733ce67299151eea5e82b9185a51ec61c54bd94762924a3dc14f2a4951e635b876d0f4a1eac433889328e31ce43a586fa9fa3307c1608a869e0753ec71d4ee98412541213fc27f1dd209f4781427f851209fc7e8544995020ae463753b793f60ae45aa53af8c0e51ea94ac2c329fd1bfe3b98607252a1a1443e888d0dfe0b0c35b8c1c94570aec1628a2aa7530aec1628a18839f11e40e74a27858a0aec5135393a9da17b29acd4cd092649fa995c767185e32ac06b80a925864eba96fc14f0ee64e1c9c58683253f1eac449901699031d9c6128c850cee035c0548c8103c6119c0a69372a52b11e442351f7858a)))) (q (q (q (ReplayFast.packedGroup 6 0x216444687610eca0e64ad1938884ff00a433a80730eb656f413f8391833e57ba13fc02904fe23ca0cac1ef0266531497981c300ca065405391fa84ff1d6c93a831500e656f4ae182c30cee56fc1a682d104fe115c23386812336537c59f8bfd05ca552a13fc1ef0eee554442c8857111a219c13f8b4d071f193ca38427fa9d24042014c5850cee1d6c1c8802904fe4dac1ad81f517522a1c0568b3303e241e46bc427f80520e4447986770ec21d6c331877504fe0e3c4f48adb16221b5c1ad81d103ea2a7405695e526ae0fc442c83eb1652211429a849f096a5494591438f83de09fc3ba8029072223cc3ad835b03ea0e3c4fd8a3b063e04cc50595e0871f1d6c1ad81f503de1dd41d986770cc61d94a7b838f0b0e497c2348b872b8a35122c3cc9908d2161a1c7c677117a0fca13fc029072209fc4f482c1263e2ad213fc58503de19dc039875b06b64c7c0e881f523a6570c1538325254609fca6c93b2805323cc2c286770ec20b0c16280291fbe4dac98f89eb147a494428d4029858a0e4433b875b0052277c1ad846703ea2744a7489ec80530e3ca7b838f058600a21c7c38f263e53b21c7d31f064a0e3a1c8c5850cee0c541c886b926d62a1c59994c326d11ae61c886b9062a19dc413901313d1282e35b8a8893c7053c36b9528904f0e4435c831511e619dc4138adb1622032c23486d70eea198c3b295e510b221544468503104a1bec59184390d760e1c8c88b1a904f07c418a8677104e11a40788c990dae053c8ea86b71a89209e18a86770cc61d94a97858783e2554442a882510b2223464c80cb08720e1c65882f50d6e32742d0919119490e4635c831511e6161433b8761058a0e449b589eb147a146e0a781ef0eee531c2c794c513fa215c09c834b10ce29c45458a4b0c9e4db49ee95dd14fd0e463bb82c50d720e44114831511e619dc01489df08ce275c36b83510cee277c18a85750ec2198c50589e30a06209c42c88630b1e161c0df8537086e0fac28d92f513c9282e4eb86d70cee277c114831507660a6433185011172556435b89ec9173224c42e858f037e06f4adb402987660b1433b90610cee00a4a97864f147d1ae698f8391862a23cc1d99597072222e435c867707e61dd41d98a0b117b1dd433b82990cc60b04af288bd2b722f1a505ca1314763f5ca1548bd8eea532416095e501962f1c42a8d99104a4e4a45cd5970eea19dc14c866305860b1450594ed1406119c0f790492aa219fca464391862a0e3c1c886b993d20b0455a43918cee0c541c783f32b2e23cca3f8a0d20620e421f9cbf9058229aa1c8c7750722284c53b8fd728d90e463ba82c12bca302c42c86d5111a1bec35b9460871f565c3ba88f30d220ecc33b866305860b1450594ed117222f423381ef2aa2216442a8845111a2094a3f8a0d2062283c36a81510732561c282938926e6531408a878d071e0e4435c802b106a03343e0877f094e0fcc21b547f85ea5182479c75b11e6252c93a88f3129601cca88923d06ca00441b3807f01ae07e48fd8e9129ca3b941f249b7aaa21b54a3f494b8cee01cc3ad931f136e48f4a73894b2a820b144b6831f12215506463831f1169252e33b894aa9cf272c16288ea9297252c4b688e31222575c4ce494b858a231c46a894b116926de1028203055a0754a73835b062a26daa73c9c9058a239a4dbc9b7133623844b595d7121926de16288d3118a22cc4a5c4672a5d23ce039875b2bda5504a88923d24ea0c544a5833129ce23ca4a5c9cb0586252a479c8f30eea07bc1b2836b01ae19d40fc9583136e251c36a815128da115c907927f00ca029c0cf8eb323aa24943598133258e14dc27e55838eea07bc33a8677058624e449e846702a253149b9813300ca560c48b554180e6570cacb87752be25504afa923d06ce0d9492688f32be60f8c18f8457285557d63ad820504060ab40ea833106b557c63ba876529ce23a491e836706ca493447983e308ae57c4af9832728d957ce45f82c5128d57c646c82c5136d23a61028203040e23a2479c911058623caaf6c0732b8657b4a88923d06ce0d941ef83e5020a57beadf91a2abdb01cc3388a0d2b2e1b3435d903f051619648c454bf93de52faacbd0331fa15506aa0923d12da0b0c496554192d60b0c49554e78eca0574a73938f06ce48f410182070625539e33886750eca0dacacb923d04060c4aa30d4e705860b1450b42f583de1dc42a6928110ae219c42c87e702721b04a30828b05e928365069540abd7083c9e255e98bde18a20a5c14b202d579e101825cabcb07c4234858eabc7090474655ad8ac256b2033c45f00cd39be2d885b70cf1128e2518e6eabc3053c36b955cabbf074c28955dd8a6e56baa3ec77128f957363b881332b99576e0ef810eabb304cca0d531b83be043292fc1ef2aa2497c98d55a3893e568a98dc775263512b62568512abaf11a4a9755d58eda5752448c7730d6e193444886f8abab07acae251bf8ece042405c81a5016e46faa3ec1ef02721534a3e55618c9a5582ae9c1352ab94a7e0f7814f0ee654bc0998683253e05a2ae8c55f0b29573e0da918c9f7f11bc9d74fad9f821a0433f8fad1f7e1244ae055cd8aaa548aae5c7732b89572610182070619571e32194a6aa47079c940885910ae1e9c3d9952302d157162aa86b72483490494055c38bde) (ReplayFast.packedGroup 6 0x2bba0c1c073005203ac07981f90eb649d416181830eea0c54ae0866304fe181c1c586d729f6405ca4a828b111206f43f582ff041a098478a8105205d0e2e331875b24ea0c5498f838b0c0e5444ae085850ce219d433b8ad325322b5c1f594ad0da2533432c939a871723e4a7d864f122909fea8888fd247a4c7c56787750eb607e493a831501ae19d43b383f300ea01e4a5694750152078c13f815f15e6006c28193c110b22a4c94e8afc84ff2b3c36b88fd0cee2bbc3ba857505321d8433187650a023ae433088b904de1bec16a8ae10d661aec51a86b115e212ac57a4183862a19d433b876515560cc47818aa708ce181c94c934b155d03ce07580f316660b144f540f3805219dc2c2919501d601cc2ba86750eb6198c3b2877501e6244448689e915f2243c588890b247a0b040f880cb0d222ad42c79357263e216442a886115b61fbc446882506a21b5c3dc84390f862c8c1c3838b0c6a565428a8315029a405c7d286fb0f76181416686b70a3a168a079c6770b0a00a424d919501d601ccae082c52052276a075c0eb0052060c33b93370eb609fc93a831501e64c7c657814f07e60194ab38d7887e716141f5c6772b1903ce3ad802901d619dc99b818304fe07e493a8cff00e657043388675183e3c0c10480f3239e010401e86591dd903ce01480eb0cee4cdc0c180f304ff19dc6a18cff0cea1d6c33187651fa22a1c98f806b019632bc3dc8d652b2a0c54a61879b1751060e01480eb04fe19dc99b875b263e060c0fc927507d603cc18a87770b0a19d414c8065295a4b640a7932a87d71d6c0c19275062a00a4075827f263e1ddc33b93371912053c1f580f381e6483a1f5c06525b10b3e15387f0830700a4075827f263e1ddc1628677266e07bc33a87610eb61d9453691f7030628f42c78859108a4b2453c9595062a146a13fc6770d7103ae13f80eb01ae1dd40f780290cee1d9c3ad81f924ea0c54079920f24fe019401e91cf059e095405494cd03c64f040a68b6727161e9c42c92810aaa35142308d0084ff03ac06b80290b0a0a643ad81f924ea0c5413f931f01e6483c0328255059e4b7c23c8c80859f0c543b3806504aa4dcc05492c284ff1d6c0759275005203cc907927f007a473a079c0290b0a549a075c677005209fc167931f03de16148ca955110b61e74a7b952f14763264643806b019603ac079834b051a31ea167c073005257040f786770b0a465424d955110b61e7413f83f301124d6c7748a1300d6032c9a78e7e84ff19dc2c28029093646540f780732b820b1413f931f03de55443ba92512a5e0e3c51f427f8586198ca7f81cf0c960a2ca6f4183858a0b0c039894b2be622ec91e402984fe060c599802911e616fc2de80730eb607e493a83eb00fe01dc03d95c3156a0b3c19843eb8eb649d418a81f90eea035c33a8663241e47ec22b8b0707d62a740cf834b237e4c7c59a8ae9164654b456d43eb8eea07ac2a9858d10ae219caa98b3485eb0a9c8e942d39e124e720c1c27f005223cc039875b03f249d40c182d300fe01dc03d95c30662307c167c2090303035c2df85bd0ce219d403995bf03024894a3a82cf0d2a475c9cd42d38052060c13f920f23f6115c0538d2f1af207bc95e90790e422ea41a58cd0830700a413f818311e50656a81927e83071d6c93a831503f2035c2df85bd0ce219d43b3819500ca01fc03b807b0662060491281e328ea0b3c0a6869526e6115c93f41818b7e16f40548183054e060401282d3069906563ba875b24ea0c540fc80d70b7e16f43b3920f23f6115c0538195263e0bd4a9980b7034a46fc9e081e3041a085c0af8d9902420fac65242f58eea282a0cac1ef241e115caa8885710ce47ec3ad9275062a19d40cf81951756554c5bf419583de554442b87b30eea065213fc02901ae23cc338867700e61d84161827f05ea2adc589807f03f2483c8fd843d1d6656fc5848651166e154445e8a9f069606dc57588ad208122f659b84670326481c28f834d0d822cac0c78b1d096214d217ac27f058600a433b82f508ae119c907807f17f51fc67b3828b04fa3dd217ac67100521d6c93a88f304fe22f4198807f241e47ec21e80a703f20c540f7877701ae16fc2de8a0b14d6053c17a834b237e4d8c10687f1278a0be41668cca85eb07bc3b08bad05ea193c9c68b91173e29fe2588ef894d7324c6598b63257a0d2c3908c7c941707bc83c95770aa64a6c10848bd8eb619dcade86b98586308caa68bf087e3193c3bb929d240e216c37a946484ff0fc413f802911e61d6c93a86b90661209e0f5858d10b2215c3f787b305fe070c33d46b980fe483c8fd80a708ae1d6c93a83150eee1ae441386d700fe483c22b91fb0eb607e493a831501ae16fc2de87610ece1d9445e91bf034a4d8c0f1820d042e05340af82ff024604843f595a10d6122f69bf8c3f1541209e36b8777032607ac9bf858d10b2215c3f7888d0f66066c0e182ff041a098430090168d732b7ca808ad08b0f158cad7438f90ae219c42c888d071d0fc6039802904fe1d6c93a833100fe56fc8fd867107e20d2c34a954687e3483c22b875b24ea0c540f7955110ae219c3d98859111a1ddca97819516ca55845ad427f858600a4479827f0cee1d843ad95bd24ea2aac18a84671572575461f8a8d0a6e153429e8aad2b5e2ac21f5c1ef2aa2)) (q (ReplayFast.packedGroup 6 0x67e0b495e10f4a1db43f282f319a50656a308a0d02723af432985572b9e3f020c0c75b03ea0d6c33a867700e6270c4e08d3d247a15ec0798ca9263e570ca5e819f18321a148fd820900ee01ec0c040f38eb607d41ad8315029e4d0a036c7931e7601cc0ca95c101d609fc31a806d0662544479d831503fa19d433b80730eca03cc36b826f16de24945c38bab247a1db435b959d0df6128c5cc426f829e0d3414c80e704520b243ef91af00e656fc06b83150cea1d9c0f3813302d21e8c3f591eb041a17b4a3a82611c7609bc03c91c901861ae47ae406d8eb6544479d831503fa19d433b95bd1e0656240368b4916de3bfc3068209204501b60f381330f3a1ee405a9555184235146b3806d21151ee66988d0b17de347c3b6860d2b151e7666e8d010f3702d4aaa463581d618d20cac67504fe1e4cad381948f2700a407586ff974635d43b686b7033a34a235cc28b05123b82079cb61196232443b680f28c6b01ccadf94d302fe0e2e0a286cb03073dac0b7c28b1f8103ae0c180eb07161a1498f80732b7e1d6c1a5927501ae570401486710cea19dc33186b90c0e05bc31a92032a3d18d6a56863482df181c98f9275062a035c3b986cb2a321bfc970845706fa1e4c3e393af041a1944130816f1a311e4e64a913f19411bfea8f8d5502df01940b746b98eb60d2c93a83150ee619dc33186b9240632dc67e8c8519ca0d3c9a246b98d9646c435c86d706961dcc33b86630dfe1aec8c446ff99c633bc65a857b28cd1ae66458c832af631fa342c0732b7e1d6c1a592750ce219d40cf91fb113a524c8e74635a8ea1a549cd45858ca21f8a28ecfbd05163d9a1c5c0732b7e0e2c3ad80eb24ea0c54a8881832b821dcc33a86770eca1474303858507e618d432889951a1a48f4ac5959d1a4118d630391848c0b118c2378d0c8b0b1dcc0a286cb2a3a54645c985851941147628e80732b7e1d6c075927507160cc40c195c10c0a1d6c1a69275062a544433b87610d0a193c31a468593062dcc91e855f09624f3a31ac7730d6e51e431a86d70df6222444587eb10ce47ac39c9391041a1c7c29b947504c2471c03292f502d604cc5b5463596b2067463f4605828a1b2ca8e8cef16d2193c35b81331f8114761c5875b01d649d418a81830ee600a428e86070c0a193c6568ba70b0b053c2c2460580e600a43b9818301d61d6c93a83150716147430395bf2b8246122d1c26f28e914766428b6d19fa1b5c0a781e702661adcaae438b8eb603ac93a831503f2060cade838a87230b8c88a438b80e619d478180290cee56fc1c8838a8a37181c1f9c64f23090e46a8880d72b821dcc1618677072256241f9860727363acc22187931bad0fce59d8be501e62f5a1c8c1450d9655f4a8e956d1f590e2e1618663183a2fdc5ef864f08c61bfa0c1c773005219c433b80730ec21d9c3ad876501d6035c0fc9275062a060c1a595bf07160cc403f95a7241e47ec21e80b91d6602dc0db81a50d2a488474892f524ca3b943f8820d042e146c8f587eb11121b5ca8880d70cee1d843b386630eca04e41c883f30b7a009409381212b3e1ac228dccad192e323ca508ca687e748f4364836b06ca13f21c8cc9b1a6a330c6a686d70af628d21c5c6750eb656f41c841838eb603ac0fc927501ae00a40c1833100fe47ec75980732a2201fc8fd95b3247a56fcad3922107160fcc281c75b24ea035c3b282572b1e4d8a1f9d1fb0ce2483c21e87730cee1d843318261041a0a9c3f88133174e2d7c5c286b706a21b5c8f5857b0fda1fbc43388630e821c7c29b92f517390e2e91080732b7e1b2c8fd80a7241e115c3ad92750ee619c4331838b0c02095c342947510f6099c3e78f9305290e2e130951d054e2e3409987f083071d6c07580290cea56f40c18195892206548d441838eb656f49ba82c30ee6307435b819d17d903ae075931f058a00a433b80730eb6198ca7b851d0c02060c1a583f32b7e480c36587730a061b5c0a7901711121fac17e86d70a360b3452641838cee03ac98f94f70a3a180416286710ec2198c3b98183029e0e2c2c2d01703ce576228ec0eb263e53dc16280290cee01cc3ad866304fe0d2cadf83f324060b1428186d7058a1b2c28d8a7314ce293435d951d0ca20b349a691168a371dcc32786b71cba1bec444888b27c6219c522956f1485140e51f8a33240628dc365957a87e71dcc5348a39150a15ec36b864f148d0e2e4fa857b029e1b5c1a88773069a27fc35b86fb1112222c3f587c310ce47ac17e871f2722083416589f90a6e02a41a492f50146101a13fc0732b7e03048d141838ee628fc35b89f281e71adc0ce40eb858a0b0c0148073117e22ec9f7923d1e760cc403995c30eb603ac32e94610c9e1adc90186cb231103ae79d83150ee60b1416189ef03ce04cc0758a0f283a1adc50b40eba3c240c432e86a32a562832014c0eb03062ccc1618ab7263e03cc33b8b1300522bec3ad81f924ea035c33a80730ece09fc9ef8075295a02a40f1838b164a057c1c48119024244047d082e320410e2e98f875b24ea19d4a569511122619dc2c293590da109fe01483f301e5060e3ad80f324ea0c5407380eb005219dc14c80730cc6060c57c8b1108c209fc114931f05922b6c3ef91af18661adc59a427f95f2570455a860d041240ea0c1c0eb005219dc0c1847908ce) (ReplayFast.packedGroup 6 0x43c06c8c4a83030aec1618bbd0c9e558c5d9416b94560aec1628a0102d6289c79d83291432053c36b83150ee628b435b86fb145a193c3b0888911161fac43382fd27221ce416582cd0a6e1c7c50d8a25031e0d2497a8643262d05ae0f782c50576230446180730ec228b4327816b1446060440b83252b9627c450f858708e64e34512418185760b14516875b0cc628840c08467062a0fc41ad81f513e1060615d82c5145a193c03995bf1402288423395bb27520ca488f416b8ee6153435a93108123054436a83252b4901b6a0d86fc80cf1d6c901402980521d6c033806d02d602449018b2c812305ac3ad806d00ce00a40489203165d0246161816b0eb601b41a58067005219dc3319203012105ae039806d2b7e019c01486710d9605ac5998b2d166a05fc0ca81810ca62c1a0b5c06d0d9601ccadf8067005219c40b58b2f166e2c740ca864f0d8206020b5c2c300da1b2c039816b2b7e0d2c03380290ce219dc3318091032a4b8424895c1033e0b3c35d8180833f193c9bd4181a08e09f41448f931ea902463b98b0f156651ac5988ae70af64c7c327872101222b620b5c06d00ce00a4039816b0eb607d41ad8315069619dc3b08663122224345998b11165a27a459a8ae9247a15ec160876d0e422ad498f8adb0dae28d49a38b292b5a2c8a0b5c06d0696019c33b8663058a53b44f589df13da276498f87730af6193c35b872113ae0246849873880db019c01486750cee01cc3ad876500da544493a8315012224445998b2d153a48f40b592912b3a2c1c59186d52aae2cd20b5c06702d60246161806d2a22019c014867700e602440c0819f12262c4c54f8b37161248f428f838b1655067e3ad806d012201cc0148067058606049489275062a5444137931f033e0b2433b866315fa2b7c58586070c0a1b5c2c242c98cee198c1648a9315222a5c54a86070dae118c44842c98c9e01ccae095bf05920edc303951920861b243528390876f19dc57788fd15da48f428f8af5071754f4ad542c98a3a3d9c30382892aaa2bb2137d5c12b7e2ae428d8aa683031d6c93a83152a2219dc3318b2f12122c3c54d8ab3166248f498f864f15b20604a828af683032cc433b8b0f0ce21d8403f920f23f610f4582851f14fe2c9a048c0732b7e01b40338029028a09bc0488a9f163a04ec0c040918052019c03680732b7e09bc16180912b4e5704365814505920b3c09d8a9329d62a82167caf129d62c7a164c6cb00e63eb428e86b70c0e340a048ca8d2afa0244556426f953651ac0488b1880db01b40338029165a19dc03986712b7e2cd40b58a9d13d202b4588869901822c1c2af86531652100c1f6416b96662cd435b80732b7e2a7458d809182760e2a036c067005201cc16289e70cee277c4e895bf13da193c036869913ba157c28f89e480db27ac4f686b713a227840a286cb02763f02033c0290eb6019c0368d7303fa05ac1a58d7919a2024439092e1092234bc329920319fe137c6ab416b8052019c0368d731e760c540fe8091175204cc03989c9139648f40148d730cea19dc3ad87652b7e35e407592912b3a34bc6b293770ab6054496340eb9af2355c360838a80db019c01480730eb601b4adf80eb02d6480c137427f80aa057a137c02900ce01b407580732b7e05ac97084910d0a4c7cae0875b2a22035c0fa835b062a0d2c33a86770cc60df40ca8fb30272345c4d78ced193e356c66386510ede1c849a38d4b237e4f7c0828eed05120eda0cac1b50d3105aea8880d70eb607d41ad831506960b0c33b86630eca306c4e38d77199e4c7c91e864f0ede1c846559347059a35848df807f0da23ae405b82d51e360a2480140eb8eb601ccadf834b058a2a0c8198a8b14964c7c3278a3d059a480c53886cb02721b0488b934d1f8101b6039875b00da03ac0b595bf2522570493a831500ce544416186750cee1d940ca813316962dc44938b89175a4c7c91e864f16c656741d48b9b07121eb48ab8065078a47ec8ee912a832b1d6c0fc80732b7e4a44ae082c30cee06547d9819f83f2035c3b38eb3238a050403c91fa832b2fec5a58c2317e2147cae88c1482d703ac036806700e620fc0a2816a830301cc0b5d5bf02d657047d9416b8922569cae18fa881d703ac033806d00522e9409980732a22271c91e86771a7e0b0c60d86751aee56fc1a6864f02d633ec0c08d61075251720c0d31f0eb649d4a88867507d652b42d186d082d707e406b807f0a0647ec1308eb3059d03ae0148067174a04cc03981451aa635dcadf86cb0c9e556a036c2c500ce00a40398a8313fa04cc33b8a6d2b7e2a2c327806d0d3229942af943080db2a2c53881450d96556a033c02901d601b40c0875b03ea0d6c18a807306960a6403380e725c212443428229263e0b243ef91af24064b8424895c10cee198c365817f06fa05ac09c8c9d198a34dc6ac8d1506a21b5c390857b0eda48ca0b5c17f25c2124433b82990cc606540b58d591a620dbc8a1416b82fe1db413786d7029e067c37d81c1112622243d587eb27c605ac8f58cc5197e389489f426f993a32443298840832b339c65c8d01190e15ec1a7872105e61db43f4406781d601b4331875b0cee01ccadf8029030207d41ad831524061b2c0bf8195263e05fc137813914de32744d58d371352356468a835100cd09be34c81b51f6d))) (q (q (ReplayFast.packedGroup 6 0x1ede3b087652ad51eb63b3812129651eae080928e8f4b0634a7847a383f60364247810c879320741e4479d8bee0ec238dc71b0a691e4ea7e8f688f0b1a9416c473381b2113a38dc533096615c231ad4e11f660b8c31a40f380be03ca37fc3252ba91b46a9086830d024612342ca052075198e18a92748c6b443433f910e8c0b2de424945ed8bba57022d1c5df2b8116163bb95228a3b074ca6044e98b4a13a228dc6bb0d6e2c7a281c1d32bb513a62d3867889bf156c2a48d2289bb17443c740f38ec21d9c3ad80f28947190420344038ece0fce04b809503c50fc69e080c087d71d9c15382a9188d0e2e94a935a86a71d9c1378ce123e10cf602384e924a50b26092833d05a9017602e83ac852b3a6c742419d8c8609da0c0c09f03c503ce7b2822680cf4624175903c805300a403380f3154654fa079c02900ce06743ad81812b7a03cc3ad9275062a198c14a8ac9159a2aec36b859908ae12445608abf0c0e224214ac75b24ea0c5415d8adb166a1b5c35b876d160e194c26e87410e72156c390878481e7019c01480f3033b2ccc15d8aca81e71d6c0c08067005256f433180f3069606745648acd158e2af455d87730d6e193c2ba8a2e833b0d4c15d8adb165a2cd457486d7059a15d43ba82690e424232079c0732b7e1d6c0c08067005256f493a831501e6115c14a85b70c861b240ce868105760b2435b8acc81e703cc5648acd158e53a454740f385762b6c5968b35153a03cc583429580e656fc3ad818100ce00a4ade9275062a07e4331933b1d86067434082bb2a762b1c0b58467158506763ad818100ce49d418a8b2d166a575454e40f38aa2194c3b881eb253a02d49d69509257a215c177874b0f9e0a5414d882681d70744987406787160adc033802900e61d84adf80eb1842307c35b80f3069609bc5e893e917de0b2444e82690d921b2c0db90990b0e151460940f387160adc0338c1f18421adc3b68b49033a2fba075c02901d60d2c13780732b7e551a075c75b030207e493a831500e656fc1c5806701e635e45d4813301d60facae68d7287d734bc2ad82112ba21ec48e68d6f104a115c24792eb1a8503ce3ad8181069a56f403995bf005203cc94895c1201e16bc2db864307d61d6cade81f9113a0fc4087826101aa089a1f8c76100f203f4a72905c87db13dc27f86a30d910fae44e810504c24dc411343b79f6a0a047b9438b8052019c62880732b7e0e2c5aa8c750eb631dc32980f3069609bc35b950705910e2e033802918ee019c014838b18e90e460e9931a830306041c882b9057627a20cfc555277e067c3fe828d0f6e3cd21c8c029030227541628ac8830300a403381812969067e9df91a727b90606033818105722a2435b876d01e600a43ad839103260d2c901819f04de292436582691bd90e460338a890d6e1db401493b7033a298a0c0c02901e606043ad80671e760c5463b8a29185a1db40f686d7029e5694630838b24064eda1c5c6b70eda0674628418181e63cec0148329140105ae06c807f2a1503ce0c0816b056e019c01480730eb65124adf8c192b7a32a41c5834b01e609bc6668269244237aa1c5c0670dfd06060c0816b00ce00a41c5438f8d6e1dd4920438b8eea07bc2ba82b706a601cc3ad86632b7e067c93a831507160d2c137838f2b7a0e446588cd30dae053ca9789e3146a569442c8d711ab24a042b1871b1a621094a8d43918cc61adca2f8c910eea07bc2ba86d713c6218c3908cbe871f308435b945f17dd0e2e93a83150eea07bc2ba82b706a62eac5a486b72b7a2d84a9986d7029e278caf084570df647543e8885910c6222403292810e661fac08891eb1ee2029c14d82e30529067e15c83530eb6198c4fd8a8914020c940fa834b06b62924194872128f6522451d418182d6019c0cf8180859f029c8b2419f8eb649d418a877503de04ccae295230aa634c20c0c2b900ce1dd40f78a89064a57120b5c02900ce05ac3ad9275062a31bc63b86b728be31420b5c32500ce00a4331816b0302067a0e7c14f0dae07bc35b952f01e247520cfcc6f16aa31dc616857503de1dd41a583510dae30e439089e310c506562aa8f5f25f505ae3ad816b030331bcaea8c7682d72d5450081f506520d6a033c02902d60aec16180730ec21d6c33195bf03022eec63c81f90c9e1dbc0ca8c71033e314c0338b570ab60844ae887b71f7231b20cfc02918f2318cab986cb039d065693a95bd185e053c18a8c790ede51f4631819516ae314c23980b5141506563b7834b18761c849a38c691f1a31b49b691a726a106060c0875b005205ac93a831500e656fc15d8663032a56f40cf8c3118aa19449488fbf1891067e3ad802902d649d403995bf03020654ade83150ee60aec331864f033e4a44ae086b707e60b3c303834b0aca309424793c6859f1dcc35b83f30c0e2d3c0ce8c3c833f00a433186cb0d6e39740cf81cf839e0d2c13782c9a13a09f4823426f8c8609d20e7c14502723f020cfc6b71852313436b819d0df62d44444834b27c630d20cac75b0586570c221929122a646120c0c0290eb605ac93a83150ee60aec1618181176e31ccade8c2b0dae053c35b86fb11121fac17e8c370696557c5a941818eb605ac0fc9275062a0aec33181812b7a0654aba847318a906560f787730c9e0e3cab181cf2aa230f422b846700fe) (ReplayFast.packedGroup 6 0x15dc2bc86930996157442784a48abb15dc2ba8735099615721bbc09b004902860508e0c8357026401240a18bb60ecc2d685ab0b5217142d2857307860ed461e8c491b1a386c6e7948300b200ec42f8e3716b602841bb91e5098e13546e0924f1c8600fc08f8523004a03740f181ab24dd02862d28b5b00b216b42d585770ae615d440288110c6638a422382ef1b8200fc08f802501420ffc0f18d2303f6020a42fc5770af2133c3498c4710bd312e39a855c9893176c7264c47a46e129261ec4211c9930ee04a809b0f9118ce2bd85770c660fd21c9c57b0af20e4a047c08f07ed30de2bd857524ce30ce4048482972715ec2ba8b928a0b310c982850498631784a0a416b83f205aa617c6e50ed11b4e369876505fe08341594c2b83da01a48ed4bdb80c62f6a612c00d286d2ffe007801d017d00de01b822697fb16e42d5865e97572eac17782e51f152f6e2ff83ac952f41a454b4bad8dd2145238ec3430e392eae7ad82e71ff118ae2d785a70c552e9635482d697473d641738fe2935f26bc4d886bb139d26be36086b7135d1aae15782b101be0892353c6ab0d4e1da25cfcd190d6e345a5cdc5e307012e6679f8f511e66515c7a34b93a4ce20242404b8d8bea0892404c83110112e26350869f0ed12e1e12b926096e707a4056819a96d71c7c2a0873696d304f409f913a8547034415146e18dc21b7c2e14b678cd211ac3454b658dc61c3a5b1c39b1e82077c2294b618ef649d2472c1ed11c92d7e3bb81f108fe163a5adc50900c20eba55fc6e30a292ac675290e7078a42e211dcab1157e091c11d8fc296272c4c5ed4b598bf61da25abd1250c492c96592862c967f55f459f4b538bc60e0a2cac7790b292d3e9f080252276015c1594b3f980a1b046114b31845608fc82f4b2f84060ad2595c2e31f31078627f81e109ed2ca68b1918b0a3245f24a5c77312952c9612e85f50c49293652690b894f329e485d90f109b63e0a558d0af15623f92589cc050c0e300a57ec1e9015a45821bfc04706fd260e3b9847913052bd63ab875f0e1d001e0038e4a95e71de48e64af1809e19fc2e3824f0bd20efca144aef8bc6195a557c367155d2bae305868886130484184462f857e18ba573c2bb251117462ec85d0949706cc52549eb8c9627aa256c6e709592b8618f8f7095bf1b9c8c84ad98c86486256bc7792521161e393858695a717fc738443d8c8210f2561c5db28b5270e4e18c42957f415c1168ff0957710fc7204ab18462412a557c5f70b852a2e7948a8b084210a42078f2695432a84555caab084210a478e4aab9e3e10bc88c4aa1a23a446c2118f2282cf07bc0b34a9f801a0054043440d883e103485a4a9b8bde177c3144a8b95161044211913295173cc42058f3c88b32a2c8cb845908c2342a00bc00f002e021a54bcfed21ce08c48294a938bb6196a548cfed151b43ac1778f809517465c22c8d2888db00fc8ae4459a32e11b422c8d3c950b1d843b2851703b214c253fcef100e329fc239807094f329e47c484d51ef129e626c84d7218127e64fc8a789507035c0844a298eee4a1c3454235846a28a2302c11122ca147430249f993f23f641438ef294ff2fb42338be694f342547a58283207929ce0f7909094e318343058d56921f243c66e405180a24742536cd151a26119c6824235846a3a3c5ff45d18ba2172c8214a6b8b9a174c2ec914894cf43dc26d8f8689bb108426e4a65a0ea0a148744a4da1d6136c7c04a4b808613949374a479d52091c73a4a459ef63e0c7bc94571efd290e006943a947f3aac51ece75050a3a4a51ccea520a608bc7f64a37a18a42e41dc8ea493e727cc86b4a35a1ba0a148394a2fa18a3a941df90e694533a94873823d20a5289e2ed8628944b025c0614a218a0603ac0878b7900b9287e7528fed0492439a48ac91519b5286650c846d08f2263a50cc98b08de2702507cec7205a08bc8334a0b8cde10243994a0588b6339a4ffc60d0c1634ba484c9091d2a3a641e08e969213421c1e3890893fb39947358e8493f30a1478049f58ba6171c81d49f39d4a0f0c85c49f19ec6058480349efa282462426791768ffb081c3fe49ed809e013482644c38d5e130a4f5c5d10bad279e85f90cb07723aaa406c80d05163d14144880c93cb3fac1478f0e8b3b43a486290e721ae433c33e859c93c743ac7f682eb2159277e3b2959b0a1e12d491e49db881e108485a49cba0de0a147f349c79fd20a1483846798c8619e24e1c777250926de3ea82a0935714fc68849a9801e007406149839886181c942494b8c0e1a3248ace5f19f1244e7888fed050641d2487c46719a9242e85690e70dea43aa484c3c3211123f63bb928c907b04d441e48f990ee1a1a479c1d303be042a461c36706ca0f9245ec12909f506660cc873c91730dac00883650046050427b471ba3fe15b20c5c18b0e350bce3f382f2915b15442c647ff869e1b5c18d82cd0eaa1fcc3ff88ab9f4a070c19b48918d6a15349a448819e5a44c44408431085a44ca431c6c909f521862ac92ac90830994182826088bf117c69e483f8d061a048c748278d963eda40ec1f12aa11ff63d680248fe31dd44db47e9a85e4482261c12909851f9601e80828fc72b1c59682bf13cd1f7e455948709ed1f1e007801d01791f0e24c83e08f770d6c0e983108f7340b47d382ef22dd)) (q (ReplayFast.packedGroup 6 0x57a4ae0825b0e210fde1fb859e990b17cc7244c8380120e0463fce0d07863632409c1d903be204c29a43f79012115c63d83f70eca1d8422293d70a250fde22b8c7b074a0d9c404803b0aea0fdc0ef87c918fe1494418800f1302262c1c084f51903269c1b78e0c98ff0234724845718f60fdc28683a50ae61da43bd803b0c4930f661e8e0c87ef115c63d83a506ce202401d85750a261d7c3738c7d0f920ff42e1898114be115c63d803b0a2620241ff83fd0ebe31f41b38e510aea0cf4007898b070211c446e8c7f030e149c27a89a707ee30ca63fc57303f2078a63ec1db088e14d263dc5110a1e077c3b2845298f357047244c73863e467a53ecaf30dc6577a52fc08d1c91202622b85991011294652f8cf514a2336252fcc7314fa11bc52f4c7388e211f46924a5188ee2942638c37d1c1920262ba8577101231ae2658cf2901315d42bb857b1a76115c404936718d615e46ae9129194e348c6b4847714f6036422987651416145447980f300fe30441078ddc98db1f24634c0d914f631562388d22986730cc70584db1b7d30ce2678c329897113422787651893077c28b4c478af215d46af85790aea115c3998a75186f11dc68e4c3389a636e2525c44d089e1d849904a198a5a14bc3b0932c906f063c96644118aea15ec5c284c7161e20dc09a8e091b7210440a180431b4121ce4c088dd08e2262a426ce2f0816384a41bc41f099e108c20584db1c5a368c6de8a4b1c4d1ede3db844c90631c9c39585c2905b136c26c8e1080db1d4c0e081cb0e9201b240fce21076a384a3c3c0d908a51ca60238382894b013c25287870729167e2bc85751a3a33c42378d5e8997348c2378d68890f1d4c0e081cb0e924762242c765088a145a240c3c31b250fde1c9833d0cc2050c28b811d0be61ac42e14393801e00840a143859432260219ec5f10dce170a046c81f186619f4300803b0af615d422b808d090e0fdc24284cb1c860e141c9881510621204214833d1c190e167038e1709c20e141be804107cd132e243867d0af615d42128481105a1e044398e1a890b02342438e51103e30cc70684cb090a390a243c3bb1c350236728881f1866023470684871c86132e21284cb1c6d121e046803b090a0ecc1e38728890b207c33e803b1ca215ec2ba83f71c6e38a49418dc109a6129441b882f0902121c21480e71b4e06dc022809b0179023640f8c330076383404684250852390c19ec59f1b4d023619e881f1866383401d808d1b4e1214721859f89c200ca242ce51103e30cc70680450cfa00ec2bd8575186e2134417848107660e02046ce51103e30cc706867d007615ec2ba859f1b1a498c26384e11c86312c426882f011a12122cfce51103e17241e3859f1b9d30de4288c4a867b207c6198e0d00760cf2619c67d078210845c98dce800715ec2bb800290e70eec1c9485f81c20092429c7790b21214626c8dc08c7b18f42e1481f8cba3932405c0350096207c1b943fb8af615dc049863707f520262bd85770af215d46ae839b1a751ca69fd8d8c8b3f092433e857b0aea1204417883310e621bc30a860f0d6e167c32a43f78af615d42078633090220bc410403b87ee00ea2e2c77916c90fde1fb8df30516373a241c059079e021a1fbc5e31c990dd62148da686e31584760403b807638320d9c57b0aee15d43418481105a20cc408886f07ea167ca1240a1883e395a047c57b0aea108433e8480811b03bc6f94003902a1e04411880507ee000c1b9403b8076180432e85e6809715ec2bb808e8077394405085a9009639242ed8809100a0dc4408808d1b2a360421086330076217c6c38d890a4231c41778d7e811b201c41788051022169c2e2857b0aea00bc1ba808d084218cc24180ed036636746e594011b9106ce0738805102218cc2e2802f06ea16a42d3828505de06cc6d287291b3506ce0d98dbd280236fa0d9c1b3013602646f2472998da368a0d9c1b30e5120262e28809005e214c1ba9227189120266ca8d810076489a1b8c80b10a20dc46ca8d9108421354625437186e213547214371901621442e283710842312c40480f11bed0dc62e2802f06ea02366238c49186e03c46fc404b9ca20284724808d084216a42e2857b0af230cc025805918d20dc4402880b0f02204441a8851072a18cc2528c4b1c32385c70f8c6d18a931c6272924e98d3023421085a9099e31a4402881118aa18cc6384c698842499c6e74c339866315401f8c6898e3131c26a8e431c6e50e47144c6d89ca50e2634c0810c42020a62ac08d084215ec2ba8c551b664794403882f09021a046e34c4b8aee15d46254c55811a10845c9868105de36d2046c5c5188e00ec1ba8c4924ce201440887811c92176c71f8c55011a0bbc6e2408d8b5a16ac2bd8577007e047c012808d07ee38c404d80a31b5e0a0c6f54c558af615e40258059072a388a624c41f18a90dd62678374988f31246e94c3381ce31a426a84cf1866108461b8dce9867039c2e2857b0aea311c62a8c3306e53156211840b18a931a607385c51012108c20f84210816311c62a837586ea48dc2524c558b4e31542ed8dab1caa38bca008e3c98ab395c6d78e31280238fa252c5770af21a4c2524c478076311c624c5db1ba920262bd8575090620241b84c478076374a050c0a116b73834427c3c11c9115760818b788997) (q (ReplayFast.packedGroup 6 0x1d9463d8513088a204a19ec66f0ce61d942638457001e080cacc833d24a60e5494792b7239a1f1c0e995bf0a2a11145454395840619dc33980030aea115c4e0895b12d20e1423b839b07be23741f0890700fe48344a0831d041e376219ec57508ae0cf40e991cd13150cf63b285751e820b4622b898b131e25f4947847d119d066641887690f921b9c1fe85c282eb103c2108e08811b1d6c3ac8b62807716c42da83a51911000e95a8e5107ee000c01d808d073615e42ba86c11ac5023622b80031ca22024046803b0a4e0fdc226844f0eca077c7a08c468077023400183f7101200ec72885790aea115c1ca833d06ce0e6c1cf839d1366351c41884f509f631f429b8563025a358c68e8b9707ea0ff41ff84450b8605d435886e10d6e35820bac5750af226cc590812d0e9e15cc0e381c10e920b2c08e8175004a332401f804305a222a465186b7063222640cc870d15550fd62bc85751366070441b87c919921d9440b958502e90cf61ca8003101215e42ba845718f6351c19e83ff229d0cf6404845700760fdc001808d07be0f842ba857918f626d44d984fb07ea1c9c27a8563172e34746b1803f26ce319c19e84530eca357c3588477023a4c6453a433d8af215d406c833d14e90fd601f8817089a114c1fe80d901c2170c30d8080872b023400183f7101200ec2b985790aea115c1b583f507c20e544d98d47096612c440b844d08a60ffc295852103aa4c5427f43f586d6000c1fb8809007615e42ba845707360e744d98d47106212c440b85c307fa470c3e48c6703b6036429983f50ac6358c68e8b97067b18bc6af408d80060fdc404803b0af215d422b8365067a0234252839b073e26cc6a384b309620dec012881707fe03743e444a586ca15e42ba83951366351c25984b106f6138440b8a4b08a60ffc42f4395896a12ac4d38c88811b0cf41fb83b3011a39442bd8579072a39241e68d8d1c6e129470d439587b6392219ec33d1ca200ec4048003072a0d941fb808d08ae39241e6844d0e66113c3b283f503be3d042bc8575186e357a1fac5790aea237453a839b096a322219ece5100762024001839508ae0cf49418a18872b131c929804710a2390c290833d9b82134c71b400387ee2024046803b0af615e42ba84571a72265c4cc8003067a20b452f83950066202a1cac33d07ee297c1e6857b0aea00ec04688090af234e44cb899900061aec1d9857710621af425a85c30c62386c6c68e29009e0e5440a882307ea0fec2078de70c7e393235ec53503b21af428846bb867a15ec2ba8999132e15e469c83f71012023401d86bb1a6a20b61bd859f0d7b0f3472446bb811a392401d833d098e49f4001857b0aea26644cb85791a720fdc4048e5108ae1af440592ab0d75202e2bc85750af634e492c861b11e62c3c5fb8a6900d2363235ec03b07ee0cf41e684c724fa000c2bd85750af234e422b851111e629a46c680ed1b4d1aee25b84b50a42170c2008025008e214472145279c1a133c26a8e370a42390a19ec57b0aea394401d880900060fdc22b83e907c217cc19e8d350d823502208cbf70c4634fa19ec5750af6265c4cc88310af234e40e09257095613d427d8f8d192e14dc0968b851a820cf441b86ba867b15ec2ba8d41132e266441885791a723e345c2812d0a6e495c64b84ab0382471c293833d080e16dc208800d05b20d2435dcead198110462bd85751332265c2bc8d390cc2144c37186b71a7d0cf62ba857b132e266441885791a723e34052c00b2931000e2bd85751332265c2bc8d3907ee2024046803b1906000c25584fb007e34242cf83d51c26213421084231cb650646d540039ca200ec046880907ee320c2bd85751332265c2bc8d390ae634d47249483014a000c288850f186607640e98157067a14d42009314800715e42ba857b1a72202469a8e5100760fdc6418997076615cc22b912907be325c052800300f601f401f803d14d22c3c5fb924b10a23dbc18e8e43041e148462c89df1a821ad435e8d3f0e1a34f47028e031b3e11dc40540039ca200ec40483f70af615d469a808d1906115c1ef80a50af234e48948c97096a26644cb86bb03b219845878003105a14cc20085c30c2e34fc0adc31f00d902962bd85751332265c4188d410c2e3202001c5790aea15ec69c8999132e34d435d866102b6077c0ec8e51007620241fb8c8308ae0f7c89484b5096e14846a086b50d7a34fc30b86230b863bbc0408003016e3424545863f0149000e2bd8575161e34d41fb83b31ca215e45c28143082204d47b78db91b7a36ec00191ec8d7739442bc85750af634e455f86bb1a7d320e2bd85751332265c2bc8d39079e01042cf925299031ad469f459f89562b7c9c085110ebe1ba40ec86610b86100429a43f7807615ec2ba83f719ca167c1dec3b527f6386c1de8d8c8b3f167c0468c848b3f15d42bd83f719ca00ec1d693df19050fde404803b0aea115c1fb836b0b3e12d46408981102e32241d285c307fa1f2406c8c8b94a633e423b8cda9913205c226845307fa077c5d685c299030fdc404859f095600ec640837d076b38341da8e1a99030fdc404859f096a12ac1b5803b0aea0e9464483fd06fa170c640898a9913167c1fb8809095600ec1be8a5f08ae167c1d283f70a0e00ec70683c31b1a32243e481d50c4a4eac3144c898eb6) (ReplayFast.packedGroup 6 0x144c0ef87c90c8a1da2050c175256a15dc2ba80a1022e0e6c635439d800617941ce411782ea000c22b81170d4631ea08bc4570aee4ad42ba80a1137a26ec0ba804b1a9a0e7c40b845303be045c0018c7b175a139c0cc836f1a450e7e00185770aea115c2f285dd011e0f7c6794117a56a15d42bb80a1137626f40ba800308ae0e9c08b8c4b089a1a8c40b4117a56a02841d381170aee012c2ba8d4d02ea000c35987530ae607040e58749073633cc1cf86c30d3e35ac5938325211e0f1c63c8768873f4ad405083a70aea15dc4dd89bd102e0e7a1d3c5770aea0fd4691439f8aea028495a857702ea0e6c679845718d9045e95a85750aee02840ba84570ec21d8c3e48c6919e502860ba92b50096000c2ba845701422864525836b0d4612ac283839b074a269c674811709521f2208bc0030cde2abc08b839d8bba2d6a050c175256a012c00185730aea02840ed8449088e2e24254875f0dd214c425589a70a4e344a050c3fd02ea4ad4001857508ae02841ce875f0ec21a84229839b073e003c2d6898b0702197c1d3439f86d2000c2ba85c3033217942ee83a709d50e7622b817501420da495a804b000615cc2ba8485073a0e6c2298a85095614ac4d38d13073e14921cec573000605d4242845701420ff41b492b5009615d42c885290b8617941ce836f1a2514a695a804b0aea003c2d685288b2315cc0018175090a115c05092b5009615d42f08199001e14a64d3838107391216351853103b212145c4439d82ea4ad400185730aea115c255853103b212145c4845307360e742f085dd06de13ae5ad8cda873b05d422b8453073602841fe8369256a15d41c285c282eb4ad42bc85751ac64ad42bc85751abe13ac0258d470aee357400184571a3a11dc53a80d9073a28642738174873b4ad402585750af2351c27585291abe34741ce89b3136a15dc6ae80030ae60ff4222889f06de17945c485c28a5315d42bc8d5f1a3a11dc53a80d90c9a15dc6ae800308ae1ccc22983fd0ec2227c1b78e5709ce156c7628b96873b15d42bc84570ce63474237847719e229d41ce87868a4b20c42e183fd0a6513ae95a85790aea012c6a385771aba34746b1800309da14dc4d989b50d661d3c3a48d5f0c9a11bc23b873719e229d445080d9111a05d41fe816b181213ac44c86c30d8a1b8440b920b074d13ae3a987490c12198c37c44c9826a06ca252c429084638521ffc3ff1c99112e35086a31d890cf63268e4c8367000c6e284290842366c9fe8db880974ad402585790aea2c8402592b50aea15e46b18579256a15d4025800302720cf45cb85771aba131c0d986cf0d421a8c2258ec52b7e34746af864d036a37120d9c0030af215d42f285e10bba357c0d98e151b8a13ac0da8e3f0992395a225c57317110cf62bc85750d661d3c0e381c10e920e546b1421b8be64ffa025c457009607540ef80d9067a086c8e685770aea29ec6b5844b18aa33ca225c6e31e81086e19e804b03be131c00185770aea115c378821b089633cc1cd859125ce3d02240c3df27ce0f9a225c33d0096086c2bb857518d1086e02581d504350fee1fd84811c250cf602581d508ae473402585730006112c5c480d90aea115c25484d3089a0da42528873067a3222252c04b089612a4292845709a6113429083fd0dd21b8c2b98003171215d429484a50b2317942ee83de8a53131c00185270b5a1b32293c3690006115c1cf8c88884f000c721841f084e38346d385e524f914962258457009612a463d84d38ebe141c63e44a981b2077c2b984570ed212a41b383a5088e0e6c2ba887310620fd46ef8cda8953145c294844c8897012c0ef8765089614521fdc3c1078e36121cfc1990bca0dbe1b7839e87ef284423b8c18874f15cc1b787690a4a0e7e70884211cad05d622b87c902ea0fd4adf839e872b1564991886086df107c2128e1485a310845c941178bca0e0c00785c2814319cc1d28452811f207c1e083bb1c0d012e00185770af215d422b80a106de1d943378677011e1a4435286a318f6144c1cd844503a647346798d6908de38a471b8dfd022e12a441c882307f6012c6f394a71b4d023e3b2959b0cde131c001882907360e9c222808f0bca0e0c0078aae811f000c2bb82d1102e17842ee83f51c9a2d6c04783f719e90dbe050845708a60e6c2bb845706de4a3c528436f8aee15d463542d18aee15d422b800f12fe26ec63f928f01050ad62f2837c83330da42f0863c8143131c00185730aea115c05087c908a60da41fe839b074a0cf41be819905a239345c485c324aa080c15a836f1bc6376c1ca895b053637ba1cac5910a4229f4a0b436f8aea115c1b7859913010b46050845708a60e6c19e819908420e520ccc45708a60e941cd87c906d215cc0cc857505a112961b486a30a42170c2c8898a872b114c1cd84c718e10cf600185e51c1a000c2f08e4d0bba10844278cdd036719f472440a1800615d422b8395067a17942f085dd036614842228591076a0f7c67c8cdb07fe028470a43ff88420fde33e8e12867b000c22b83950d461d94acd866f0ce60cf42e141b3800617942ee83f503663834047c84f011e18cc7178dc90cfa2e4a047c811100a2084417808f24ce374a0d9c3f5000617742f085e51c62385472d8dd5078206cc6fc43f5800617842f28175073f38c42058e14872b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14dc99741658aea15ec4cb89990b8615e469c85771a7612ac8f08c970c0220c4359874f0e92059469f93a51112222c3f5886715c205d40c782cd198105d64cc8997106214c429b873b1a81059625585730dc647fc0ec91df0c8214d20a1c04b007615ec2bb85751a7626644cb85791a7201b415a83a1106202845c2800302861b8c0ba84ab0d8647fc0ec8b0f026614d4298819909e205920bac57b0aea00ec69a80a1170a000c359874f038e07043a48b0f072a35020b2c1b31a11050e2bc85750af600ec69c804b000605940a181d902ea1b320adc57b0aea34d469f85791a721acc3a981c103961d24ae9831502b6325c99291e882eb1a8c34f85128287012c01d857b0aee15d469d8999132e15e469c806d056a0e8441881750a6a050c005816500064c1c2034175800605940259580828715ec2ba803b02ca34d402585771a7626644cb85791a7201b415a83a110620e8c0508b85000605d435184b70b86009468484010a662c3c0a19417099105d601d857b0aee15d469d85791a72265c4cc804b00da0ad41d0883102ca02842b8853082cb00ec2bd8575161e15e42ba857b007634e40b284ad00961b2400141658aea15ec01d85791a720ad42bb8d3b0956478464b815b009626644cb806d074220c41d180a1170a000c359874f0382072c3a4845703b2055c29885350a6e13b41f48d091a82019416881750e6e22843d3816485a300f41bb42b58aea15ec01d8ce505a20cf415a8002867b15d401d857b19ca012c2bc8d390aee34ec0018457095613b470e93fb23ba23cc958933f23fd01b6025857b0aea00ec03683bd19c901b601d80a10096000c22b806d0af615d42bb8d3b0af234e44cb899906de34d48948c97170a1acc3a981c103961d24587833d02b6574c69f436f86f6167a19ec5750af615e469c9129192e2c3c0ad8b850aee34ec3718abf2702055c69a8135067a36dc3858480867b011c0a1415b862a0c7c0ad8d3f0dc6045e3bd871480db012c01d857b0aee15d469d8999132e02845c2845707be045c41883e100ca15e469c9129192e18040018b0f02b601b437184871a7d01b62bd8575161e18045c285791a7215dc69d85730a2a4e040e981df1a6a04d40368d3f0e16477c2368db682b70c7c18e8410822f15ec2ba85791a7244a464b86010aee34ec374861727022c3c69f8d35026a056a050c0a10b620cf2050c0a1022e15ec2ba803b0aee34ec684804b1332265c00188310b861a8ca27915b02ea197c72640a18aea00ec2bd85771a7602842b1804b000616dc367433d8af615d401d80030aee34ec050804b0ac61b3a168c03b18fe2d6ca4183b482eb10a42108da0822f012c01d857b0aee15d469d80a10ac6494c020800b00060ad49fe8d091332265c22b8117106205d4a2a92e5289d05d61ba8e4c822f15ec2ba85791a720e8440584808143045c025857b0aea00ec4cc89970af234e42bb8d3b0142477402292531f1a167c1d088308143000c08b91b30af615d401d85771a76061c0504117800600ec2bd85770aea34ec2258187009626644cb8d0906de023c2d7889e814307d40dc408f90620664299404b811e012c1d980030bba17842f285a7007615ec2ba915b0142342400185e10bca1292050cdaf1b5636746d0867d05a1023e01d857b0aea0fd4684404b800617742f285a5007615ec2ba8ce5011e4f7c1fd403b80760e7400185dd0bc21794025833d08ae023408b857519f20ffc66d403b80961d6419e959b08ae023408b817501421d6c2ba803b070a170c1fe87c901b2377c645433d867a15e408b8575136626d40ba80a100961d6c22b8d1d1abe11dc2378a7519e20364960433d822e15e42ba80030bc2179461e8d1c82eb012c2bb85790aea115c08b8d5d02ea02346794175822e15dc2ba84ca822f1df402540a180961df42ba81170aee115c02587590eb6000c35185791aba02841cd8cf30b6e348c2388a7b01b21f24204875908ae0e44289411780061a8c025875b0eae115c1cf8117279e14c476281d103b205d4213833d00961d5c00186a3022e14c40ec87590af215d42898d1c867b012c22b875700061a8c08b853103a2164a0bac4570b26000c35287590af215d42568d631a3a2e5c664855b1c020b346518357061d045e00185b70aea045c2af84f109da158c0ba8b7d160a04cc6e04175987a227c0014117822e05d419e439f889a31f43e4433d8af215d46af8d630b5216dc68e8657067905d602580030ef21b2a08bc04b00061a8c3ad875908ae02841cd877d00060ad42db875b0eae15cc2ba86cb113e477c5ad8cf919fa0cf466d40a19892114a025c00308ae012c95a81750142045c351869f073e312c1cd83a51026144a1d2c0030b5215dc2b985751a9a33cc27686c317122d6c3008c78873f000c08b86a302ea15cc22b8b89088a31ea08bc175256a000c2ba8457073e17942ee839d022e0fd49808cda822f115c001839f0bc20e7408b80a102ea4ad402585750a4231ec1cd8ce919b613c42b181b316da04cc57b439f88ae05d408b83a5256a012c2b98575073e269c2558c7b07360e121d2c36b06d20d9c3db439f902e00ec64488310b860ff43e484d30ed1045e0508175256a012c00185770ae615d422b89bd1a9a26ec27184ed18f60e6c1d28cf316b60e7440b85c3022e1d7c3718b56822f) (ReplayFast.packedGroup 6 0x1b4425484b7084240f41448f4b0356551a210c5cb090a0a2c210828d1f923bcc000829b03563f62211c5fb0dc60ec201ac423006a0dca25bc4b7079e450225bc3cf05160a347e383cf1e5606ae102805906ce00f40d544a987aa12a41459184895b09f484d44a987aa40ea252c1f90219121eac98028877b0ef47a983bd090e3d0a08bc9e906320c9451d8a870dca045a243c3bd08423cba242c3d5152d08de242823704863f32242d043045641b2237c5210ad911b629084fa8317062c2b6444980e656fa223c4f1299d111611b8ef6884f3e3c05f441f81b2034c203440186ce0e840ab85130972170a1d2c34f1f8a08dc804434f84862cc219ecf8f01850ce62cc8c18849b3e3c5a7423f849a08fc81d43379e420a2480342ff82a2418c9e942fb81ae0aca17cc6e30a250bc632884730aa628a2167c06d16c90b2e376954e857b42a41718f8882df0af4171816f1f110af6854828b222d0a8e1d2901c853f14842614287a1ee3c64143907a853b0b349a893b926710a5e19e9212852716c42d4862484db13bc1bf426b87ae491a134c14f0f5e2b82129c54922c1083e91a86c8838713cc0a24007800e2e220dfc58125d906f627681bb8bca494a07dc50d076103d607a81bf01f505e60678b2d160a117458740cfa8de033a0a6c415107502ae1048e7480a302ac02880c1163602ac4f082c500a22a640568b010ca24d7a059c2e71fe902ae0fc81790156099c06b82b10eb60d6c059802902e62c740288b1f0d96146c1a6814d21e206ec7fa4179958a02cc58e8b1f0d961adc0bc41bb80a205147c4828304120b8c78c8aad2152290c19491fd0ade0b6441b85b722b505e658f8b1b0c9e0aec32e90f681672c7c58d93c3155a0824055826703f2193c1618b61062a0cac56a817911461f4c14b80a701662b1406b947523f6015c2fc40b3841e02ca0bccad5062a2ab4161864f0ede08240288a99029a02ac13381f927ba1cf45c08ae50e961c6458b857f031e0d241658335158a083c17d87ed0f9e4a5c58040b38cd60b0c32788a11136228c3e587d50fa621dc12982a3052e1efc0328b0d014e115c90f40ab83f202ac79b8b1d0d962c7c35b80b3158a07e40288a9902f23cec58c8b1b29d2193c15d845721ee41ec31f933a82f30ce405540b3963e02ac0fc931f1e6e2c7436586b7053902ae58f814d16361dbc56a81f900a22a6448089050c9e02cc16182bb155a2b149e180d7163a00a436b831b02ea1adc1598ae5041a1ed43a088a10fde0bfc0de81c30156066c3d282ce829b01440a68a9881672b5458d80b3155a193c0288a990ede0c5c10482930fa21f343e987ef0faa1fd445192e315ca053439e874b057a2b140288a990ede193c0a68b81162e15fc0fc8145155a08240bc953d066a0cec5d1417980a22a649c8814d8a6e155434c8b18816701449e18b1d0166051436586b702ea3e2483d8ae505c60cec85440b3963a1adc3658ff4815705340a98b1503c501460fa834f163a4eac556805105862c6a028cb1f069e2c740fa93ab155a1dec1ad83151e6e2b541a58ae5059a02cc5628721041209a4133826b04da05cc586829f066e4d440e281c3037605c40bc8b170afe0cd44f08b1b0af60b34481876f0c9e19a42008b67110a21f4441887901561f9c3f7882b27c60bc417c87450db21b6c35f8050866b035ca3a82b103c619d4777429f963e0d3c58e81f527562ab43bd835b062a3cdc56a834b15ca0b340598ac504d2099c0b98b0d04121fec3e9887716361dbc327866916ce0a5c3df89e1014e115c9164269963e0d3c58e81f527562ab479b8ad506962b94166872104120cd43fd87d30526194c58040b38e420adc107826901660cd43a887fb0fb60a7a208c5a50b621b3a200c47716010d3e58f834f15aa05d41a58ae4869f100458f86b70de21b2c3b68f3b06962c645728b1b0aea0d3c390864f0e72228c433887708222ab498f8ac50cd60aec43286870de642ca208c323058642ca200cb1f0d6e1bc4365833986520a76556820916360b0c7fa40b38e4209a405981c503920ce49dc82fe830309cc04e8180816709a4390829d0fb21f5c3f787f701660bfa1ffc22d045e3a7a1fec32b0dca1c521fdc321064a2fc21facb9f0d8255e21dec3bd084610bc8b943bda29210a489b43b5aa86078a1d4c5ab0b7a24d44c98985132226544c486090d6a1b1c59442b588420ad21d3c20513f10e965d590ff05c63e7a1d1c5db072a195a1cfc6510ca635621cec6510ca635e21cac5af0b4e189a1c8c5b30b56189a1c2c5b50b5a189a1bbc5bb0b5a195a1bac5a5075d0dbe2d785a70c490db61028b2e867b478489c42f38bd6183a15ac36d110e108c20f8f4e84033ed48a084d122ed072e5bb8d190aaa344a028c20100a1071e02194228383275c16689d88367178c9054199956a04cc5a4417586360b3436b872102ea2224a8a41758fd61fd4455416585e61fe20adc55503d64d220a1c7390e9a1a1a09ac1d306b50286371850e80db1b1436185c2809707e49ae403b8be60ea2001c4570b3200ec001857b0af215d469c804b01422e1403682b50742050c0b28b0f0af615d469a8b85026a056c385862317ee05141908db682cb18042bd85770aea34ec2bc8d390d66071c0e087490956478464b8b0f02ca1b0c2568d3f03b204cc9d291711126)) (q (ReplayFast.packedGroup 6 0x233423188df093645a40b7c54f0a7222dc29288da810b238c29488d5119a118c1b3852711b20e2404288b702de4f1c8a688df0aaa23b20b7c6990935021629480190b560d942d9801106ce07d49e493ab093602143148d7a817b02f41d481f527560a740b744eb8b56007c2dc834b036209e432c89f8875314942d585b90cb20ea44e694610a2e106e3288994875314941d4836506d2146c16084eb0836264228dc525075216ac2dc8659058e193c28bc36506d20dac86990e121de467485f43a98b5616e432c836906d6251c4a9893f2be6193c86990e10a3243ba14ec5bd0b560d941b586c909e90a1e1b2836906d622041c883a882df007c2d585b90cb20a7428d85250b7a008c367834b04f20b6c0b7857303620a1a14ec591062a1acc28d85250046007c2dc836500220d9c1b589af06560d2c0a385c104f24f0415781df0eca145c2b98a7912ea26944b2829d134516460fa835b0ef626ba28dc52503ea4eac28d416f8a560d941b5859102de3d822c8c2c5135914ae1b2836906d629e486a90f121c614644d2451b8b7a16ac363801f0b720d94008836906d602fc32f851b110226244ca89930a821ad48c68b99051a43c205ec01f002202f4295452d8e3214b22bbc7730c1230aa2b9c2c12be514ae5fe852a8abb19a447e452b86ca0da4440852b123a24d42a5c20925d114ae1b283690a562ff444089908a574c7c2d585b90cb616f4011836500220da4440891d058a02b416c8f071dce0b8c0a08eda8a5319dc1b3836901c61152293c6e32b3514960c3933c8a370d941b48881130912162d585b906ca0da4242898489d7007c00880be83a70cac372830f03a63cda1bfd2d706fe06e2269c4730c9a28a2265c71b0ae113260fc8f36897354f41a287308003197400080592b22468a242c65b1101114615d8b3887931ddc30383c8888b119c5ec442183d614fc42344038a76154c2a58b8a88034b2c2b643a58aaa07ac95d434f8bf61b8c9ff427b8c8e0d0c13d4233869e08cc1d243d387a608ac22243d39dfa090c77143bd8aa2152c60342a397560a8a1aec1fb15e50ce631c863b0ed10bf62a68bf28003197400042b59f6e0a5e7b182e51f21073ea69813b153906ae60c8c03156a20f45a44153a5ee07cc0f1810d016e056209bc6390c7e4a9a072c5a72825001638e83570ed100060728001000a0ad41e9805906ce04dc03d80d702a617fc73081ab0cee4cd43e48173014600940c4855d234506ae000813701ae054c2ff800501ca398403d82b507a601641b381cf004a0a5c0d5927e852f4a9c44e81030805073e0728001026e035c0a9829700b217fc91181270206468a0a9c001056a0164210911305661d943ce867100e6100209bc0e500b249dc8d140e5800a01fc12a8421184a468a000c3d507a61b441e98005077a12140008ab5067211445e38315070e019407281531815039600283bd090a0004228805908421604006808103f2039460f829b024e03f48d140e58de20cc2000c00507a60e1c03f800101ca2c8c56489e9073603242cc832f16221f8c599866d026d0396000807f08a200141de84210036003418a82b507a601642cc832f05fa07d40728a771aca357c65281cf1acd03961b3839b01ca485217ec00500fe0ef4210801b25ba468a000c005065e00020a9c6dd02a2418c400400180fe114400283bd062a0f541e7811707a60e1c032835d166627a456d86d50b32054c3f188010eea212442187f310aa222417e881d0df61bf423a82e500010d760a884b905fe32bc36e835c897307bc0f68599150111460028329000a0ef42108451090a0c541e9838700ca2ad4605833906560bfc60f4451859604a48f0433983de0ce21dec25515a50cde257829a856b080c01084208537055c17c411794d6174480d85c7203100161e983cf07aa01641b385990536001403e93a104be17fc91183370e264eac3bd81d503ea0ff438a940b0eca1b8c22882b10146192403684cb028a02f42b884b915420ef415a8683022e03bc76e82e91dd512e626484b929bd132e051884b1019132668a8b071a5220f45bf433787aa0f4c368833689730a2c144906a866f001414d83d30b320cdc25c94b5263e4cd47ab936b09874014145911c89730f54002829b0972045c1b9433785360f4c2cc834b066e2a1c54489e915021bfc4fd4337800a0a6c1ea84b9296a4c7c19b44b984be0dcc7ab821505720c9456444b7a0761bd481f44a9a96e46121b9d11f0516401a19bc02907aa001412f829b28163d5c19b80359f1e4b72002c29b00b200d41ea9139000a08fe3bd83fc800b0a6c1ea8005007a0dcc19b823f1fb90a6e1e9859906ce01ec03f81f924ea1d643ad875d0ef60a6c1018ad32272035c93f92a71f1e53d40d5429b80f60f4c1ea8367090a108400d802125a21b4403f80650536307c60c8c21178e07bc36b814f063e1adc8ea437387a60f54368435da92205b201ccbed15522fc45f38bc127322fba01ac421001a0202002c0590101000621083d3090a0f3c1d99015205a000425b8034800340541d984a906e600e40028000853701fc55a400186ba3f247798f630bd6000408f811d0c1e0a6414d90351ffe21a47ec869d0f8218c4a5344b7851a201c7e6878305e512a61d988070f06183c2f58fc888430f4c210916d051640b2210c3d507a6) (ReplayFast.packedGroup 6 0x149e4b086b712be13f44ab82070b5a16ec101823b12aa0b344ae86590c9e43ec17590028a4b081c18b82091fed146e4948517841213f44ab8207065625541668fe30586257227ec34b040a26a4275c37713f113463a087430e7d133e1978088890b17d412c9036846317ac2e682310c211036242840d21a2102c85d4485a19a436420990b68837150c2ac854f1ad9105e2b8852e87ff3c3485a842f21a5007e0b08ea480232ff4008801f0b720ff613b82fe87531b941884391a1de053486843898ee6181c639436b83de53121b4d2710b150d9e18b95ea86cb124c24e80d908a90c763728710845709041158e8a85ff551c5328fec850f551c856423b8dca0c320f2d15f03ca44bc20e8f2a83cb10540f241958ee206520f2c42f1e7105be17590ea8293287411595e2812342e420a90ce810f1d7c3ab8710810b3ebc8a18fb709a245e2011c233047500660da84fa802302140488011263e021c953834d01ae008c1a080188047004406b808702de0aca00cc02303f200641ad87590eba0bfc0f14011804600440a0834d010e0dac1b488370032035c15985b3044a13242de85ab0d920a1c0a481e52b6649fa0f2c5ab0b72124432c81e4850f035c04382b30022522c0a441e587220d941b3836b07be13ec082856b050d021e1b58369069a20dc0fc80d70b7a00642d5836500221d9cadf91c92b6647ec93f81e5010e12442b684f711021214367891d1f7626520f2c1f903ca0fac3b2802300324c7c17fd59b02bd0796ad985ab2b7e27e20b7c255029356cc8fd40918122021205dc2091fe502460f980d70b7a16ac00f85b906ca0dac0488525278205242e0834b275609e436480ba8293024429285bd0b56007c2dc836506d61324364834b04f202ee95384eb005213f44d7852a8123024406b801f0b724f0405d92a7069609e205dc1f30eca1d6c3b3876124ea0c140d492648123035c00f85b90b664f041a58279254e1d6c93a94ad036e47ea042c085017602440b781e5029214dc29485ab0b72196400f836500220da424c80bf151626444c6921b132907960a485bd0b56007c00885650d9e2ff405f81e5136226144d6864f01623d2a0f2cbfd06ca0da40f289cd13221b04329841683cb0ea41b2836b13dd05be0a489250a52247c23585bd05ee008c16c80190b6605bc1128917058e0c5c0f28f3b0476412c8558fe509360f741ff41e5922e004401185b311de49340a08069046a4834733416f829224942de80230b560d94008836b02de0c54197892711de050436b877303da053cad28863124105be0a489250a52247c23585371e76248c3bb922910b21fbc79d892302de4eac49395bb11dd05be79d892303aa23bc0a783192b764b6c369892712361dec9c340f983da01a407c416d8ee605b2048c0bb012202120b6c0cb08d619a41638609247d02462d5801f0b7202440b788ee81570c1c1124091829216f42d580ab0de21b240b68091263e079448c4091864a1bc49268091125a0cc403482091cf102463b6832503da14dc1b3836b271e0bfc0348917127a02441c7893b0aca250a17fc6b70b7a008c7438209122e06d41a5831c82db0c940f6852906ce0da41b589a112e6032c9c7931f137249344a9815100d20824160816d05fe39f43d48433254102ae0a48389249a02ac4b98953139e08240348321065639e21c4d31f123225c414ec1f5275502ae0a485370a52493405580691272245c1a595f3128e24c4235876f0cd20a741c440ab8b56007c2dc80ab122e06dc1a5865907fa251a055c2c101550ff613c864f13f902ee05d8084863b0b6c733419b829e0d443de9364817705240568193003e004405d85370a5216ac2dc8659063a4c7c0cd82c51e2e0ea6327841a833702b40c9836906d626744b6819b137e20dc1a6419b86a2032c2bd81e902ee066c3d88789029e244218ec1490326007c00880bb0b5616e432c80ad063a0b147738f170c9e08244a9431d8a96251a14ed22f0f7d052614e88df0a5223542d5801f0b7205240b788b6829323b4008819311c616f401185ab0b72193c18e865911ae0524367813b2ab50c762af88d10a3e236a14ec8e303ca22dc0f5852911aa14dc3bb84670b1a215c3d9829d11960dac1b4883711b605dc18e429d8a6e0a721c4c64f27b90a7614e8f34863b14dc33d829d816a23420f2c5ab003e16e40b7c34b0cb209e405ec1b713f1021605e81e5118e021429488d511c61a6446f84670eee05bc45f877b0cd20ff430088b503de310c42d887705861a320f2c52911aa238c0b788b5117e1a6446f814f063a22d43bb846703de0794292834b11b623b446587230a7a4e520f2c8b5116e497445c88d682df0214471852911aa4eacad881e503a207d445a88df267a22dc3bb846711b605dc29f8133108d0216042852911aa238c1b2836711d605bc1c8931f118e1a6446f829d0f8505be475808511c614a446a816f0c1222fc98f88c70d32230c46f829d80ca0e220b7c8eb053a05bc34c88de82df235c2de85ab06ca0dac0b7917b228a133c366918a853b238c3b980850a522354334857b06ca0d9c1b5869911be13d446186b300ca0a7446c938f118e0e269cc88b4853b0da41b586d51d92391c37b852d11b50216294808511d63afc34c88e3119a181c46a8463093645aa042c529010a1a6446b88e311aa))) (q (q (ReplayFast.packedGroup 6 0x1bce01891de8dd300c48e446e78062471236ec0310ed1078e01881e28c830c546c5824b148d178e3208710834300c40d091c88b5300c435083ac892b4e1424a4583820a52022c0c05704b24ae22bfc5b10b5218a22bec78310d510860bb8420826316a43134031826200c4722857d0afe06dc2b6456b80124cca2a4c5f3076114fe2fa86288a7b181c3058b4a86d715ac5c841d7819619a4327940c82f72fcc29e8bea8063178c0eb803102f604b42be8b050dd216042be8d1d02a215fc6918177291e2062018c0310afa075c0bd865d244206c4a478db083af178c2bf858306d6075c683853d1a190dae2f1857d0afe48e20ebc77708ce05ec3ae81d706b60c542bf85e328d204b429f81dd82a20daa018c17b025a178c2be857f0dba2df45bf86e7152a178c2be8b7d0eee00c40a886e906d505ee29b81d703ba05ec0dc85488dd31d740eb92928a93178c2be857f092a34b4691854916f9125628c8b830a7a2dea0bdcdc302f6487424a453f961614f458145198a7e155469344959bfe0b8c6e8417b82f615fc2c1849482f7197471c81150bc615f42c0857f0b060d8428c8d1b1a4a348c68389870eee119c69385550c9e2dec6be8e350932124c08280e70766365c6fd8b031bc200ac161806f0f1a0d2c066877f197a05ec45846e788ce2dfc29f8d248a9f1b9c2a789aa8dcf2dec29c8b768dbb178c2be857f0b06341c684853f16e9178e36e8e2b0826383c37485e327b21b9a374c6dd1c56106472746dda8c61b72373cdf51bd209f46e846e1983a1adc60d46dd8afe160c90b8e4f086236a236dc79305de513236cc03d26251b5e56991288c2b06b404541578c2a055c28846d3815a46aa269c66b09a516ee21890be861716b42dd82050cb20c2a366d0a121be0b947f546c79dce3c1c1728f188d8b42cc7f282e5213d1afe10182610e16097235ece751b5a3a7232dc5ad0b76196c1d346bb8f662dca358c5dd0d9d12ce259813d09ed1a860308e328d3f187430b85bc8d3b152457e46918cae06e2051c0a30c9209da0b2c16526a1038607080248d1b07c4448467ba6e20422339c04f01e252eca1346158a1e44a437382d8894f04542534613a2b620da178c1eb05e1130627284c089a7154426945f783da01ac3d0894a8b3718542cd861282a717dc5ac40118022054a167c011059d01b6008806c811f004404742d180220b42331c0111061167e008859e8cc300445b4465f80224be232bc01125ed190600886e08c7f00443fe463d80221e9231cc011102d18ce0088e588c5f00449e5460f802248122fdc0112479174600893148b87004490a4159802205622e0c0110cc1009600880248b7b00442e145b98ac21a622d9ca2b296916462c88efa849b004403d824d021916ae00891df0c8e01b22d0c2a711391646144828b1ea902ce0598fe28b1b080c54b43eb84060d4454b419583d606521a9c3eb06a51496373852481f717ec07d458b81321c72001c0031be115ce0088299017a44ea2b5c32516b9152e192929e8a5b1dc47e5452b88b22452294ca0b0f0d0d4e3218352833f1dc40cf45258b62567228dc1e720f1145e1df881a89fb11ec96944eb840a0bfa1a8c5bf0b5a1c2c3644333840a0c3651a8fea826b11dc0588651110902f609a8203040a51d405e42698c121a32115c203046903160ea835a817b031409a830d017a1262062c13504560314a8884eb04d211a447040c58456031409a833304060814a8893e1055a22ec3b2875b03aa23a4462835b27560c54459952f11cd0cce0628135040e080c10293e1055a1d943b081db11d20d241998945125e13f44954333826a0314115833327c21d94474820504060ab40ef81d50eb6145c4b5877706b64eac18a88f712de543c42a88250e8a0e1c1a8851b0a2a259a28dd50f10b222342d0815105ce0daa1a8c20706a1145e09a822b040e4f843b0820504060ab40ed834903aa1d6c1ad93ab062a081c28b89c909fa25ea28bc2072a5e243447d84fd859a0d4616290a086674f843b288e9040a080c15681d50eb60c3449b896306b64eac18a88ff2a5e267a134c30d133508ae05e8135061a265c0628941138219a42bd820704060814a8893e1055a237427587650ec2031c0ed81d511d20d244b4897706a24eac48389c503da1dcc3ff82cd20fa0ccc13440c5826a0c34a888517018a13ac470846913350316103813527c21d841028203055a076c1a4876511d25444114800f24da031427e82c711922314166822b1ff913f610388e112f225ac27e890c8a2f04d4a888229017a080c102800f1382237416384eb24da031227ec2cd00d23aba275c0bd026a0c3427e84eb11b913f605e8135061a11fc235899689d7119c469436d8b7e16b4367870e861b038c33b836c817b04d4a88820527c202f43e384ea817b1d6c945820506ee02f2185cbff13f104d609a89550616257c27e895702ea2582185c13512aa23d418c830b12524f0c460895d058a0cbc09a895509fa255c1039352861704d44aa84fd12ae149428b8229026a255427e89570662149209ac51b09fa255c2df82070b5a080c10282cb12b204d418a832b0652257c49486d512c21b24390876d2a2a222c433873904123f841408ff4826b081c101830d06161d6409a45278ede193c39c4525859a149228dc9610d6e257c293832f0a35) (ReplayFast.packedGroup 6 0x44e41988f3b04960d341a081e31dde16943e291dd02262f845538bbf17be2f8c2a58b3a8f8b001c15281f9100a02643e28800900b0d2c0d2869503c616bc7774801800e20020c8d00b03223e5a400d13907c91fe632e91a28fd7290c89047d793a60b1455a4289a9ee0cc4144900d21fa46f459547c98df608923bfca11058a30620abd1fd02ad1436286827d05c60bbc840450d8efe0b9c74390450a1a409a3bfce771ff6143480042818502136426b914b05164072140c281100a463215ac2b50efe49cc81f46df8b6e09e2346c1f10d1a1d2c9cf46d19cce53447e9888e8d5347d495345e78fd63b422d0cfbd1f3a0f14736457d82721b047db450b8d4e136e0939248890f049c0db84f886e7136c26c913c80db054c1d6403582be0d4a003c299017a1974003850b04be099479d8219042e00d41b987e5113a16843f784870ef60a748f380830e3a010436e86df069e470432492550afa01b42f3448785a6109e98f94f6806b142c12f8219000e197414c80bd006a2274213829d0afa1c4c40a806c884f142c32e803505a64c7c00394f6806b142c132807d000e109c14e84870069142e32e8007065e142c12a91a30052170e3e482ae8a1719748d186d104c20864197802926820d5498f80070cba0a6405e8f8f0a160d2c0db87d70d3206fc1b980050d521a5408985b7008a170c37747ef8936465440647d78ff220043eb817519720b1452047d996de04cc57c46d18cba468c19780291f1e098410c931f000e142c3e981b70d3200a47c783e907ca1f64354c34b034a0d5415280050d2a078c2db91b88afb1edc0a286b88a1b013c43f9421100e0b142be450b800e0302106d061041910ee14c80bd0cea19c4036949c86e7038c152849b232a3b0a05fcc25017e057c1f942159f6a0a2c7b1420d88ea4d520b3c1672a19001e003865d263e4f0c01482fb043252b48d181050da23d5c1b9419185c643ea003c0d70cba09841328219042a085c00381bf054e4f0c0fc91fb06ae02642c586dd03221f142c586dd0766044c959850d102506fe1d9817317b63f52003c261042e085410c8265278647ec0148f8f254e00140c887c5000d06460fc80d7053202f41a5865f0d2a16dc377400784c2085c8fd80d703f24f0c01492a70c1e3e3c38e8265000a0d5c907821504320834073865d0452064424795a717b6290c0618789004e06fc00386ef0a021d0435441bf8bce20441a6419184c2085c8fd80d703f24f0c01492a70c1e09947c78005241e0d5c10a8219041a039c32e87ef037e001c37785010d9610ec093850b0956078c1a08190887708a427b8a4301860d342b687410f12009c41b843b0d53202435482e31d0a409428b90428d533ac488a8517220506fe01485e7037e13ec35386ef24aa124c28391c0837f00a47c7871d0bce06fc37786a90d4e021431a8cea837f0a6405e81bf0b7a2056138834c8fdf00a495380d7091a1fbc409c1e306820d32408c299017a09c41a085bd03c606fc0af46b98d723b641468f688e131c0c38486dc9017463c76b851722b120267de8e6d0a2e3e8a402c4db09b2451a400cc87058a28c23ffc01b02bd0a2679282892019109e01484268ce753447338673111d1ff624c83e68ff704ac2b947f994ae0b1467f47f781c612623fac34103c51ede3db82c5039f534c0e780508ed301843b4463d83b218f40c047f397a22ee45a48c19033e30823f7c0fb07c91fb676887eb223d17f65129164815717f405547eb82c23ed23f3d40b07c91f8e0f18159006d195e1128657078305640f1438d871a0f0473d83c720310f061e083c31d051f6e0158af0826f04dc57747d982e612623ebca59058a34023eac15f03c51f4e02280be8fa30114a194185844e00dc0c293708f9f529c2d7809904e628041308329044e0024a1f47cb809a17aca1447c9807a50ca3e3d41f0c491f0e37d8226857b0fcc05f40b3857a02ca3dec5e509ce4fca3dbc7b7027204ec4e847b793c204cc4fb4311a8e60b5c0aa831085db0ba41768ff48f6b0ba47f547b1a2da40b414590d68f5f20344f290dc8f4f3bd49c18fee8f4b2d8431645f185d20bb481f43a98242057a188c3a9062217c43124735a1ca1cd487447a1a1d63fb417290a2857b0bbc15e428185160a047ed479d938e432a142cfef20ee0a14877479385a61e3678490b086c70264012435f86be0d8c86145e380da178a186cec306191e2635482d88a67198c29947839fda3e0417190a28eff0ad417782e322211da628693088ecf44b44ed90d3081642fa3b1c15502551186317810a888b11843b18a0717be1e1c222476388f2118c508878717ed11865f08c19142611843c38bf88ebb1b740188aba80bf017c02d81e28d5f04a435794408ea700fc374474f95a6502c19691e88e930c1c18280050e8b027c0f14741a36240aa322c407080a191429846a193e23a02135c4ed04d500c601886a08db300c436c41538062054a2d5c0310b551cfe0188ba4867300c419c400580620012008c03100210ed601883b4830300c40c0433580620cd239ec03117290fce01883f28d4f00c4353473b80622e2201bc031006d1cce0188c2e8e4f00c4892472380622b0a354c0310d51183e018860e824f00c409345d18062174238dc03123dd1c3601892648df700c47b246f78062225a37ac0310e19)) (q (ReplayFast.packedGroup 6 0x4dc4140849108ae009c05f84c90052001c1ab8313046a06aa189c0ab04460c1436e84b900e50a0601380bf099207e4003850301d60fcc5bc8313069606dc139865d278e0cd41ac82b705010c4e0fc850307e6030c02283e881f706641db40bf86520992013c007004e0114189830b14025374130826528160d541ab803701f6094c2d280c1017e494c1a5859f0e610d669e38a7f06190c4e1898007016e0d2c13981be866b0c34a6f86810d0612b2189c027008a030c151c099037d0a5614a8b07166a2ccc54e957f16590a5615d8ac1159a2b1c5658a8f0ca2552210ec007057608747d4428198a231bc63b8c751592194cab14027804e001c500822904c2502c13287cf065e46f41aa80fb044e51dc2d285b10d920edc08b811301823094a52834b05aa0a0428682a281f70024a6e805e804f001c32e8313004e02dc1399546804f0c4c003802701f6311408981f9030a115c32e9371052a1df4247806d0b16551a189c007004e03ec622811315a608d40fc81850cba551c1a59371157603fc22b81f90132529c1a085af03c60eb43b4848f000a2d840d540fb8cba009c00383e908ae124407d8295016e09cc17f42f595462ad2160c05f043d0a560039371043e08d43f982bb175e2ce45db8bbd17661c840f592bc81f70fa432e8027000e0d2c9b8821f046a03ec3f583b703320aec551821d82662ce20d5c21d1692307c6108c1927d2552207dc00706964dc407f81f90132162ca5395c70682183c2d781e307ca028c246849108ae0ec407d8509259600142b68b6109ee06ac10ec2bb17762ce45db94e9177906160898007071a288413e85af294e2422013c295000e0984a058113278609941ab8229004e03fc32e818528120bfa0c2c7410052001ca0581f901ce0d2c0c2821d26e2290c3f585a50b621bec0ca83b70f121b241a2802b03c6057c28086db101508762c5834104a5009e00382612816044c9e1802904ca0d5c11481f901ce140c075810f07e600dc129805b0b4a16c4a3b81950d92045c1868027069a1cfc0d883b700560874368402786960cfc3f580c3004e19ca14ac0070fce0982146c5af0fc50a263af833f0625094e37d8036843b537c177883e837f197417f4195852a0a2c739405b83aa016a039c10701fe078a02dcce10b5e00da003c07300b6065400381bf0892227401e808100ae49b20dfc07300b6197415880db032a504444e4195a54e51d40fc86a9005219d479b94ac80b7016c0398173000e06541c5865d037e0abc156867500ba3f520dfc073037d065602d8073000e035c953947503f21aa48fd87650eb61d840148675089239840df84c90e1a17e40d2856b076e407c16187d880b7016c11f800700e600a495380a9005201cc1588007254e036c32e8173113a52bc1db8133297e06dc34c87d327a9016e02d8073000e2274a3b84490d55016e0038073032a016c8de8173015203040db86990cba0edc09c8a0d08760abc89c87fc80b7001c0398029055e0ac402d822528ee227410e800700e600a415782b100b608942d285b1032a565ca3086c905ae1adc144421d800e01cc0ca8201869603020cac0d728ea07e48fd85f9066a00240d285fc81bf1adc2c840a98fae0b0416189e880e7001c039865d01be07d41a591a3053202f404c81a50d2a1b6438d85af0c86035c05482b282e30f4c146823681bf1fe40398099286901ce3fc8007014e162c03980df05ea00a41c7931d071608743e884bb0226444c07192b304020f8c376815d04961b743bf835903c651840b881a5032a52fa10ec58b00e60bd400380df00520e3c98e8099295e087488982350fae1f4c129421d80e6162c17a8029263a0e3c04c80df295e001c14c80bd054a08741f1824b0fae12d4022808b0c2a195a25ac2f500520a941f1800707164c741298113266a4acc19d91e885eb1dec79b832b05ea1cca1c7c0df096a0e3c06081b70d321fda1c7c00701be00a4acb8073096a115c2c582b304020f8c12587d70efe48443ba858f10ae219c060834b036e490ca3092f5064a0e3caa9817a896b037c04c87d307d10f8e1aa8748840307f43a48f3a81bf01cc04c865d000e0a6405e80d703f2132401482b3263a1d2410e860f049602a41a6833b042a18d40cc40a98172195a039c58b000e0f8c88980730402037c15480a90fa212ec25a877b0dba108c1f244b5896a030225dc0070716126c089877d00d912d6a30959706961a5435b85b701ca0b5c14440a98402077c1f1800700e608d404c94af015212d4022808b293615cc1a585b705ae04ac3de8dcd1cce534434180f1142512d6003807307c608d410087d701be0264a5791130b160fa4129c65d000e0e2c6bd838d00da0a2c1ab877d0b4246547658161098508061f1807301320fc2039c3e30152444c2c58099014e19740038299017a035c0fc920f05664f0496a81e3046a1d943ad8073005219d433885fb04021d748ee811317c22a9c5f28b3b0ede193c0f3825317ba184c25a84bb26e2057a100c43d0eb6124452180c326e21fac0af8045059e4b2c2b8949d03561a8c221820117e90f8e2c580a7000e0a9489c854b0f8a002402287c902260d5c1ac877d0716092c402946107c61dfc3eb94bf08ae146a3e2c08b0c2a20122a5c2a50b16001c0fc88050a961dec9b887c88a97001c15281f9100a) (ReplayFast.packedGroup 6 0x16cca5393f10b4e16dc1a586c900da0a2435b81828587009c0c2802700f652bc146c0992a8d08de06080278002009c11b83a305032d843bd870505e908de8d18001004e0a04146951101ae07cc05b81a5017208dc9e0428d85020a34000802726e21fac1a682c30e1613245c6947506760ad2161c0291f1e035c014833105664a9c183800485030a34000835705021c1416182f586722a4a161c28d00020a0438282ff05770264ae380048503009c00083951526009c1408000851b00040138b61072a49d43ad81f9051a035c35482b31f1e09e492d83410676177402f860f05690a360008b61004e0e8c140c395294e551a11bc5f500be195a115d3a301d5009e00093c300520aec11b81f905ea096c28e8027069619740c089f8804f0bd415d800104b6044422b8329004e4f0c014823703f20b0c0a2861b09220f5c1e8822b0cba07e415d800104b60424069851d0652009c9e18029051a27e42db8649000a1bbc44084e50a2108ae140822a85eb00049e18029057608dc0fc82f506960cd403f851d0cba0c2219ac00106de05c478242f5a4ea1d640fc8001278600a415d8237004e0b0c30d807f0a3a042432e80d5069a227425e825c858700041b78171113a09dc670800b0dd10aeea51802685731dcc37e40278cba009c8d1429583f21812146c001278600a411b81f904b655a44fc4237a3f6096417d40278cba009a10cc5d50bb227ac82341798bba1cec3644027a78600a4000802704ae0bec0bc93f12a8d067e27d808500a105e60df8001278600a4013825705f6529c19d80e50569009e9e1802903f2000401380d72a224c7c35482fb1f1e121410b920f0cba46dc0bc81a5069602e40f18695004a039409184fb010a01ec02841798002009c98f93c300520bec242920f03f2085c10c86a92a22035c93a8759069a09c419d834103c6290c0af800102f218841e885bd0a1e1a8c15a4179800218942ee82b4804f00049e1802700fe0dbca5381712a8d009e79d81f90002579c12e85f5033e02dc0d2834b017219749f887e3004e03fc06c81791d85067e79d93c30cba01ec0cf84570529067e05381f91e7649d43b580010cba01ec0cf825d0eb203ac2818237061e0cec0df419f833e0a3415d8ac7159a2af40f585550c9e229a15bc09b08a90a360cf82bb151d08de2fa8036832b1cec35384fa82e3176c3e34161836250f20aad4a7061901ee350828b0fd9009e0ca819902c20eda003c7650eb61c42000c027000205540448007004e00f400081552b22040ca72871a800f009c0aa8001000e022200bc7f50301001e32e81550002009c0038a9f2a26005c44e827704e616bc1a092bf02e20bd40fc834b0ba201ea0d5c03d035505560aa8001004e001c11b84cf0ef608fc91d825f00ae1f0a13ec3390cb1092e05b865e846f4f0c0aa4233864a0b4a0aac65d02aa468a0cfca9d15d22b24596819f16690876323838a82ab0554013803d000206aea6e91e70fca212c38d4155804e197400381552742097c17f80fd020600f431e94a701320a320aec1210f110556013865d000e00a41ab832905fe03f4081803d040a162c31e94a701321b740f185af0b6e1704377407d8e5e3b52000c0070002280403e8007065e0a7400081850cba05541a6889d05a60cec18c81d3017d055603e829d02b901f600080071402009c03e865d0002001c0c285b302aa0c943c9808b03330664842827d2015066614594f28117022c04c834b04e5057600080c082ab009c00380010b660a2403e865d06520d5405f81750d6e0ae41a5806d02aa27e42c886b901ca33843a94155a37a022c1db40fb807a537436c407b8d7204cc228819880031974013807f00f601dc00381550992087c8d1800700020b0c11b4001804e03f408281f90692000400380fb016e0d2c0db802504e60d6409384530a521d8476240fb800e0bd406187eb043a026407d41558cba468c0148027000e07e403f83490cba000403d8077020a03f43c3815524ea3cec3ab815d016e0d2c0db801104e60d6410f823282bb001c06181ab013229fc0ae823282ab009c07e81f929ca078c0828349000e0cc40ac815500220c1404c8141076e0cd40cc823784960adc11b865318ed0eb61f980c2869302f415d82b7128906260c481e302420d221d5c32f04c90e3e501831913a50e3600987fe87170d0c13a431382ea0ae61898a49057230e2189c2c50576286a184c181113902fe9d480be8513538c16282bb145906ae0d582c3056e092c6378c7716aa55fc63a424b84962fba140c28905760a0456042899a522c1cadd8c908503309cadd8c4e804f009c3fc424b856e3142115cc53057634ba0c2d539058a0aec4ea406d80da54e409993b6817f28ec15c8c2c80db0b1415d8fce804f001c013806d017e28020aed4e501860d341f98309069101b60fc8027000e02fc115806d069602dc05c81a5036e1974139815900e62de414093c71d861164622406d804e02fc11584c903f2001c521838b188a061422b806d1e76092a036c007004e02fc0fc84c9005208ac521838b188a06149b88357062608d422b834d0cba06ac247838d008a044c03683ab02ba0a221c6d4e5018601cc04c815d1d763f520c2c185021e0114317422b817a08ac15d894487170a042488457004e02fc26480070716092e12581aa8717)))) (q (q (q (ReplayFast.packedGroup 6 0x8c20e420785460cc20c4c0010072080c1ec87f90b66040c03b818906b61d6c10393e5206e159c2d285b10d920bb2103c7f901fa08dc229803d002219748fc859c83131fe42d980fd020601dc01c83d9007a0cc41018011060a0eb201cc5b3054601dc000833124ea1d6c3ab87f91e7603f4081833d04f21d4c1a6820705da039416f903700460bec01c94a703110b7e2d2926884f33d5c19892750eb61fe479d80fd0206041401e80b7069606c432e827922ea008c18f8039024a0e5c219867d23360b7c7c3433d866249d43ad87f91e7603f408185bf0ea6081c19e802300720494299433d807a0cf49f245bf81fa040c082803d016e0d2c32e827922ea0a1a151c0010ff216cc08180fd054616ee0d8875285470a8c103c5ad040e16fc36482e6854716cc03b87f9020a00f407e8011148616cc03b87f9007a0a8c012431f86ee0c7a01cc7f9020a00f4032802505a230ec32e80388acf03f4081860f0acd00e63b38038863f2524478892b063e0a1a13cc2030cae00442d78279089116ce03687f88b4310ec17d459f864a2a9a2c8c6e7028d159e22494748ac7081c173455b8f0a0496092812103c5148e8fe82e68907120c4ff8bef0c0e2fc2262c5230989153e30390e68a970c5c56e454386420c645e4453d86620bb617690ac885f10bc78585bb217510be217842b085a3c5a217d0ef085e3c4a29ccfed05d23e021ffd1c707fd105619d89f887ff10541ff45339fca3ddc171909e88db11b427f44cf9cde1cea234c469099d06f602081bc8a5308247ac4469a0c2298c2348d0a87ef0fdc23a847314250bb61768f5905d63e2225ec45909790eee13989f8872f1ed47be4231a1ae433c82990e71fda43141dd8397237608c228dc0d90949047608e88bc884f1dec37284268a33191c32187088a230c84028450f93ba2c1c23f8b048a1b10a4788441d94fe435a20ac41525de3c5a20ac4150839128e2518407080a1cac384441d883a3c2a280c5af0b4e18a226cc6dd05f609ea267ca611a1211ac69444c3851e3fb2260c0a313f112f64878cda826316c409844bb9a26297423f8d14896b14f45d4860d169112ce31c8452895b2fbc504847f17d9120e5eb8cdf0c123372228cd1717d2182468a444980ae4f9406b85f885cf43ac85182e71f0110ce7c28ff105c64292213c32b0f750a160008284881b00043ce42a5800246b20e0c3bf0381016e152805a8817154c28c42f180020bc2201c56309650cce0008332880300043df429180020a421a7c6ad069d086e1ea821a858b5444185419b83ce066a09ac2c502690fe61629330879311e41e443f386421c92049d0c520ea435c867809320a50fc67f390bf051e3c2a1f5d13d228613647cd43d3aaca3b3a1dcc535098214ca045c08b1611063600d818d293d09fe5e28c1d183605d45e7412383c6048c13f43b787d625021c5d40b04c10a9e2e0851283c30a9c20084fe824f13dc09381e0816704b4059410d821a00441d643598f5a0b521a7c33f05ad0d2602f822284830904856422bab2208ac38d4335a5720522127c0b7017200920a4c1491471090e12782431d010c4e19f873c84833ad41209006845b09141168e8c86131bec11042d385962b4c9c742c38dae0b2a13ac53b0aa62d120e5c55104e9064620681cb20aa436483b90d12176064486342af8ee248aa153c4ff09f606a4291856c851b1c6c3ea428b8516348c689854316f90a2e201854e8513190475b42758ab62d1a138c001215908de0208482803315b400c8566846714e45d0422f8dce049c27d42278b5e0ec20e0c5cd005a070210ac23d0f9507061248fd28333000487441958bb208bcaa241918816024e31b809308660fe41cb40a9800202a20c2c64704e9060e2f2838081f72ae41928c22815302a485f40df800228fa05fc0010f3a279c05483b9147902a600089ca81172c2c571817515a101ee48980018cba0002036c03d226a022a013c7890569004e04f94d68003468c05f806d00260bfc01380010132162c37a82a705520fc2009c28d0026009c05494af011601ea06dca1500d62f8a05fc01305fe00041ca802704021a52045c84b01f501b600980271401004e8d18013053a08da009d1a3004e53e400991a280530cec16b85b70d29004e009806d0052000412b82af004e1f44009931f0002022c30d806d0052095c15980db004e52bc31080bf06ae1cfc000802902f20ad205fc01300da00a40008257055e0d5c013830b04e20d2c2de81950f6e0852045c0270026000403682572226126c8ca87b080db01b401382d3084e004a036c0290026009c000806d04b2170a036c02700264c7ca7b819900523e3ca57807b00da022c34a85b705ae06441458ff703820b341628ae88117009c100406d804e2b6c16289d68027009c00995b10efa3cec2d98329017e022c03680df004e46f40c183b68117009c1844013804e0004009808b0c464eac3bd91e703aa06ac44e87ef043a028c0ce8455069e1b72045c0010026096c11980270002004c12d803d0116066401385b3064a0612009d1a3004e0a240c28001065e186412e807b295e43e400981d3044d0a26161831306ae037e01385b300520004144817901bd0c4e1618233804e16cc11981848587009c2d982c3065246f405f8183076e01b4184c34b06260a220c1c027237a) (ReplayFast.packedGroup 6 0x19a074c10d01d105b627d850902d9024604890e88477104c86940679e76019a11ccbe10c9e2f9211bcbe50a3e2f72119c6fb069108b609282d8838f1da422a418987ee12b20b7c7770841007e856801f1f0105b627d84ff0a0e132a0b3c16f160d058e32186470de504de03481ed02d9021e00090d680cf021c0338163026e0c841918b3282c7019c043813706420c8c59b864f0412000414483a31fe504de0438209200d021e03382711fba019c1388137156e03ec32786b702c630c481e82e905ba021c7da4163a31252a40b185f11f6d058e81f82dd2222521487c833b1e9a0a0c84b413780ce09c409b80fb0c9e19740e386b30a5a0fea09bcc1b064a2aca074c0e9156e0c6c55240e9864a150a033c27100ce1c4c359822b047e06240748137156a2ae4116800116c20e3c5af81f1046504de32e823681d32acc18c816280cf04dc115827100ce1c043bd80010c3a09f40b38ab501d22ae20b3c7010c3a1dec13e8617046e572411c81670b560bfa11cc7012b9218743bd827d03a61a9434f864305fd08de0c4903d0bce0b748d0910e810f443ca4390f90829019e3bd8087000e1ccc033423185ba0bac888406783121974033422d88e62aa2115c00104823a941228fec8323017c95c416f8c9e2c2a0b3c7070e761ac20adc191062e0c845674137826e056c0b3827102de0a24359800104562adc2a78ab484570c941f98c1b08f207bc621885710b6219c43b822b01f505be0ad827104620c841918afa82cf18b40adc271026e056c0b7822d048a091c0b38ece82df3a04128823920763f240b3c5dd0a7d056e09b8b6102b6281c5538bdf06322efc11f85dd0c021accaf48be10de611fc38c816f17c9056e5b0813702b6059c55989d3156a11ec3598b5f10ae216c4338877157208ae115840082cf1dec11f8715071e1b8c035816705d23a020adc13716c2056c55989d308f607c43008ab90ee2163c42d8877156a06a6000864f0d11056e0008ea502b601ac508415b82b617742bf86ce82b71774af486f30e321b0c18c87010e0e1774314827d0be606a40ad845708f611120d4c0011842285c3bb81a882b7177431485f50c021acc0ad816f178e2d2411d834b062108ce42b88fd10ce08ae3a6852682df00043278527245e1a220b1c23f178904de138816f045608cc09b8231046e093455b862d156a181c1424137846218b40008237050a192c09b8163156e181c55a4285a30e0bac81d4163864a058c1f98c1b177611e433588fc826f04dc558424d864a036a11bced305d63a02115c16f045608ce19080010c5a0c8c57d8b330c16439a118c59f17c508ae0b7862d01f6071c55b8ab50c9e12a20e3c3f30c9e019a0b7c16f0e26021c7ca86290ef61c9a0d7c5f30c5105be000816f1fd906a603584fd1d020a3c7684191954e0c645df4167863201ac5e58bc5178611ec3b8815102cd06361708fe28313062418c93b083132f1c3278bca82bb035c6704127824a0b6a091c44327d1043619083230a95040e31c844c817b106c2a68232812f442c7d882e32071024e23b845e8103117469a407788ce1572036c13b02722a5201cc1af0352078a011c4ff098a13ea00ec01d01121fe408281030455007601187f900720204036801d0002212c03b80930ac501de0d8839280db1fe403680230072024c3fc85b300ee0a1404b80230b0600e404083d507b600f40868a43075a030c16880990246000457983b3149a02f2091c5812396001c126410d849e049415a40bd8ae20642040c7f900da008c01c808101271c1c385835a8103008c3fc83db007a020400e80c3038e532a040c7f90b6603f403b803900460f541ed803d045e093c000822f224202042648278810313ec894852280731fe401c806d820601b201cc023007204c49fa87f900da01dc0118583072a2a4c04b838507aa0f6c1d9803d01020a1400080bd294e024c29e40bda99a0acc31f82e681270044061809b0125025e0ed80fd0db1020601187f90b060e1401e8057090a160404080d70022043406191cb01321aa201cc023026249ec01187f90b060e5454985b301fa01dc01c838507aa0f6c1d9803d045e009416880990002024e3b380928073008c3fc8583070a0f6c01e805724b6160404085dd01ae08bc012824d012e1d6c772835a8047000401c87f9017a08dc2d980230312041437884810b4e1794a4e878722b608c205ec039046e062401184270ef61fe42d98103007a02f413c80a109ce2d9205ec7f90b66040c011877b007a00e4a728379046e2d841428189084e03f408280b7036e197405e86c309ce028414680210966128c2ce40bd89f22d9409140398ff216cc08283df00462d84081877b00ee0a140c4842715ae03f401e94e503c602f409387030cba00e41b6815c8073030c13c8099013614243b384170ad200e20aec7f901fa040c01e94e503c60a1412583a90f05049e3bd8427293a057417340bd87be1dec5b0842715ae168454887030d860aec09383b7017a163449988f1129e25140f784d2824f049c0618279069a0e84167872d0319049e125824f036e100c093428581fa040c2dd427981860e341d64207835a06940f1418980461fe401e80570102040c3bd8f370dee162c224403985160a12011c7f9007208dc1ec85b3020603f42cc8189040e0d6c3ad84530002)) (q (ReplayFast.packedGroup 6 0x524023411387a25162023c0bf03f21dec32e8043007e459428e8b7923f60024023842304a627e2023c03f03f2018c02180bf06560ea40d081450cba147402380e702260ecc1f2870b0239044e0d08145007e010c28e81f900c619748b28b79008e044c34c81230abe419411b4113808600fc30240bf8cba010c4fc80630cba068402181f9007e04248b2851d16f247ec023800b0012039c670818128a60e5411a811700020d2420a81450662131c17d82cb022602fa17dc03f008647ec00580e507f9018e32e803f008647ec00593c300c603940b5425ba7861b2c03141a1808600fc32e81f906960c7c4fc413f827a04fc0fc862f0212068405b83c084b313949f54155803a4f0c03f83b9003a096412d83c302aa444c17d820d000217b47f590ab05d6437a0aac3c300fe0dbc54983b9003a09640aa8097841a0bfc04b851a82ab05543d743c380fe04141b78a9323450ee600e825b1e750e761ce8f48874f01fc962439d873a33dc8a0439f803a019a1cec42d08563d2a1cbd5171d490e4e66e8a4f08d633521bac1db072d0c1e18382208157017c055431f8a3a042406b81808527299c85f419f81aa19ea0c5d3c300c5046e0d8811a82af01bc922944680c7197403140bf87261af2031c06302ae02fc08894070a3a45940fc8b7903c6034c06a818b054e0e9c01283f52885062e05f815722ca14740fc81e301a647ec19480630222501c12b822901ce05140c5860507660f4408ec4c7043200041a489f907260d5c1a9811d0d79062e248836f02d709dc4fc415f808e0d8a0abc0bf02ae51dc0fc8329033d055e13080bf0a3a45940fc832902be078a06fc74121d102fea518062812f0364889815680c7018c05f811101be0f5c024848d0922188c28e916504ae0d5c0fc832923f6042403d82050302471c19d83fb043a18bc1a592cb03160c5c04b40df80c602fc28e872303f24f0c8fd836f048a27e205fc0bf02d60d5c19480df241e0ad413e834b14860ee206fc06304ae02fc194835702d607e407f82b5005251d41e140bf80c60ca41ab82928153037c05f80a885274f0c0b8836f052607e41ba831f01d6140c904920f16f23384106830c86eb4a3c0fc93c305260c7e07f831e86d707ec06c848f021d0d8e2ef838086070dd41c0415781324c2a031c06304c2055c15a42fd8c2615b20abc30103f2483c0ab4253843a0d4c36e4217873e46d20cfd1fb033d018e32e8062833f0bf4130409f8606027c0f14167873a34cc3278d2e824b4de40b34063824a098403185ff07a607e41708a8301ae0ca49d5820308ae103410b82b500521abc196822d02e64a9c27d819f010a0d2c2db80010c2610f4a28836a842f0f2c1b14125865207e413081250212057e02d89f882af0d5c1294125865207e41308357024a094c15a41258652098410b80ff03f20ad4164812500e6055c0af4363808a03fc96b849308260d8c0b943d389225112054c3d30151104e2438a42881b1d842c592a6844f035406c8227083d102e0008ab0880752ec308440182624fd21ffc33b06590fee0698277055216bc2db86ef09b10fde3a586f887e734dc22d8d50875f054c1d742cb85961bac1d843f18c2e19e437a43b78ba60eda1efc4b516762dc43048b6e87b716d42d6862886370c6c589438396a60e0c4fc85a719c10c6e538831a843308642eb43d58bca1ca21dcc3b905b10d1e27495e8813f027c1a386df024d0f0e09283c287a7536c20643c3845a0ee6737878885e30bc45eb43a397be0e8c67d42f197622cec5f082f117bd090e50f824307a50ede1d690430b9e41121d6c5cd0b92171c82343a9a2ca47ec16043a38c1a182467c42f18cd60bc211bcbd917c22cec11b8bd6874330645f6864d18390e5e0ef812b01b90a9e00083ff13f1006e00d84af054d055e8948156823b04743c4436b86d604cc522439393da50821c7c6450a5d0e2e2508c14855f1c8415743858aea15e42bd8d3886f31c2c935436d84be0f7412e435b800243920e5c31721c903be0e580ef16990c5e18b849516fa2e9c2a28b9c81df154c60e40ed81de03b21acc54907c10d2600083f083af1dbc0eb425180020942106c45904190c5e205831686271d5c189405b83b6016a154c6430551074633183b8834307440d041d788d6075a19ec47d0bed023e2f0808e839b00040e643138ec20c4a142c3c309b902f625f80bd050903c633286670f81009609f813d004903be07880ef1cc50aa61548ce0865b049416a431789be0c5a191c49d05470a8c86b4253869e0b2412943218fc206e2151cddf054503b675380ed1e250c7e11682b4863733ac3048cec85a30374168844e80ff01fc00e425584aa007218bcd2d0a8e35b2188c0ff26f90aaea07873f05560d6217ed165006d0a8e151919308ee11cc52942e186520e2a16bc68f23990b3e88982fb092d083629584bd08e6281208dd1210fd2046408d8072812711a4106809284271e2c10942bb855a076c0ef87fa856f0984196803681c33fbc87682491d4d024e0498a6908ba4d5206ec0dd01c10a8e6ef919919b906be2ed81ae851b002c9fb428ba72e3082142cba70a822e72141c0af01e909f616b8e6f0e7d098e5f682fd17d109460f886d2849b00c40f185a901ba0092123c09d0e890916670801680fb01f405188368483025415b410d84c6) (ReplayFast.packedGroup 6 0x1b41fa882680db064c099806d1601031600e8242802f0d4c15980168187502c8f09212814f13547db40a3815a2d2204ec2bf0e71020625b900680df0f5c54d405d8e1617b2026c08114d9000e00182ff02ba035c07e80d901a609ec026805d04ba02740c585b724f5017606b80d901fa0bfc0ae80d304f6000c026825703be016c02e830f0eb2031202ec0d705fe034c19d8272809b169c2d785010c4e0fc4033400385fe000407e80ff014e000c7f58ff31fe219f406980d701aa08d4133800101b20a1414882610f9a2ee44db8bf880070bfc0ae85af000203f406c8003076601745174003800201bc0ff80d301ae03f406a82ff046a057431880a304e6099c07f800301b2039c0268d831d563aa47518ea10cfa0d84207833b050a3a741308e8917722fe42f582f3054210d4434886f10da1f743e0883310ea1a6c34b84890caa1dc43aa406f8ba61734879404d85fe05742d7800101fa035c07f81d50186070c037804f009a432c82c829b056d01be07f800105fe030c0e1806f21b9070e06b80d304e6000407e80ff01ce085419d82852142414412982e30d9a42dc7be81b10385085601680e70cfa085406980d701aa08d40518001050a0984137904e850b05742d780d703aa076c15b81a1054e0392061c0d301ae03f406a82ff046a05742d782730002036407f81d521e6436c19d80c3009e0134864905707620adc3a780e5034108d611494530469030e85280e7050a10cc17290bd0362051427990f480df00b417f815d0b6e169c31880d70146000407f80e7049201bc3c8879510ea203c43882d3008a43a4124802d02ba16dc2d3863101ae028c00080d501fa034c073867d042a166c16a8655084a103c06181b721a10b5637880010d6e1b240d0945320b50b4e3b39267217e19f432a859b0d6e1bc436490c085a306dc2b8402f809a00bc2e585eb078a100a165c0dd089d0a2e1458be484fb0fac1b984d72305055e1df804f02ad09be2078bee84a7013411e802f078a0854328878e830b32ec68c82531a2906060518181030a09bc08f86dc82430b54164827d02422de2134c77304d10afe3a183f6856f071c93c41af83b606ba00dc00d0035047e3b2811e8553055472942a7856e099214dc2e104c90a3e01e82d0849707cc125428d83f6157c2ca4281a88609de15383f481030fcc23980808297052c5704275878e3a9202cc04100b1097e9b7837125fe494a12cc6f500cd08ee215823a84a72b9c626424f89e60f5210cc0010f4e3c4c14790ee8393015c08a41c781ae02820dacf8109ae43920bdc17b183a15145f6417b8a7605ea04ec09d055209ec37a41af83b2005a0d0c18b04c9066e0998b4080ef07bc03b4177871a091a0b8c75f0eb21bec183416f8ef60cac18e405980b20f3c0414147a3ce52ba0a0c05f17190056185800d002a3094348413f8642309416d40138d2a004a09bc0511a2a341468b8a5d026e2fa2009c0130371045612f801c81e308a400e8288819b045401585e90f0220d407887c12896129c1f780cd086d047e0ef81c6823b000417640a984ca019a046c0a9011904661d980011c8228da08bc4970b25042e0e492308193127486b40c782a2239205fc0c90cd60afc19e40b5881a0ea2046c48b0736023497e84528153122c1cd875b05ad01f603a801c80f74b3c0544047807607e40d8801d021247ec06a8335048500ee02394a3007600740fc81090cb618ba01dc01d03f2528c08480d323f600ec1a5865d077500ee00e81f92946042406c811f22ca034c01d8111025a01ec1c7845706b609d45f78b3d02de2faa03dc03b0d32011c09681f9156602d460d807b028a05043749497168e047c19b80c701ae03641c28c1d03ce0cac5e293b51d5a066c5e7817700fa304203dc1f9003a0d2c0d8831f00f502d64a0801d008e07e418a86f1066202d409f8147051a2cfc365834b0dce2f3c06b82732ae22eda05acc190ee61bc4559812d03f205043749497168e047c06b82d303ce3024370941c81430074087406183de0da40b4403b8a6e00ec023812d03f20c54a6781b5003a13bc2b581410dd2008406c80bf014203fc030810b06b20fa2050c03b299e06d402381f90dd2036405f84ef003a096429b812d062a044422b80a10656478408580b5156e2acc61f8ab8816b02d46058c1f27a2306205ac537022e2fb45a38c0902a202d4a55411794e616140a88b4282172a9c5f08bdf0b0a2cea05fd083017d028602381f9036a1ba406c94cf00760cc40508ad7017f157c11b40a1808e06d40a094cf03f20464374856b09de111c1ab803b0cba0cc419b801d03f20ea406c80d701ce0bc440183b102390186023825903f24784198877b05361b8c17c80a1028e0504317806109e2093c08581550e1d02a600e811080770074054803b0362044201dc11b0766011c01d8b9b234502a601d83b3008e07e40548b9b0dd203fc8d140a98fd6044201dc01d017e131c1d9804703f2039c08b83db0a0218b438581a1043205c4374814101ae03646708337007602a20b8c01d008e07e409e8171036211820d0c3b3003a06bc0008a3682e3007402381f9027a18bc08d8108822f007420540bf8766011c0fc8001028a00740a3834b03621b9c18f91fb070627e4558828102e1018e13b864707e1011e01f804303f2018c05f832b0752))) (q (q (ReplayFast.packedGroup 6 0x30742ab8c00818b1c9c0a983e4817b442403340b5a5660972041c0410392020a055d4a901f10296ad48fb680930124114801d029100160ce8004809308a400e8067045200043bd835501560d2c05a804903b60294062404984521dec1aa80ab069600740008141023a1cbc57a8049088e038205ac34f05920472024c2290ef60d5405581a706960074000870b017a047402f876106861cbc05a822505621044070833f009103860708595062d01260ef84e309da04ac2b980c1009102f6381870b06960d54114801d00021dec1a2818f0dba10ec2b780e10b2a02f2055c35500021dec15580ab018b0b9c114870b018902ae114877b06aa0d3489c82030346047402f80ab0582089439881dd08224e0433083b483bb08a41aa877b069a068c08e814115e902962b580a50f921c742fc41a784420b0425c830882fb1f24206821e82bb49d479d849a829b05345c141438c5a43ca04ec76f0286223404e86f911461d4447c41438ede21f44508142829b2dfc000817c823342fc0a690b4820f0f4431640df8bf22a5a02ec00100ba04642f78155092610fc0838a27146e037a083c107041608da083c22b034e05741058107023217bc0aa84930cee571c0ee818b050d077611194ef0321057610587650eb60574105875b03ba49d2115c15502320a5201fc14503e600fa02ec11902aa168c54d822b00ba1afc54d84930cde092a115c1551536168c3ad8765045508de0aa818b04b9021626384db010908ae0c5871082330464105c75b00ba49d208cc75b24ea05542f7848f03f6062c0ee859504560d1c06b820b02320a640d38001036e046c5268043051a1d0405d8236845707ec0aa85a3153608ac385818a834f1d6c3b282f48233000451b81190b52069c0cf424b8bde1d6c3b285a3042a491a115c59504d6001a02ac5511821014ea02805500a506d60da90b883431d7c37183ae807312ac28480390ad9066e16e90a280a7014c103419785d2094a085c2c708fe1dd4034832702164dca0b8c09f0ab5052e8538ff305c63e1a09ac1b12345029e1f5827d014e3ec207cc37728ee18cc2ee942d0b7a18ec37940f7811a343a07ac01d03e603aa063c6f50c5502be00081350ef602bc18a91f3018e14445da40c796a231946308135018e56c462f40c780864a9451140af8086288c0638c5f029631340578b5118ca031c62f804314462b143b8855101ea2ed403482a481eb0a7409a40af8086288c05780c718be154c56281ed026603d407b81c5032e1ddc63040f5958a154c3cc87b30421031e63280c7256a010c51180cb03fa2b1409a8c4d18c21dbc3268b6711064eac3cf80f91769031e62b8c4d0086288c09a907f188211c456281fd18c2319432680f518b6031c3d4887715d64eac5da40f58d3214dc0218a2308e22b1403581350ede193407a8b5105061e7c44192a902e103d632686990a6e010c5118471026a16e462e871f01ea05c63b78883114a1a2439b86010d66171207ac043144611c4562806b0f3e02c407a414b88ea313209acc6118c62b141928ac5026a317c0218a2316be216c43b8859111a11fc0008c6302962ed430482690ea20ae20a5cc5f158a318c0b890ac826b010c51181ed18c61dcc0a58c57019619a409a8c4c829741fc0a54171865256ec614414b829631846318c4118be010c51181f1158a01ac1e4838702e20e2462d9129185105c60218a230c0e07c423d83250fe1052e6308c410086288c0a58bb5058e18b42a78c628297318c79d804314460ca46148389158903ae088865d0167000c08740658922071a023c24b2779010e02880430166318c192804700ca05543658c6504b61adc00090b280cb0194023804318c202cc631877300a20c943658c6503421adc03f8fb71882181c891904506520b8c0a58c2880cb011c02180510166318c19281f9025a00fc06c86cb18ae0684032807f020231042cc953718bd011e0218bb501d603c40b88047028905c60218bb501d62a5c05980f106620c046318c610c121a12075c01d00862ed463081f902e2043c07580d90322315c507845d189905c6059862d0086318c6308bb50c120074028832508ae12441e88c5f03de1fc40a4822b18b6472c0b885148167010c9e18bb50ef607e4059800104123cdc1a58c29024230d41668fe281674f0c021805116a204cc0a28bb5000214a2021c1f900a2035c01f80b3008607e406b93c3003a04243bd840d1e6e3b7ca72811d80be1f22021c1f901ae4f0c00e81090ef6103479b803f001202e43e480010cba010c0a4819a808739a47c38f6d024500fe2c8803f00860422059c26f0d96035c0fc8273023a096c1988277055a000404f80b284ef0c0400080b284e71b2c06b801d00f209cc76f8255023909ce03f930d0cba1b2c00082ed0d960954a21911304ed09be0008f8082ff05fc6ab41dd82aa062c31640cd8cba43a2027c0010c9e28a2015c1ef02a21b543b98c430a0a4b6442c8855009e223441281510daa07bc28283990ee64e243f881dd25b21a4c301802b019a3eaa123c2470e3902f605e92f10836353c2aa8d4c84cf2f8c5f283a3154e099c37f83de84cf0e8c1a58bcd17ca2a9c0f78239055e15445eb40a789ae029a129c2eb1f6d08d60568b6e8143036405042158e2a187c2f141c388fa118c52d415d862a1c42036c193028a) (ReplayFast.packedGroup 6 0x16660f8c2301ce00045f8805908ee2d2c573834b17a5023e0478c1e8133094494e81c50d76215a047cc23011e2d2c00088af17e1023e5f8834b17a6308c3b886530aa24f74452885d011e2adc0f78088811f307c2398bf081131dc4456406b9e7601ac000808880d70014047809f00d6026406d8607140e02ac0588482815700047c091bd1e2102261ab80050c5a022475290e700d6026409c80db02660c6c30383df2406099a04fc62d013b00048734099956e181c553408f800a02240008ea480d72ad4509806b17c1022e06c807f07364abc3a383e123f223ca020c041160a2c2c583808b13ba4a940a6864f011e2b040fa865d0002027404f408f80822c145858b0701162774952814d0a1e023a045cb0b160e010458281f901564f0c04c804f029a0d2c571808b15ce4c7c56040ab96162c1c327865d0002027e05d8aa8809f07ac2aa864f009e1d341d2409980822c14583845708f2033c1d38aec8083166404c814d00822bb45858b0708ae124424589dd15fe19a406583f881332c2c3be920316021b040208aed0b32122c57f8099013e27745838b0b0ede193c0008b6710f6219c3be920316022dac2dc8b02813f124407a409983ee027404c8ac0813b4c7c9d5834b011502665858b070b32115c047cae7011d01d6059811080832c2c0208b01013205342ac8075160e193c0fe809d10f6219c36084d0813b2c1c554860b1616193c3b7800103521a1c22b847d0cd627740e38ac081332c1c03a8aa90c162c2c327804116021dbc00086c1013221ec0d4868708ae11f433589dd25c22b0204ccb0b160e219c2938721011f0d2c571407583fa4eac5838b090c0e2c2c0208b010d6a193c00095b5013901063be804124060532020c04113ba2c1c585800100b3064c32780ad26c1015e0608f1680830ecc020848f0efa00140ae4041810e0ecc583847d13ba00de3be800524e9009ea42813e801351dc047400780ea002402c80270002001c08a80990b32015c020830b21ae024c9939367051e242ca1785e5236606ec27381ad034a0b7c2668763006d026603a865d004e000486b80070f1a02642878325264d0266013859880eb0024013800121ae001c03f93fb0bca242c66f8d2f08f216646954027800e1974000802700ea09b4127890b1a661cd48754075804e000400493fb0bca0bb2004c007000201d4004402787b2001c000802700eb46cc485826505122fc2013c3d90011003612084988013000413282890131001e004800707b20032004c009010e001c389800d00fe06f4429850f04e20c6411f8a33191e11fc648400d80121c4c8d98001003e002413280f11551002600386230179001e04f800b06c6057c9238009001a214c1ae8af309c213b40ea8a7d000e4fb422980750f7100363bd809f2212057c1b1800d220a491c00580ab09da001c0b7802681571dec000801f24ea47cc86b89dd160a4dfc076409f80021c4c2f293fb0702002411f877b0e2a068413883ab145e056a04cc01f1551025e3628231031a3fd203cc2b3060a078a03ac3930386342c2328a6280bb0014138405b800a2d82014d36f24a5005e09080d70659001600b81bf00b6026432e8003000a0cc4014917515b20f8a014c1bf00b6197400181f9002e0014198809f003a043c08d862d00020d040f18305152e048c0a5401783f2001400e81bf0cba016c001810f00020cac3bd80490076162c014801703b20ad438587030eba28bc11c814a802f007400b8207033e05f202dc005003a06fc00081f90a3a45948fd831f06ae091c1a98245067608cc0638a970076016c28c82e680b70394173400580b60174002811080bb016c32e81f900060014087405b800a062c0df81f906520174300826100b605c4084800102361e0a02ec65d00ba0aa4082939a80bb062c197800106ae439c02e817880df040c22786a30d4a0dd201cc21310fd00460028b61002204940b3832504e1004600080cc800b095401c865d00fe00440fc806f09260414080911313f213041ab81af043a005c0c0811f069600140bb92cb062e15b410c406f8072197403f806f01b203f410687ae80df00440fc865d003a01d4252800105fe183c1ff87828023095401c865d003a01e403f801100de025a008c0390cba4c0c00e807900fe004410687af066603f408e4011803a01d403c80d909d6004204bc0970f5e4e9c186406f820a1fe201cc07f00724c3432e801d2b6201bc36587a3050100e600e8f3b06521df4089928f020207ec03f95350a4a08b403c80ab007200043c14113803a01e40fd80ab1e760ca413c87f8815701bc32e801d00fe1e8c097930d2b621b2c140406f820a166201cc1fb0f561ba2005c00b1e76002c1eb849d0f4a0f5c24e93c3001f002c1eb815280170f5c01c91b7001e177c31285ef170e0b3c1c0800b0b5e05aa01cc32f07ae177c1c0800d27f601bc12c80010e160c4c3d0400f87ae1c8c0a083d70bbe480401c80ab1f6e0e0400794a90c66003457781b306de0d949e686e505b20a5a01cc3d70bbe0df490081410702003ca54800927f646dc2f993ed0226110431285bd0dc60ce43bc849d0a3a011c8ff851300720c5c7d84141828200047f641538bbe4fec592414180020bbc1eb80ab21d504ae0168156823b02dc0ac820680ab05ec5f58055182d03e613180e1877a)) (q (ReplayFast.packedGroup 6 0x1ac1e5865d001600440738033230a3b448aa903d075a00b41048156806701ac015800b0cba0f2c019827100c2004407383b7048600241cb800121ce43140958fec8067004418a864100b900ae2f2865d005600cc8d1402b80d619740cc848d0056471c17f402b81ce0044005806b0cba0f2c8d984ed00da139c2638069062a0ecc0468457048627d400090e71fda3a94862835f219e07fc01681c10832055c28b864f024a00ac696406fa1d2007c092406d9d9a3ec48bf918122a21f6c872406b800a01a600580110151018603f818a80bb1c4c02cc26500b1013e1ce829f03c9013617690f9012d012e1ee800f0096188c033404b801e09c401ac5dd099a00040cd8fec804f18643808707001e08140b18214801f1c2c2ee800f004d004e2b681ca801f003c00980c10ff1004e007870b0bba05541bc825700260f4424686c90d960d5c39d8adf099e0d5419491fb28ea067c52180348027055432e835500e9003e00781b70ff1003e1bc870b06ae0d2c0fa85dd099a012c32e813504ae1c2c2ee86c908961a8c07286cb05be0d4432e84f700260f34007837b057601ac03784090981012e38585dd004f0b7c3124021804e2e3c0108a6f015a00040a281cf00f101260248008804f000410b865d004e002400080ba804f07d49d5817f0d9643da010c02103e6009c32e807f0096023403a404b804207cc013865d00fe000c0218d5100ea356410b848d0ee2154469b866d039a0d2c66240218042009c8418b8f000635442a98b1b03ce009c0218271009e35240258d37009a19b4068858910aa209421c8387225232740e79126809f2c6c5c781e7008605440278d5727860cac00481cf193a05a49948366809f2c6c0a88b8f000635442a981cf00c1012e246808a804f0174010cb1b0a220c9400493c31aad005e24e80868007000c01084570b3212ea001c02108ae01a466b80170cba009c001804a804f008422b806900f6335a010cd15004e05340108d13009e3462010c0172b620084013c06d1a2e005c68c834b1976061498f802680db07d49d5801680d301a41d9806d006e2972036c04100da02bc68a806903fa005c05f93ab1a2d01b603481fd1a2a005c98f93ab191a345c1c4804080d334541d980011a2611e40648d13008207bc68a80170002010c9e1866b1306345a013c1751919005e5f4801701321324024402180da053200bc02108ae009c25d80170099009e01084571a2a345c5f4801d008201a4013813680d30dac52e847d0aee03dc66b402180820074010800121ae11445f4808d14ba04dc034848b0c5a3aa2010cd1508a22fa46898d170002010408581ef1386008452e409994ba2fa4000801d008201a432e82171d55016e02d915b085d0226592826480e3086c05a405b872208ec08c400998422ad402d8c0300122f1c0a7831928fa306409c86c100e22d24044856118260594050408998422ad402d8c0300122f1c0a7831928fa1a6460c4009801207f479b80091842016c60186c1156a04e436580a480f3030476d405b80f2002660c8c210ee2016c50981f117de062409180090112026442b8b4910ce4f74050c34b17a102662aa809880f31a642b28b4900e3064c02d8a13014601c402c807918421db45f780c10cba048c004869d1e9e157c6094079980601c402c8c2102761e6c5f740718326016c50980a3000207f42ca94a50cba048c78b405b804e016c5a48c21156a115c0468c190aaa4a7442b87b304222fba02dcc21156a0d2c5e8872101ea115c0468c1903de4af45f74055824643a2013c1f9003a03aa012c1f303b6034c06a8025037100863358042802f07e40504009801254c407040098a6e1a6405e80210aa2005c29b80550b0e07d4004834b0002009c329865d029500262c38a11061604f48de81870696478c000865301621b1c0048f16804302f409780bd00aa061c29b801703ea285c60e847503e2161c61080210696000432e812317aa009c86b90a701621e5c24c82cd177a038c33b80791795008601080010cba048c8584021957207d42c380fb06322f2c1a5802703a5005e05e80c701f201540108c1d184211cc02d83b3157230844a68951098e039c32e8123002e016407d95bb00562f2c92b8c0e80b7307455c8c210eee543442d8877000a0004091868916c20a2a010c0c700aa03e405e85370aa20004010865d00e2016c02c407180422f7c60c83a10de2181c0a1402198321dbc55983a11282061c0f9807f0002197400b80590dc202cc010845700e2441c90f80b701720d2c0ac827e804330643b7868b112a19a45db8bf7091a0082059c87d10f6211443380b30e721c642984017800207cc3bd8b6100760cac1a580170295031e29b808d278d02f6a9880ee8167127c25593bb181102ae11480de813f062c01d409b800243a40a48122811f0b2c06e809b078101f62548270805f08f4017405380fa014a010c1f9038d006e010801a811b124401b406b899e16f2032c04504bd016602c808f00d6306a02ccbf1011e306c02c8bbb183e308c3278065142a07f43be80b108ee197404f8b4b24062adc60281ed03ae2fec0718677091602342858597181a0e2c8b3409f811e306c02c8bbb0cba019450a8c1f08ee02c4611864f032607a406081d71e8a122c5fd406583fa019202cc08f18361df402c92911429) (q (ReplayFast.packedGroup 6 0x263fc94b1000500163fc8003098e058400080170369000e00180010ff2004c02640038ff2000c00287f9001200ec00e836d0002528c01e85390ff2528c00082870a66006419d86a5234a049a004c00500121fe400b94a3000243a4008800f001a177400f820f0016009c17f401180221fe2004c7f9236e0042002c7f9002a004400090e9002a00143a087f92946003c00685dd0c46007c0048017041d00563fc803d00460bfa009c0030ff1002e58f864f00410016005865d07660012005c9f30cba0ecc88291a2800b435c874800521cd00260048040800b19f413a800480130334261800900163c449fe80068017002400590d708523c449fe940300060bb2004c0090016004a004c0090027435c21290e480130024003804503060f64008c003015100260088f10800f000c00a801b004a001c01f8f80800f00541ec90d70036242c389865d21d209c47f680070026103c00482eb21a9009609682ec8037006c00a83d921ae1974874850d000d006e02180158e26242c1448058802310c4872400d801e0e7a004c06523f1000e0008011000600240d881b709fe00dc3ef87828013197400881b7000606c40da821721d1000e00881a5036e06c40d680450006003c88293f90bbe002c1e684f90052435c173802b025200248fe4003801a000c1ec8011035a06dc2c990d703620f3c029802b002a00ca006c011036e1a6400d8011035a01140178841004600941308003001a0f2ca0590d702e600aa006c011035a00bc1f3800d007203ca00dc65d00aa00440d281ad152e017c54b8045004a008c0178095060a02aa001c003002206b40d28045036e0dfc9ed81b109f247742d2801b251600d43ad82410049006e01883030a0e142400d802c8007000c19140438006020a006c00300190026004808e807f000c0a3403b800606aa01cc003297100de0018200802b000c00a40358006045a019c009051d00be00182bc805b0024126402b8006024a012c0030fa5008e00194328033000c30a401780065292009c003264d004600180c08013000c185400580223cec0028a55002633e418a80090042340400b868d19fd004e009801786560cbc024401380121b2c680802115f256a42be40098006002400082a3093a00260098cf500121594680800119ba19743a0854521dd00260048b6e80275354008c01119f2363c073801680232954001c1f90022000c0754009801200dc52a40098326000407382350cba1d0402b4003800200447528003002202a401180030056004400283e50032004407f8005091a00ac00183e500260d5c20680c500020a6408d80250012010a009c2c503f20694018802c801307e4004811b00261974015808d0022067c1a683b102da039402d84e305f900b605b93c1008e484a00cc0230236009400c801300061974015801105360cc40008ad302460bdc85f90f300724162011c019000607e4015808d002247ec302802307ca02a414d803a804707e4008810901a614748b28b79001247ec00980030cba00ac01181e5080e101411380e5005a04341ce8521018500b60fc80110212034c004851d22ca2de420291fb00261974015818b08da0cc4161804f23c1008e0fc808d0022008c3024025898e0064009865d0056004412d86cb0002048c1494023800600ac1f24009804a0044001826503f20044011851d22ca2de400c808d001100960fc8011004614748b28b790032023400481f90022008c8fd8109002619740c580e519c227e2011c023000a1234000811b01fe00640fc808d002200240c583290ab61e0a004c041000200245f6812300ee2f9a011c0410002046c008801e8033000c008824280272d8400281f927863cdc001802b00220f9489c8003152e4f0c378865d005600440738001024600b2001c00100062d84009811b001e2a42009c00316c2001424681f90cba004408491fb01a6018c4fc40038032004c9358013020e000c012912901fe04c40fc865d00560044117802f0e2e008c0398305013500be009801100cd000e009862d091a041c09883950802006407f915b000644a4012c33101d209c2001c03f03f219740158085000600040484019802618b41d9839503f21974015801101ce459408491fb083e06440f2800120a642e475281951fd9004e0088019002618842ee80251f2a02340fc802b0022181408d802f05a2029a017c01100a2065c35040258022006400985dd0c4249d43ad875703f200ac04680250c0a046c27f811b00220064015808d036e11bc0f080710621009600880190026177431081f900560234302811b09f50066007818a802700bc015808d0066004c01280350096006201ac04b09e9009693a801300661d5c32e8011004a45948fd84c10a690096015811b04e200d427d4013806649d43ac80112bce00bc1e8861b00264e04258805d0cba00ac00883ed023645948fd84c103a1004e00895e703f200ac046805d07da046c08480250002004a02ec65d00221394000806e80671b2c00089e2805f00440028088805b43cc7559059005e42fa015c00b0022090c008800b00d61974015802d0066017481d808100c2002433f8fec80bb002c04e8011001601ac32e802b005a00cc02e8271064a049202ec01100c2027c004867f151900ce8c28ed1231201f481e824905de027c7da402d8056) (ReplayFast.packedGroup 0 0xcba1fe400184c70002001400493f9000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31745 : (runProg 6 (evenMask 217) (s31745,get4 s31745 0) p31745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h44 h76 h82 h86 h88 h90 h94 h96 h102 h108 h120 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R Z7224 u82 82),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4769,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1917,Z5294,Z1917,Z1917⟩,⟨Z2647,Z6435,Z2647,Z2647⟩⟩,⟨⟨(R Z188 u76 76),Z3830,Z7422,(R Z188 u76 76)⟩,⟨(R u22 Z1080 22),(R Z4898 u120 120),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2051,Z5609,Z2051,Z2051⟩,⟨Z2875,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2875,Z2875⟩⟩,⟨⟨Z386,(R Z4094 u76 76),(R (R Z7600 u44 44) u108 108),Z386⟩,⟨Z1369,(R (R Z5022 u76 76) u102 102),Z1369,Z1369⟩,⟨Z2189,(R (R Z5787 u120 120) u126 126),Z2189,Z2189⟩,⟨Z3099,(R Z6932 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),Z4574,(R (R Z7844 u44 44) u108 108),(R u79 Z645 79)⟩,⟨(R Z1761 u102 102),(R Z5163 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5963 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R (R (R Z7260 u44 44) u82 82) u108 108),(R u65 Z31 65)⟩,⟨Z965,Z4805,Z965,Z965⟩,⟨Z1936,(R (R Z5311 u120 120) u126 126),Z1936,Z1936⟩,⟨Z2689,Z6591,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z238 65),Z3876,(R Z7494 u88 88),(R u65 Z238 65)⟩,⟨Z1153,(R (R Z4920 u76 76) u126 126),Z1153,Z1153⟩,⟨Z2084,(R Z5637 u126 126),Z2084,Z2084⟩,⟨(R u113 Z2943 113),(R Z6798 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4164,(R (R Z7681 u44 44) u108 108),(R u65 Z446 65)⟩,⟨(R u26 Z1408 26),(R Z5043 u76 76),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2326,(R (R Z5806 u102 102) u126 126),Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R (R Z6977 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z702,(R Z4648 u126 126),Z702,Z702⟩,⟨Z1799,(R Z5186 u126 126),Z1799,Z1799⟩,⟨(R u49 Z2522 49),Z6063,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3399,(R (R Z7140 u44 44) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R Z7288 u82 82),(R u65 Z65 65)⟩,⟨Z982,Z4839,Z982,Z982⟩,⟨Z2010,Z5466,Z2010,Z2010⟩,⟨(R u113 Z2738 113),Z6672,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3990,(R Z7530 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1194 22),(R (R Z4957 u76 76) u102 102),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2133,Z5683,Z2133,Z2133⟩,⟨(R u26 Z2984 26),Z6849,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4238,(R (R Z7761 u44 44) u108 108),(R (R Z506 u76 76) u90 90)⟩,⟨(R u94 Z1481 94),Z5066,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2354,(R Z5834 u126 126),Z2354,Z2354⟩,⟨(R Z3203 u30 30),Z7018,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4710 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1830,(R Z5238 u102 102),Z1830,Z1830⟩,⟨(R u113 Z2539 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3465,Z7172,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R (R Z7357 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4872 u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2035,(R Z5491 u120 120),Z2035,Z2035⟩,⟨(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R Z6714 u82 82),(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4038 u120 120),(R Z7555 u88 88),(R u79 Z344 79)⟩,⟨(R u26 Z1292 26),(R Z4992 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2167,(R (R Z5760 u102 102) u126 126),Z2167,Z2167⟩,⟨(R u127 Z3049 127),Z6899,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z579,(R Z4366 u126 126),Z7813,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5124 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2378,Z5858,Z2378,Z2378⟩,⟨(R u127 Z3254 127),(R Z7047 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4744 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1866 u108 108),(R Z5274 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2572 113),Z6288,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3550,(R Z7201 u82 82),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z7235 u82 82),(R u65 Z19 65)⟩,⟨(R u26 (R u22 Z875 22) 26),(R Z4775 u102 102),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨(R Z1922 u102 102),Z5299,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2665,Z6539,Z2665,Z2665⟩⟩,⟨⟨(R Z192 u76 76),Z3858,Z7450,(R Z192 u76 76)⟩,⟨(R u22 Z1088 22),(R (R Z4902 u120 120) u126 126),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2056,Z5615,Z2056,Z2056⟩,⟨Z2882,(R Z6765 u88 88),Z2882,Z2882⟩⟩,⟨⟨(R Z400 u88 88),(R Z4108 u76 76),Z7617,(R Z400 u88 88)⟩,⟨Z1381,(R (R Z5027 u76 76) u102 102),Z1381,Z1381⟩,⟨Z2230,(R Z5792 u102 102),Z2230,Z2230⟩,⟨Z3110,(R Z6947 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z656 79),(R Z4604 u102 102),(R (R Z7848 u44 44) u108 108),(R u79 Z656 79)⟩,⟨Z1770,Z5170,Z1770,Z1770⟩,⟨(R Z2476 u44 44),Z6007,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3325,(R Z7094 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R Z7268 u82 82),(R u1 Z36 1)⟩,⟨Z970,(R Z4810 u120 120),Z970,Z970⟩,⟨Z1940,Z5436,Z1940,Z1940⟩,⟨(R Z2696 u120 120),(R (R Z6611 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z256,Z3880,(R Z7500 u88 88),Z256⟩,⟨Z1171,(R (R Z4928 u76 76) u102 102),Z1171,Z1171⟩,⟨Z2109,(R Z5647 u120 120),Z2109,Z2109⟩,⟨(R u113 Z2953 113),(R Z6803 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4194,Z7738,(R u65 Z452 65)⟩,⟨(R u96 Z1425 96),(R (R Z5048 u76 76) u120 120),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2338,(R (R Z5811 u102 102) u120 120),Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z6994,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4661 u120 120),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1812,(R Z5190 u120 120),Z1812,Z1812⟩,⟨(R u113 Z2527 113),(R (R Z6084 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3436,Z7155,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3724,Z7305,(R Z87 u82 82)⟩,⟨Z986,(R Z4846 u120 120),Z986,Z986⟩,⟨Z2019,(R Z5472 u126 126),Z2019,Z2019⟩,⟨(R u113 Z2745 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4002,(R Z7536 u88 88),(R u15 Z308 15)⟩,⟨(R Z1207 u32 32),(R (R Z4963 u76 76) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2141,Z5694,Z2141,Z2141⟩,⟨(R (R Z3013 u90 90) u126 126),Z6866,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R Z510 u90 90),Z4246,Z7766,(R Z510 u90 90)⟩,⟨(R Z1499 u95 95),(R Z5070 u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2358,(R Z5840 u120 120),Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R (R Z7027 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4722 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1843 u44 44),Z5245,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2543 49),(R Z6203 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3506,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z158,Z3793,(R (R Z7389 u44 44) u108 108),Z158⟩,⟨(R u22 Z1025 22),Z4879,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2039,Z5497,Z2039,Z2039⟩,⟨(R u63 Z2814 63),(R Z6734 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z359,Z4043,(R (R (R Z7559 u44 44) u88 88) u108 108),Z359⟩,⟨(R u26 Z1302 26),(R (R Z4999 u76 76) u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2171,Z5770,Z2171,Z2171⟩,⟨(R u127 Z3061 127),(R Z6905 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4454,(R (R Z7823 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5150,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2396 u102 102),(R Z5863 u120 120),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7051 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4748 u76 76) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1870 u108 108),(R Z5278 u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2597 49),(R (R Z6332 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3570,(R (R Z7206 u82 82) u88 88),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R Z7250 u82 82),(R u65 Z23 65)⟩,⟨Z940,Z4780,Z940,Z940⟩,⟨Z1928,Z5303,Z1928,Z1928⟩,⟨Z2671,Z6555,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z212 1),Z3862,Z7471,(R u1 Z212 1)⟩,⟨(R (R u22 Z1097 22) u30 30),(R Z4908 u76 76),(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2074,(R (R Z5622 u102 102) u120 120),Z2074,Z2074⟩,⟨Z2912,Z6777,Z2912,Z2912⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4112 u76 76) u120 120),(R (R Z7626 u44 44) u108 108),(R Z405 u88 88)⟩,⟨(R Z1392 u95 95),(R (R Z5033 u76 76) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2237 u108 108),(R Z5797 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3120 u108 108),(R (R (R Z6954 u44 44) u88 88) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z669,(R (R Z4612 u102 102) u120 120),Z669,Z669⟩,⟨Z1783,Z5176,Z1783,Z1783⟩,⟨(R Z2501 u108 108),Z6015,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3353,(R (R Z7102 u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R Z7276 u82 82),(R u1 Z40 1)⟩,⟨Z974,Z4828,Z974,Z974⟩,⟨Z1944,(R Z5442 u126 126),Z1944,Z1944⟩,⟨Z2700,Z6623,Z2700,Z2700⟩⟩,⟨⟨(R u22 Z263 22),Z3886,(R Z7510 u88 88),(R u22 Z263 22)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4932 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2115,(R (R Z5651 u120 120) u126 126),Z2115,Z2115⟩,⟨Z2961,Z6816,Z2961,Z2961⟩⟩,⟨⟨(R u26 Z469 26),Z4208,Z7744,(R u26 Z469 26)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5053 u76 76) u126 126),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2344,(R (R (R Z5815 u102 102) u120 120) u126 126),Z2344,Z2344⟩,⟨(R Z3175 u126 126),Z6999,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4672 u126 126),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1817,Z5212,Z1817,Z1817⟩,⟨(R u113 Z2531 113),Z6096,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,(R (R Z7163 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R Z7313 u88 88),(R u1 Z104 1)⟩,⟨Z990,Z4863,Z990,Z990⟩,⟨Z2027,(R (R Z5478 u102 102) u120 120),Z2027,Z2027⟩,⟨(R u22 Z2769 22),(R (R Z6687 u44 44) u108 108),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4016 u102 102),(R Z7542 u88 88),(R u15 Z320 15)⟩,⟨Z1274,(R (R Z4982 u76 76) u102 102),Z1274,Z1274⟩,⟨Z2145,(R Z5705 u120 120),Z2145,Z2145⟩,⟨(R (R Z3017 u90 90) u126 126),(R (R Z6876 u44 44) u108 108),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4251 u126 126),(R (R Z7787 u44 44) u108 108),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5095,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2362,(R Z5847 u120 120),Z2362,Z2362⟩,⟨(R u63 Z3241 63),Z7033,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4733 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1850,(R Z5255 u120 120),Z1850,Z1850⟩,⟨(R u49 Z2547 49),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3530,(R Z7190 u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z165,Z3800,(R Z7402 u88 88),Z165⟩,⟨Z1064,Z4887,Z1064,Z1064⟩,⟨Z2043,Z5504,Z2043,Z2043⟩,⟨(R u127 Z2847 127),(R Z6748 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z372,(R Z4054 u76 76),(R Z7563 u88 88),Z372⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5014 u76 76),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2181,Z5775,Z2181,Z2181⟩,⟨Z3071,(R Z6910 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z618,Z4464,Z7828,Z618⟩,⟨Z1733,Z5155,Z1733,Z1733⟩,⟨(R (R Z2400 u102 102) u126 126),(R (R Z5867 u120 120) u126 126),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u63 Z3267 63),Z7066,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4753,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1887,(R Z5283 u102 102),Z1887,Z1887⟩,⟨(R u113 Z2622 113),(R Z6375 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3578,(R (R Z7212 u82 82) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7254 u82 82),(R u65 Z27 65)⟩,⟨Z950,Z4800,Z950,Z950⟩,⟨Z1932,(R Z5307 u120 120),Z1932,Z1932⟩,⟨Z2682,Z6579,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z226 65),Z3869,Z7484,(R u65 Z226 65)⟩,⟨Z1129,(R Z4914 u76 76),Z1129,Z1129⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5629 u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u49 Z2929 49),Z6790,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4140,Z7645,(R u65 Z434 65)⟩,⟨(R u26 Z1397 26),(R Z5038 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2300,(R (R Z5801 u102 102) u126 126),Z2300,Z2300⟩,⟨Z3124,(R Z6958 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z694 u30 30),Z4636,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1789,(R Z5180 u120 120),Z1789,Z1789⟩,⟨(R Z2505 u108 108),Z6028,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3393,Z7117,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R (R (R Z7283 u44 44) u82 82) u108 108),(R u1 Z44 1)⟩,⟨Z978,Z4834,Z978,Z978⟩,⟨Z2002,(R Z5451 u120 120),Z2002,Z2002⟩,⟨(R u113 Z2727 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z284,Z3981,(R (R (R Z7526 u44 44) u88 88) u108 108),Z284⟩,⟨(R u22 Z1185 22),(R (R Z4936 u76 76) u126 126),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2125,(R Z5669 u120 120),Z2125,Z2125⟩,⟨(R u26 Z2980 26),Z6839,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u26 Z475 26),Z4224,Z7752,(R u26 Z475 26)⟩,⟨(R Z1471 u30 30),Z5058,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2349,Z5824,Z2349,Z2349⟩,⟨(R Z3199 u30 30),(R (R Z7011 u44 44) u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z719,(R Z4692 u126 126),Z719,Z719⟩,⟨Z1822,(R Z5219 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2535 113),Z6131,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,Z7168,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R Z7318 u88 88),(R u65 Z118 65)⟩,⟨Z1006,(R Z4867 u126 126),Z1006,Z1006⟩,⟨Z2031,Z5484,Z2031,Z2031⟩,⟨(R (R (R Z2801 u86 86) u120 120) u126 126),Z6700,(R (R (R Z2801 u86 86) u120 120) u126 126),(R (R (R Z2801 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),Z4028,(R Z7548 u88 88),(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),(R Z4987 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2155,(R Z5756 u102 102),Z2155,Z2155⟩,⟨(R u63 Z3031 63),(R Z6884 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4346,Z7796,(R u79 Z555 79)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z5117,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨Z2367,(R (R Z5851 u120 120) u126 126),Z2367,Z2367⟩,⟨(R u127 Z3249 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4739 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1857,Z5269,Z1857,Z1857⟩,⟨(R u49 Z2551 49),Z6247,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3539,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z179,Z3826,(R Z7409 u88 88),Z179⟩,⟨(R Z1074 u86 86),Z4892,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2047,(R Z5508 u126 126),Z2047,Z2047⟩,⟨(R Z2855 u120 120),(R Z6752 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z378,(R Z4072 u76 76),(R (R Z7573 u44 44) u108 108),Z378⟩,⟨Z1362,(R (R Z5018 u76 76) u120 120),Z1362,Z1362⟩,⟨(R Z2185 u108 108),(R Z5783 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3093,(R Z6915 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z630 15),(R Z4502 u120 120),(R (R Z7836 u44 44) u108 108),(R u15 Z630 15)⟩,⟨Z1752,(R Z5159 u102 102),Z1752,Z1752⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5872 u120 120) u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7085 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4763,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1894,(R Z5289 u120 120),Z1894,Z1894⟩,⟨(R u113 Z2633 113),(R Z6395 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3593,(R Z7217 u82 82),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7225 u82 82),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4771,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5295 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2658,Z6455,Z2658,Z2658⟩⟩,⟨⟨(R Z189 u76 76),Z3831,(R (R Z7429 u44 44) u108 108),(R Z189 u76 76)⟩,⟨(R u22 Z1082 22),Z4899,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2052,Z5610,Z2052,Z2052⟩,⟨Z2878,(R Z6761 u82 82),Z2878,Z2878⟩⟩,⟨⟨Z390,(R Z4095 u76 76),Z7603,Z390⟩,⟨Z1370,(R (R Z5024 u76 76) u102 102),Z1370,Z1370⟩,⟨(R Z2212 u44 44),(R Z5788 u126 126),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3101,Z6934,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z646 79),(R Z4588 u126 126),(R (R Z7845 u44 44) u108 108),(R u79 Z646 79)⟩,⟨Z1762,(R (R Z5164 u102 102) u126 126),Z1762,Z1762⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5973 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R Z7091 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R Z7262 u82 82),(R u65 Z32 65)⟩,⟨Z966,Z4806,Z966,Z966⟩,⟨Z1937,(R Z5312 u126 126),Z1937,Z1937⟩,⟨Z2693,Z6595,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z239 65),Z3877,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u65 Z239 65)⟩,⟨Z1154,(R Z4922 u76 76),Z1154,Z1154⟩,⟨Z2086,Z5639,Z2086,Z2086⟩,⟨(R u113 Z2946 113),(R Z6799 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4176,Z7686,(R u65 Z447 65)⟩,⟨(R u26 Z1409 26),(R (R Z5044 u76 76) u120 120),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2328,(R Z5807 u102 102),Z2328,Z2328⟩,⟨(R u63 Z3140 63),Z6980,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4652,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1800,(R Z5187 u120 120),Z1800,Z1800⟩,⟨(R u49 Z2524 49),Z6071,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,Z7143,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R Z7290 u82 82),(R u65 Z66 65)⟩,⟨Z983,(R Z4840 u102 102),Z983,Z983⟩,⟨Z2013,Z5469,Z2013,Z2013⟩,⟨(R u113 Z2739 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3992,(R Z7533 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1195 22),(R Z4958 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2134,Z5689,Z2134,Z2134⟩,⟨Z2994,(R (R Z6851 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R Z507 u76 76),Z4240,(R (R Z7762 u44 44) u108 108),(R Z507 u76 76)⟩,⟨(R u94 Z1482 94),Z5067,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2355,(R Z5835 u120 120),Z2355,Z2355⟩,⟨(R u63 Z3232 63),Z7019,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4712 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1831,Z5241,Z1831,Z1831⟩,⟨(R u113 Z2540 113),(R (R Z6152 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R (R Z7174 u82 82) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,Z7360,(R u65 Z130 65)⟩,⟨(R Z1021 u88 88),(R (R Z4873 u102 102) u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2036,Z5492,Z2036,Z2036⟩,⟨Z2806,Z6727,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),(R Z4040 u120 120),(R Z7556 u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1296 26),(R (R Z4993 u76 76) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2168,Z5761,Z2168,Z2168⟩,⟨(R u127 Z3050 127),(R Z6901 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z582,Z4438,Z7816,Z582⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5125,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2381,(R Z5859 u126 126),Z2381,Z2381⟩,⟨(R u127 Z3255 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4745 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1867,Z5275,Z1867,Z1867⟩,⟨(R u113 Z2573 113),Z6311,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3551,(R (R Z7202 u82 82) u88 88),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R Z7236 u82 82),(R u65 Z20 65)⟩,⟨(R u26 (R u22 Z881 22) 26),Z4776,(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨Z1925,(R Z5300 u120 120),Z1925,Z1925⟩,⟨Z2666,Z6547,Z2666,Z2666⟩⟩,⟨⟨(R Z193 u76 76),Z3859,Z7451,(R Z193 u76 76)⟩,⟨(R u22 Z1089 22),(R Z4903 u126 126),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2061,(R Z5616 u126 126),Z2061,Z2061⟩,⟨Z2883,Z6766,Z2883,Z2883⟩⟩,⟨⟨Z401,(R (R Z4109 u76 76) u120 120),(R (R Z7623 u44 44) u108 108),Z401⟩,⟨(R Z1388 u95 95),(R (R (R Z5028 u76 76) u102 102) u126 126),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2231,(R (R Z5793 u102 102) u120 120),Z2231,Z2231⟩,⟨Z3112,(R Z6949 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z657 79),(R Z4606 u102 102),Z7850,(R u79 Z657 79)⟩,⟨Z1771,Z5173,Z1771,Z1771⟩,⟨(R Z2477 u44 44),Z6008,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3328,Z7097,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,(R Z7270 u82 82),(R u1 Z37 1)⟩,⟨Z971,Z4811,Z971,Z971⟩,⟨Z1941,Z5439,Z1941,Z1941⟩,⟨Z2697,(R (R Z6612 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R u22 Z259 22),Z3881,(R Z7505 u88 88),(R u22 Z259 22)⟩,⟨Z1174,(R Z4929 u76 76),Z1174,Z1174⟩,⟨Z2110,Z5648,Z2110,Z2110⟩,⟨(R u113 Z2955 113),(R Z6804 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z4202,Z7739,Z455⟩,⟨(R u96 Z1427 96),(R Z5049 u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2339,(R Z5812 u102 102),Z2339,Z2339⟩,⟨(R u127 Z3164 127),(R (R Z6996 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z710,(R Z4663 u120 120),Z710,Z710⟩,⟨Z1813,(R (R Z5191 u120 120) u126 126),Z1813,Z1813⟩,⟨(R u113 Z2528 113),Z6091,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,Z7156,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R Z7308 u88 88),Z88⟩,⟨Z987,Z4847,Z987,Z987⟩,⟨Z2022,(R Z5473 u102 102),Z2022,Z2022⟩,⟨Z2753,(R (R Z6680 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z4004,(R Z7537 u88 88),(R u15 Z309 15)⟩,⟨Z1235,(R Z4964 u76 76),Z1235,Z1235⟩,⟨Z2142,Z5696,Z2142,Z2142⟩,⟨(R (R Z3014 u90 90) u126 126),Z6867,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4248,Z7768,(R (R Z511 u76 76) u90 90)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5071,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2359,Z5841,Z2359,Z2359⟩,⟨(R u63 Z3237 63),(R (R Z7029 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4724 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1845,(R Z5246 u126 126),Z1845,Z1845⟩,⟨(R u49 Z2544 49),(R Z6211 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3510,(R Z7185 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z159,Z3794,(R (R Z7390 u44 44) u108 108),Z159⟩,⟨(R u22 Z1031 22),(R Z4880 u120 120),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2040,Z5499,Z2040,Z2040⟩,⟨(R u63 Z2815 63),Z6735,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z365,Z4044,(R (R (R Z7560 u44 44) u88 88) u108 108),Z365⟩,⟨(R u26 Z1303 26),(R Z5000 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2172,(R Z5771 u120 120),Z2172,Z2172⟩,⟨(R u127 Z3062 127),(R Z6907 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4458 u120 120),(R (R Z7824 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5152,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2397 u126 126),Z5864,(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3264,(R Z7052 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z762 15),(R Z4749 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R Z5280 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2598 49),Z6343,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,(R (R Z7208 u82 82) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7251 u82 82),(R u65 Z24 65)⟩,⟨Z941,(R Z4781 u120 120),Z941,Z941⟩,⟨Z1929,(R Z5304 u120 120),Z1929,Z1929⟩,⟨Z2672,Z6559,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z213 1),Z3863,Z7472,(R u1 Z213 1)⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z4911 u76 76),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5623 u102 102),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u49 Z2920 49),(R Z6779 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4116 u76 76),Z7628,(R u1 Z411 1)⟩,⟨(R Z1393 u95 95),(R Z5034 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2238 u108 108),(R Z5798 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3121 u108 108),(R Z6955 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z671,(R Z4616 u102 102),Z671,Z671⟩,⟨Z1786,(R Z5177 u126 126),Z1786,Z1786⟩,⟨(R Z2502 u108 108),Z6019,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3357,Z7105,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R Z7277 u82 82),(R u1 Z41 1)⟩,⟨Z975,(R Z4829 u102 102),Z975,Z975⟩,⟨Z1978,Z5444,Z1978,Z1978⟩,⟨(R u49 Z2706 49),(R (R Z6636 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z265,(R Z3974 u76 76),(R Z7511 u88 88),Z265⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4933 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2116,(R Z5652 u126 126),Z2116,Z2116⟩,⟨Z2965,Z6817,Z2965,Z2965⟩⟩,⟨⟨(R u26 Z471 26),(R Z4218 u102 102),Z7746,(R u26 Z471 26)⟩,⟨Z1467,(R (R Z5054 u76 76) u120 120),Z1467,Z1467⟩,⟨Z2345,(R (R Z5816 u102 102) u126 126),Z2345,Z2345⟩,⟨Z3185,Z7000,Z3185,Z3185⟩⟩,⟨⟨Z715,Z4678,Z715,Z715⟩,⟨Z1818,(R Z5213 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2532 113),(R Z6103 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R (R Z7164 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u65 Z115 65)⟩,⟨Z991,Z4864,Z991,Z991⟩,⟨Z2028,(R Z5479 u102 102),Z2028,Z2028⟩,⟨(R u22 Z2773 22),(R (R Z6688 u44 44) u108 108),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u79 Z328 79),Z4018,(R Z7544 u88 88),(R u79 Z328 79)⟩,⟨Z1280,(R Z4983 u76 76),Z1280,Z1280⟩,⟨Z2146,(R (R Z5706 u120 120) u126 126),Z2146,Z2146⟩,⟨Z3018,(R (R Z6877 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),(R Z4252 u126 126),(R (R Z7788 u44 44) u108 108),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5098,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2363,Z5848,Z2363,Z2363⟩,⟨(R u63 Z3242 63),Z7034,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4734 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1851,Z5256,Z1851,Z1851⟩,⟨(R u49 Z2548 49),(R Z6223 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3531,(R Z7192 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z167,Z3811,(R Z7404 u88 88),Z167⟩,⟨(R Z1070 u86 86),(R Z4888 u126 126),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2044,(R Z5505 u126 126),Z2044,Z2044⟩,⟨(R u127 Z2849 127),(R Z6749 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z375,(R Z4056 u76 76),(R Z7564 u88 88),Z375⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5015 u76 76),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2182,Z5779,Z2182,Z2182⟩,⟨Z3080,(R (R (R Z6912 u44 44) u82 82) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z619 15),(R Z4468 u126 126),Z7830,(R u15 Z619 15)⟩,⟨Z1735,(R Z5156 u126 126),Z1735,Z1735⟩,⟨Z2401,(R Z5869 u120 120),Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4755,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1891,(R (R Z5284 u102 102) u126 126),Z1891,Z1891⟩,⟨(R u113 Z2623 113),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3579,(R (R Z7213 u82 82) u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R Z7255 u82 82),(R u65 Z28 65)⟩,⟨Z960,Z4801,Z960,Z960⟩,⟨Z1933,Z5308,Z1933,Z1933⟩,⟨Z2683,(R (R Z6583 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z227 65),Z3873,Z7486,(R u65 Z227 65)⟩,⟨Z1130,(R Z4917 u76 76),Z1130,Z1130⟩,⟨(R Z2081 u120 120),Z5634,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u49 Z2930 49),Z6791,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4152,Z7650,(R u65 Z437 65)⟩,⟨(R u26 Z1398 26),(R (R Z5039 u76 76) u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2303,(R Z5802 u102 102),Z2303,Z2303⟩,⟨(R u63 Z3125 63),Z6969,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4638 u120 120),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1796,Z5181,Z1796,Z1796⟩,⟨(R u49 Z2509 49),Z6031,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3394,(R (R Z7132 u44 44) u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R (R (R Z7284 u44 44) u82 82) u108 108),(R u1 Z45 1)⟩,⟨Z979,(R Z4835 u120 120),Z979,Z979⟩,⟨Z2004,Z5452,Z2004,Z2004⟩,⟨(R u113 Z2731 113),Z6660,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3982,(R Z7527 u88 88),(R Z294 u86 86)⟩,⟨(R u22 Z1186 22),(R Z4953 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2128,(R Z5673 u102 102),Z2128,Z2128⟩,⟨(R u26 Z2981 26),Z6841,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u26 Z478 26),Z4228,(R (R Z7754 u44 44) u108 108),(R u26 Z478 26)⟩,⟨(R u94 Z1478 94),Z5063,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2350,Z5828,Z2350,Z2350⟩,⟨(R Z3200 u30 30),Z7012,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z726 15),Z4694,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1824,Z5220,Z1824,Z1824⟩,⟨(R u113 Z2536 113),Z6135,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,Z7169,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R Z7319 u88 88),(R u65 Z126 65)⟩,⟨Z1016,(R Z4868 u102 102),Z1016,Z1016⟩,⟨Z2032,Z5488,Z2032,Z2032⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6703,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4032,(R Z7549 u88 88),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),(R (R Z4988 u76 76) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2156,(R Z5757 u102 102),Z2156,Z2156⟩,⟨(R u63 Z3036 63),(R Z6887 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4354,Z7801,(R u79 Z556 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5118 u102 102),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2368,(R Z5852 u126 126),Z2368,Z2368⟩,⟨(R u127 Z3250 127),(R Z7043 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4741 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1860,Z5270,Z1860,Z1860⟩,⟨(R u113 Z2568 113),Z6255,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3540,(R Z7198 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z180,Z3827,(R Z7410 u88 88),Z180⟩,⟨Z1075,Z4894,Z1075,Z1075⟩,⟨Z2048,(R Z5595 u120 120),Z2048,Z2048⟩,⟨Z2866,(R Z6754 u82 82),Z2866,Z2866⟩⟩,⟨⟨Z379,(R Z4074 u76 76),Z7576,Z379⟩,⟨Z1363,(R Z5019 u76 76),Z1363,Z1363⟩,⟨(R Z2186 u108 108),Z5784,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3094 u44 44),(R Z6916 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),Z4506,Z7837,(R u15 Z632 15)⟩,⟨Z1753,(R Z5160 u102 102),Z1753,Z1753⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5934 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7087 u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4765 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,Z5290,Z1897,Z1897⟩,⟨(R u113 Z2634 113),(R Z6396 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3594,(R Z7218 u82 82),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R Z7231 u82 82),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4772,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1919 u102 102),Z5296,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2661,Z6463,Z2661,Z2661⟩⟩,⟨⟨Z190,Z3832,Z7432,Z190⟩,⟨(R u22 Z1083 22),(R Z4900 u126 126),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2054,Z5613,Z2054,Z2054⟩,⟨Z2880,(R Z6762 u82 82),Z2880,Z2880⟩⟩,⟨⟨Z392,(R Z4096 u76 76),Z7604,Z392⟩,⟨Z1375,(R (R Z5025 u76 76) u102 102),Z1375,Z1375⟩,⟨(R Z2214 u44 44),(R Z5789 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3106,Z6944,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z647 79),(R Z4596 u102 102),(R (R Z7846 u44 44) u108 108),(R u79 Z647 79)⟩,⟨(R Z1763 u102 102),Z5168,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2454,Z5991,Z2454,Z2454⟩,⟨Z3321,(R Z7092 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R Z7263 u82 82),(R u65 Z34 65)⟩,⟨Z967,Z4808,Z967,Z967⟩,⟨Z1938,Z5433,Z1938,Z1938⟩,⟨(R Z2694 u120 120),Z6596,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z244,Z3878,(R Z7498 u88 88),Z244⟩,⟨Z1167,(R Z4924 u76 76),Z1167,Z1167⟩,⟨Z2104,(R Z5640 u120 120),Z2104,Z2104⟩,⟨(R u113 Z2947 113),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4180 u120 120),Z7734,(R u65 Z449 65)⟩,⟨(R u26 Z1410 26),(R Z5045 u76 76),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2329,(R (R Z5808 u102 102) u120 120),Z2329,Z2329⟩,⟨Z3149,Z6981,Z3149,Z3149⟩⟩,⟨⟨(R u94 Z705 94),Z4656,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1808,Z5188,Z1808,Z1808⟩,⟨(R u113 Z2525 113),Z6079,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3433,Z7144,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z7291 u82 82),(R u65 Z68 65)⟩,⟨Z984,Z4842,Z984,Z984⟩,⟨Z2015,(R Z5470 u120 120),Z2015,Z2015⟩,⟨(R u113 Z2743 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3998,(R (R (R Z7534 u44 44) u88 88) u108 108),(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1198 22),(R Z4959 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2135,(R Z5690 u120 120),Z2135,Z2135⟩,⟨Z3005,Z6853,Z3005,Z3005⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4242 u120 120),Z7763,(R (R Z508 u76 76) u90 90)⟩,⟨(R u94 Z1483 94),Z5068,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2356,(R (R Z5836 u120 120) u126 126),Z2356,Z2356⟩,⟨(R u63 Z3233 63),Z7020,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4714,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1834,Z5243,Z1834,Z1834⟩,⟨Z2541,Z6163,Z2541,Z2541⟩,⟨Z3498,(R Z7176 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3769,Z7368,Z141⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4874 u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2037,(R Z5493 u126 126),Z2037,Z2037⟩,⟨(R u63 Z2808 63),Z6729,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z349,Z4041,(R (R (R Z7557 u44 44) u88 88) u108 108),Z349⟩,⟨(R u26 Z1297 26),(R Z4995 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2169,Z5764,Z2169,Z2169⟩,⟨(R u127 Z3051 127),(R Z6902 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z586,Z4444,Z7817,Z586⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5126 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2387,(R Z5860 u120 120),Z2387,Z2387⟩,⟨(R u127 Z3257 127),(R Z7049 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z758,(R Z4746 u76 76),Z758,Z758⟩,⟨(R Z1868 u108 108),(R Z5276 u126 126),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2575 113),Z6319,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3564,(R (R Z7203 u82 82) u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R Z7237 u82 82),(R u65 Z21 65)⟩,⟨Z917,Z4777,Z917,Z917⟩,⟨Z1926,Z5301,Z1926,Z1926⟩,⟨Z2667,(R (R Z6551 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨Z194,Z3860,Z7459,Z194⟩,⟨(R u22 Z1092 22),(R Z4904 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2063,(R Z5618 u102 102),Z2063,Z2063⟩,⟨Z2884,(R (R Z6774 u44 44) u108 108),Z2884,Z2884⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4110 u76 76) u120 120),(R (R Z7624 u44 44) u108 108),(R Z403 u88 88)⟩,⟨(R Z1389 u95 95),(R Z5029 u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2235,(R (R Z5795 u102 102) u126 126),Z2235,Z2235⟩,⟨Z3115,(R Z6951 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z658 79),(R Z4608 u102 102),Z7851,(R u79 Z658 79)⟩,⟨Z1772,Z5174,Z1772,Z1772⟩,⟨Z2478,(R (R Z6011 u44 44) u108 108),Z2478,Z2478⟩,⟨Z3351,Z7098,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R (R (R Z7273 u44 44) u82 82) u108 108),(R u1 Z38 1)⟩,⟨Z972,(R Z4812 u126 126),Z972,Z972⟩,⟨Z1942,(R Z5440 u120 120),Z1942,Z1942⟩,⟨(R Z2698 u120 120),Z6615,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u22 Z261 22),Z3882,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u22 Z261 22)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4930 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2112,(R Z5649 u126 126),Z2112,Z2112⟩,⟨(R u113 Z2956 113),(R Z6805 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,Z4204,Z7741,Z459⟩,⟨Z1429,(R (R Z5051 u76 76) u120 120),Z1429,Z1429⟩,⟨Z2342,(R (R Z5813 u102 102) u126 126),Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6997,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4664 u120 120),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1814,(R Z5192 u126 126),Z1814,Z1814⟩,⟨(R u113 Z2529 113),Z6093,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3439,Z7157,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3743,(R Z7311 u88 88),(R u1 Z91 1)⟩,⟨Z988,(R Z4848 u126 126),Z988,Z988⟩,⟨Z2024,(R Z5474 u102 102),Z2024,Z2024⟩,⟨Z2767,(R (R Z6683 u44 44) u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u15 Z315 15),Z4012,(R Z7539 u88 88),(R u15 Z315 15)⟩,⟨(R u26 Z1236 26),(R (R Z4965 u76 76) u126 126),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2143,(R Z5702 u120 120),Z2143,Z2143⟩,⟨(R Z3015 u90 90),(R (R Z6874 u44 44) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z512,(R Z4249 u126 126),Z7778,Z512⟩,⟨(R (R u94 (R (R Z1551 u86 86) u90 90) 94) u126 126),(R Z5072 u126 126),(R (R u94 (R (R Z1551 u86 86) u90 90) 94) u126 126),(R (R u94 (R (R Z1551 u86 86) u90 90) 94) u126 126)⟩,⟨Z2360,Z5843,Z2360,Z2360⟩,⟨(R u63 Z3238 63),(R (R Z7030 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4728 u120 120) u126 126),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1847,Z5248,Z1847,Z1847⟩,⟨(R u49 Z2545 49),(R Z6212 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3527,(R Z7186 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z161,Z3795,Z7395,Z161⟩,⟨(R u22 Z1032 22),Z4881,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2041,Z5501,Z2041,Z2041⟩,⟨(R u63 Z2826 63),Z6746,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z366,(R Z4048 u126 126),(R Z7561 u88 88),Z366⟩,⟨(R u26 Z1304 26),(R (R Z5012 u76 76) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2179,Z5772,Z2179,Z2179⟩,⟨(R u127 Z3063 127),(R Z6908 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4460 u120 120),(R (R Z7825 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1712,Z5153,Z1712,Z1712⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z5865 u126 126),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u63 Z3265 63),(R Z7054 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4750 u76 76) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1873,(R Z5281 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2610 49),Z6347,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3574,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R (R (R Z7252 u44 44) u82 82) u108 108),(R u65 Z25 65)⟩,⟨Z948,Z4782,Z948,Z948⟩,⟨Z1930,Z5305,Z1930,Z1930⟩,⟨Z2673,Z6563,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R (R Z7481 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R (R u22 Z1101 22) u30 30),(R (R Z4912 u76 76) u102 102),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R Z2078 u102 102),(R (R Z5624 u102 102) u126 126),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u49 Z2926 49),Z6783,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4120 u76 76) u126 126),Z7630,(R u1 Z415 1)⟩,⟨Z1394,(R Z5036 u76 76),Z1394,Z1394⟩,⟨(R Z2240 u108 108),(R (R Z5799 u102 102) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3122 u108 108),(R Z6956 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4620 u102 102) u126 126),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1787,Z5178,Z1787,Z1787⟩,⟨(R Z2503 u108 108),Z6023,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3359,(R (R Z7113 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R (R (R Z7278 u44 44) u82 82) u108 108),(R u1 Z42 1)⟩,⟨Z976,Z4830,Z976,Z976⟩,⟨Z1980,Z5447,Z1980,Z1980⟩,⟨(R u49 Z2717 49),Z6648,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u22 Z267 22),(R Z3976 u76 76),(R Z7523 u88 88),(R u22 Z267 22)⟩,⟨(R Z1181 u95 95),(R (R Z4934 u76 76) u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2121,Z5665,Z2121,Z2121⟩,⟨Z2977,(R (R Z6824 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z472,(R Z4220 u102 102),Z7750,Z472⟩,⟨(R Z1469 u30 30),(R (R (R Z5055 u76 76) u120 120) u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2347,Z5819,Z2347,Z2347⟩,⟨Z3194,Z7007,Z3194,Z3194⟩⟩,⟨⟨(R u94 Z716 94),Z4680,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1819,Z5215,Z1819,Z1819⟩,⟨(R u113 Z2533 113),(R Z6115 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3454,(R (R Z7165 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R Z7316 u88 88),(R u65 Z116 65)⟩,⟨Z1004,(R Z4865 u120 120),Z1004,Z1004⟩,⟨Z2029,(R (R Z5480 u102 102) u126 126),Z2029,Z2029⟩,⟨Z2774,Z6691,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z331 79),Z4020,(R Z7545 u88 88),(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),(R Z4984 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2153,(R Z5753 u102 102),Z2153,Z2153⟩,⟨(R u63 Z3024 63),Z6881,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4318,(R (R Z7789 u44 44) u108 108),(R u79 Z550 79)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5099 u120 120),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2364,(R Z5849 u126 126),Z2364,Z2364⟩,⟨(R u63 Z3247 63),Z7036,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4736 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1854,(R Z5257 u126 126),Z1854,Z1854⟩,⟨(R u49 Z2549 49),(R Z6227 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,(R Z7193 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z173,Z3813,(R (R (R Z7406 u44 44) u88 88) u108 108),Z173⟩,⟨(R Z1071 u86 86),Z4890,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2045,(R Z5506 u120 120),Z2045,Z2045⟩,⟨(R u127 Z2850 127),(R (R Z6750 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z376,(R Z4062 u76 76),(R Z7565 u88 88),Z376⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z5016 u76 76),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R Z2183 u108 108),(R Z5780 u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3086,(R Z6913 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),Z4488,(R (R Z7834 u44 44) u108 108),(R u15 Z621 15)⟩,⟨Z1736,(R Z5157 u102 102),Z1736,Z1736⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5870 u120 120) u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),Z7080,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4760,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1892,Z5285,Z1892,Z1892⟩,⟨(R u113 Z2624 113),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,(R (R Z7214 u82 82) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R Z7256 u82 82),(R u65 Z29 65)⟩,⟨Z961,Z4803,Z961,Z961⟩,⟨Z1934,(R Z5309 u126 126),Z1934,Z1934⟩,⟨Z2687,(R (R Z6584 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z232 65),Z3874,Z7488,(R u65 Z232 65)⟩,⟨Z1150,(R (R Z4918 u76 76) u120 120),Z1150,Z1150⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5635 u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u49 Z2932 49),(R Z6793 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4156 u102 102),Z7671,(R u65 Z440 65)⟩,⟨Z1402,(R Z5040 u76 76),Z1402,Z1402⟩,⟨Z2315,(R Z5803 u102 102),Z2315,Z2315⟩,⟨(R u63 Z3126 63),Z6972,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4640 u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1797,Z5183,Z1797,Z1797⟩,⟨(R u49 Z2511 49),(R Z6035 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,Z7135,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R (R (R Z7285 u44 44) u82 82) u108 108),(R u65 Z62 65)⟩,⟨Z980,Z4836,Z980,Z980⟩,⟨Z2006,(R Z5464 u102 102),Z2006,Z2006⟩,⟨(R u113 Z2732 113),Z6663,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3983,(R Z7528 u88 88),(R Z295 u102 102)⟩,⟨Z1189,(R Z4954 u76 76),Z1189,Z1189⟩,⟨Z2130,(R Z5675 u102 102),Z2130,Z2130⟩,⟨Z2982,(R (R Z6843 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨Z492,Z4232,(R (R Z7759 u44 44) u108 108),Z492⟩,⟨(R u94 Z1479 94),(R Z5064 u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2351,(R Z5832 u120 120),Z2351,Z2351⟩,⟨(R Z3201 u30 30),Z7014,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z727 15),Z4696,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1825,(R Z5221 u126 126),Z1825,Z1825⟩,⟨(R u113 Z2537 113),Z6139,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,Z7170,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,Z7330,(R u65 Z127 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4869 u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2033,Z5489,Z2033,Z2033⟩,⟨(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),Z6711,(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z341 79),Z4034,(R Z7550 u88 88),(R u79 Z341 79)⟩,⟨(R u26 Z1290 26),(R Z4989 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2157 u44 44),(R (R Z5758 u102 102) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3037 63),Z6891,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4358 u120 120),(R (R Z7809 u44 44) u108 108),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5120,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2369,Z5853,Z2369,Z2369⟩,⟨(R u127 Z3251 127),(R Z7044 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4742 u76 76) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1863,Z5272,Z1863,Z1863⟩,⟨(R u113 Z2569 113),(R (R Z6275 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3543,(R Z7199 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z183,Z3828,Z7416,Z183⟩,⟨(R u22 Z1077 22),(R Z4895 u120 120),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2049,Z5596,Z2049,Z2049⟩,⟨Z2871,(R Z6756 u82 82),Z2871,Z2871⟩⟩,⟨⟨Z380,(R Z4084 u76 76),Z7577,Z380⟩,⟨Z1364,(R (R Z5020 u76 76) u126 126),Z1364,Z1364⟩,⟨Z2187,(R Z5785 u126 126),Z2187,Z2187⟩,⟨(R Z3096 u44 44),Z6929,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4554 u102 102),Z7841,(R u15 Z634 15)⟩,⟨(R Z1759 u102 102),(R Z5161 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5946,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7088 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4766,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1911,(R Z5291 u126 126),Z1911,Z1911⟩,⟨(R u113 Z2635 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3595,(R Z7220 u82 82),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R (R (R Z7233 u44 44) u82 82) u108 108),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4774,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1920 u102 102),(R Z5297 u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2664,Z6535,Z2664,Z2664⟩⟩,⟨⟨(R Z191 u76 76),Z3854,Z7446,(R Z191 u76 76)⟩,⟨(R u22 Z1086 22),(R Z4901 u120 120),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2055,(R Z5614 u120 120),Z2055,Z2055⟩,⟨Z2881,(R Z6763 u82 82),Z2881,Z2881⟩⟩,⟨⟨Z394,(R Z4106 u76 76),Z7616,Z394⟩,⟨Z1376,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1376,Z1376⟩,⟨Z2229,(R Z5791 u102 102),Z2229,Z2229⟩,⟨Z3108,(R Z6946 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z648 79),(R Z4601 u102 102),(R (R Z7847 u44 44) u108 108),(R u79 Z648 79)⟩,⟨Z1765,(R Z5169 u120 120),Z1765,Z1765⟩,⟨(R Z2475 u44 44),Z5999,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3324,(R Z7093 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3683,(R Z7264 u82 82),Z35⟩,⟨Z969,Z4809,Z969,Z969⟩,⟨Z1939,(R Z5434 u102 102),Z1939,Z1939⟩,⟨(R Z2695 u120 120),Z6607,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z247,Z3879,(R Z7499 u88 88),Z247⟩,⟨Z1168,(R Z4927 u76 76),Z1168,Z1168⟩,⟨Z2108,Z5643,Z2108,Z2108⟩,⟨(R u113 Z2952 113),(R Z6802 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4184,(R (R Z7736 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1414,(R Z5047 u76 76),Z1414,Z1414⟩,⟨Z2330,(R (R Z5810 u102 102) u126 126),Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z6993,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,Z4658,Z706,Z706⟩,⟨Z1809,(R Z5189 u126 126),Z1809,Z1809⟩,⟨(R u113 Z2526 113),(R (R Z6083 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,(R (R Z7153 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R Z7292 u82 82),(R u65 Z70 65)⟩,⟨Z985,Z4845,Z985,Z985⟩,⟨Z2016,Z5471,Z2016,Z2016⟩,⟨(R u113 Z2744 113),(R (R Z6677 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z4000,(R Z7535 u88 88),Z300⟩,⟨Z1201,(R Z4962 u76 76),Z1201,Z1201⟩,⟨Z2136,Z5691,Z2136,Z2136⟩,⟨(R Z3012 u126 126),(R (R Z6864 u44 44) u108 108),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4244 u120 120),Z7764,(R (R Z509 u76 76) u90 90)⟩,⟨Z1490,Z5069,Z1490,Z1490⟩,⟨Z2357,Z5839,Z2357,Z2357⟩,⟨(R u63 Z3234 63),Z7026,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4716,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1837,(R Z5244 u120 120),Z1837,Z1837⟩,⟨(R u49 Z2542 49),(R (R Z6179 u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3505,(R Z7181 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z146,Z3773,(R (R Z7378 u44 44) u108 108),Z146⟩,⟨Z1023,(R (R Z4875 u102 102) u126 126),Z1023,Z1023⟩,⟨Z2038,Z5495,Z2038,Z2038⟩,⟨(R u63 Z2811 63),(R Z6731 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z353,Z4042,(R (R (R Z7558 u44 44) u88 88) u108 108),Z353⟩,⟨(R u26 Z1298 26),(R Z4998 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2170,(R Z5765 u120 120),Z2170,Z2170⟩,⟨(R u127 Z3056 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4446,Z7821,(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5149,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z5861 u120 120) u126 126),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3260 127),(R Z7050 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4747 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1869 u108 108),(R Z5277 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2593 u82 82),(R (R Z6331 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3566,(R (R Z7205 u82 82) u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R Z7249 u82 82),(R u65 Z22 65)⟩,⟨Z922,Z4778,Z922,Z922⟩,⟨Z1927,(R Z5302 u126 126),Z1927,Z1927⟩,⟨Z2670,(R (R Z6552 u44 44) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z201 1),Z3861,Z7466,(R u1 Z201 1)⟩,⟨(R u22 Z1095 22),(R Z4906 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2065,(R Z5621 u102 102),Z2065,Z2065⟩,⟨Z2885,Z6776,Z2885,Z2885⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4111 u76 76) u120 120),(R (R Z7625 u44 44) u108 108),(R Z404 u88 88)⟩,⟨(R Z1390 u95 95),(R Z5032 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2236 u108 108),(R Z5796 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3118 u108 108),(R Z6952 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4610 u102 102) u120 120),Z7852,(R u79 Z660 79)⟩,⟨Z1782,(R Z5175 u120 120),Z1782,Z1782⟩,⟨(R Z2479 u44 44),(R (R Z6012 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3352,Z7100,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R Z7275 u82 82),(R u1 Z39 1)⟩,⟨Z973,Z4826,Z973,Z973⟩,⟨Z1943,Z5441,Z1943,Z1943⟩,⟨(R Z2699 u120 120),Z6619,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z262,Z3883,(R Z7509 u88 88),Z262⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4931 u76 76),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2113,(R Z5650 u120 120),Z2113,Z2113⟩,⟨(R u113 Z2958 113),Z6811,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u26 Z465 26),Z4206,(R (R Z7743 u44 44) u108 108),(R u26 Z465 26)⟩,⟨(R u96 Z1438 96),(R Z5052 u76 76),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2343,(R (R Z5814 u102 102) u120 120),Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z6998,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4668,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1815,Z5210,Z1815,Z1815⟩,⟨(R u113 Z2530 113),Z6095,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3445,(R (R Z7158 u44 44) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,(R Z7312 u88 88),(R u1 Z92 1)⟩,⟨Z989,(R Z4859 u102 102),Z989,Z989⟩,⟨Z2025,(R Z5477 u102 102),Z2025,Z2025⟩,⟨(R u22 Z2768 22),(R (R Z6684 u44 44) u108 108),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4014 u102 102),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u15 Z318 15)⟩,⟨Z1273,(R Z4981 u76 76),Z1273,Z1273⟩,⟨Z2144,Z5703,Z2144,Z2144⟩,⟨(R (R Z3016 u90 90) u126 126),(R (R Z6875 u44 44) u108 108),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4250 u126 126),Z7779,(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5092,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2361,(R Z5846 u126 126),Z2361,Z2361⟩,⟨(R u63 Z3239 63),Z7032,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4732 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1848,Z5254,Z1848,Z1848⟩,⟨(R u49 Z2546 49),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3528,(R Z7189 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z164,Z3799,(R Z7401 u88 88),Z164⟩,⟨Z1063,(R Z4886 u120 120),Z1063,Z1063⟩,⟨Z2042,(R Z5503 u120 120),Z2042,Z2042⟩,⟨(R u127 Z2846 127),Z6747,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z369,(R Z4052 u76 76),(R Z7562 u88 88),Z369⟩,⟨(R u26 Z1308 26),(R Z5013 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2180,(R Z5773 u126 126),Z2180,Z2180⟩,⟨Z3068,(R Z6909 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R Z591 u44 44),Z4462,(R (R Z7826 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1723,(R Z5154 u120 120),Z1723,Z1723⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z5866 u120 120),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u63 Z3266 63),(R (R Z7063 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4751,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1885,(R (R Z5282 u102 102) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2621 113),(R Z6363 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3575,(R (R Z7211 u82 82) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7253 u82 82),(R u65 Z26 65)⟩,⟨Z949,(R Z4783 u126 126),Z949,Z949⟩,⟨Z1931,(R Z5306 u126 126),Z1931,Z1931⟩,⟨Z2681,Z6571,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z225 65),Z3868,(R (R Z7482 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z4913 u76 76),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R (R Z2079 u102 102) u120 120),Z5628,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u49 Z2927 49),Z6786,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4124,Z7632,(R u1 Z426 1)⟩,⟨(R u26 Z1396 26),(R Z5037 u76 76),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2241,(R Z5800 u102 102),Z2241,Z2241⟩,⟨(R Z3123 u108 108),(R Z6957 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z693,Z4634,Z693,Z693⟩,⟨Z1788,Z5179,Z1788,Z1788⟩,⟨Z2504,Z6024,Z2504,Z2504⟩,⟨Z3392,Z7116,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R Z7279 u82 82),(R u1 Z43 1)⟩,⟨Z977,Z4831,Z977,Z977⟩,⟨Z2001,Z5450,Z2001,Z2001⟩,⟨(R u49 Z2719 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z275,Z3980,(R Z7524 u88 88),Z275⟩,⟨(R u22 Z1183 22),(R Z4935 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2122,Z5668,Z2122,Z2122⟩,⟨(R u26 Z2978 26),Z6826,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u26 Z473 26),Z4222,Z7751,(R u26 Z473 26)⟩,⟨(R Z1470 u30 30),(R (R Z5056 u76 76) u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2348,(R Z5820 u120 120),Z2348,Z2348⟩,⟨Z3198,Z7009,Z3198,Z3198⟩⟩,⟨⟨(R u94 Z717 94),(R Z4684 u120 120),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1821,Z5218,Z1821,Z1821⟩,⟨(R u113 Z2534 113),Z6123,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R (R Z7166 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R Z7317 u88 88),(R u65 Z117 65)⟩,⟨Z1005,Z4866,Z1005,Z1005⟩,⟨Z2030,Z5481,Z2030,Z2030⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),Z6695,(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),Z4024,(R (R (R Z7547 u44 44) u88 88) u108 108),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),(R Z4985 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2154,(R Z5754 u102 102),Z2154,Z2154⟩,⟨(R u63 Z3025 63),Z6883,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4322,Z7794,(R u79 Z551 79)⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5100,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨Z2365,(R Z5850 u120 120),Z2365,Z2365⟩,⟨(R u127 Z3248 127),(R Z7038 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4738 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1856,(R Z5268 u102 102),Z1856,Z1856⟩,⟨(R u49 Z2550 49),(R Z6232 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3538,(R Z7195 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z174,Z3823,(R Z7407 u88 88),Z174⟩,⟨(R Z1072 u86 86),(R Z4891 u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2046,(R (R Z5507 u120 120) u126 126),Z2046,Z2046⟩,⟨(R u127 Z2852 127),(R Z6751 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z377,(R Z4070 u76 76),(R Z7566 u88 88),Z377⟩,⟨Z1341,(R Z5017 u76 76),Z1341,Z1341⟩,⟨(R Z2184 u108 108),(R Z5782 u126 126),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3092 u44 44),(R Z6914 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4498,(R (R Z7835 u44 44) u108 108),(R u15 Z622 15)⟩,⟨Z1737,(R Z5158 u102 102),Z1737,Z1737⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5871 u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7083 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4761,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1893,Z5288,Z1893,Z1893⟩,⟨(R u113 Z2632 113),(R Z6387 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,(R Z7215 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3661,(R Z7258 u82 82),(R u65 Z30 65)⟩,⟨Z964,(R Z4804 u102 102),Z964,Z964⟩,⟨Z1935,(R Z5310 u120 120),Z1935,Z1935⟩,⟨Z2688,Z6587,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R Z7489 u88 88),(R u65 Z237 65)⟩,⟨Z1151,(R Z4919 u76 76),Z1151,Z1151⟩,⟨Z2083,Z5636,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R Z6794 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4160,(R (R Z7680 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1404,(R (R Z5041 u76 76) u126 126),Z1404,Z1404⟩,⟨Z2319,(R (R Z5804 u102 102) u120 120),Z2319,Z2319⟩,⟨(R u63 Z3127 63),Z6975,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4642,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1798,Z5185,Z1798,Z1798⟩,⟨(R u49 Z2514 49),Z6055,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,Z7136,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R (R (R Z7286 u44 44) u82 82) u108 108),(R u65 Z63 65)⟩,⟨Z981,(R Z4837 u126 126),Z981,Z981⟩,⟨Z2009,Z5465,Z2009,Z2009⟩,⟨(R u113 Z2733 113),Z6667,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3984,(R Z7529 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1192,(R Z4956 u76 76),Z1192,Z1192⟩,⟨Z2131,(R (R Z5677 u102 102) u120 120),Z2131,Z2131⟩,⟨(R u26 Z2983 26),Z6845,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z503,Z4236,(R (R Z7760 u44 44) u108 108),Z503⟩,⟨(R u94 Z1480 94),Z5065,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2352,Z5833,Z2352,Z2352⟩,⟨(R Z3202 u30 30),Z7015,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4700 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1828,Z5237,Z1828,Z1828⟩,⟨(R u113 Z2538 113),Z6147,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,Z7171,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,Z7340,(R u65 Z128 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4871 u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2034,Z5490,Z2034,Z2034⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),Z6713,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z343 79),Z4036,(R Z7551 u88 88),(R u79 Z343 79)⟩,⟨(R u26 Z1291 26),(R (R Z4990 u76 76) u126 126),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2162 u44 44),(R Z5759 u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3045 127),Z6898,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4362,(R (R Z7810 u44 44) u108 108),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5123,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2375,(R Z5857 u120 120),Z2375,Z2375⟩,⟨(R u127 Z3253 127),(R Z7046 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4743 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1865 u108 108),Z5273,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2570 113),(R (R Z6276 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3545,(R Z7200 u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z186,Z3829,Z7421,Z186⟩,⟨(R u22 Z1079 22),Z4896,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2050,(R Z5608 u102 102),Z2050,Z2050⟩,⟨Z2872,(R Z6757 u82 82),Z2872,Z2872⟩⟩,⟨⟨Z383,(R Z4090 u76 76),Z7596,Z383⟩,⟨Z1366,(R (R Z5021 u76 76) u102 102),Z1366,Z1366⟩,⟨(R Z2188 u108 108),(R Z5786 u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3097 u44 44),Z6930,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z643,Z4570,(R (R Z7843 u44 44) u108 108),Z643⟩,⟨(R Z1760 u102 102),(R (R Z5162 u102 102) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5959,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R Z7089 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4767 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,Z5293,Z1912,Z1912⟩,⟨(R u113 Z2636 113),(R (R Z6432 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3596,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31745 ok31745)
