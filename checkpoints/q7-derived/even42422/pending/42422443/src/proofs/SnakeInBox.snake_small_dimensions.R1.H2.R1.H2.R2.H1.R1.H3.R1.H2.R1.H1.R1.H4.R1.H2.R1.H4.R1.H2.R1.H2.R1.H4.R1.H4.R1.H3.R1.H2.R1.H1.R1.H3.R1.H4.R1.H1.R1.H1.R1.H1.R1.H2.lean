import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s32158 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 532513) (lf 9297978763947629002798) (lf 532513) (lf 532513)) (node (lf 119860593516682) (lf 1099000915765919782) (lf 119860593516682) (lf 119860593516682)) (node (lf 111225898279995991999184976) (lf 1098955282677825548) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 12349415590) (lf 123157785346106) (lf 12349415590) (lf 12349415590)) (node (lf 1810629) (lf 1004423676336767044) (lf 1810629) (lf 1810629)) (node (lf 16577880247) (lf 990883183660941348) (lf 16577880247) (lf 16577880247))) (node (node (lf 114908697059465) (lf 8265006115321614434320) (lf 114908697059465) (lf 114908697059465)) (node (lf 12550824083) (lf 8265123242996786741326) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 7231790284410349322248) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 990883183661121574) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 131951865233436) (lf 6107144219) (lf 6107144219)) (node (lf 138001260044443) (lf 122605479002132) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642341) (lf 936823496263729160) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 1099008059235991600) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (node (lf 160535408844804) (lf 131953073193006) (lf 160535408844804) (lf 160535408844804)) (node (lf 131405532717255) (lf 122608700391472) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896979) (lf 81367887380500) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15906201741) (lf 117660629778496) (lf 15906201741) (lf 15906201741)) (node (lf 14430134423) (lf 1099000917913403462) (lf 14430134423) (lf 14430134423)) (node (lf 1153058410315284664) (lf 129749620228132) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3422773267) (lf 9150666003643397701648) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796967) (lf 14966128703) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450596896) (lf 936823494652755976) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067553) (lf 8117504234619358806058) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537051025421) (lf 8855220874082240544808) (lf 33537051025421) (lf 33537051025421)) (node (lf 516143) (lf 105014500835364) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 666609717644263436) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 945870276460675132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 7084387493895012302902) (lf 100617059360903) (lf 100617059360903)) (node (lf 123709085573265) (lf 1004411580500721714) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724936103172250681444) (lf 990873288056471572) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 6862891436130552741904) (lf 5301739535) (lf 5301739535)) (node (lf 131403384971431) (lf 1687630) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 1098993770618060882) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 107759119400996) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312403) (lf 8855220867485170778140) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 891817738707189768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 74770817613832) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 111055640952880) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506572181645) (lf 105564391079976) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441922720) (lf 111063492804644) (lf 140750441922720) (lf 140750441922720)) (node (lf 1639378441600868458) (lf 8117315066942334484492) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3326251) (lf 7748569367438147846212) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3228003) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128487) (lf 131953610063926) (lf 57727649128487) (lf 57727649128487)) (node (lf 16309248211) (lf 1099000916973879352) (lf 16309248211) (lf 16309248211)) (node (lf 16980549861) (lf 8117513229723985657876) (lf 16980549861) (lf 16980549861))) (node (node (lf 7600842263877932630150) (lf 8855220860888101011472) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695639569) (lf 138555109113976) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725987057693) (lf 630578717843881992) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 120953259130916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159251) (lf 7600923335263932383260) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 860288693293219852) (lf 16711688377) (lf 16711688377)) (node (lf 15906676933) (lf 74773770502152) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 108858631045168) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 119858042454056) (lf 1269911) (lf 1269911)) (node (lf 127007486173319) (lf 860285396503117862) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194343) (lf 76972793757708) (lf 16175194343) (lf 16175194343)) (node (lf 3424567) (lf 945870277937086544) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (node (lf 6510092321) (lf 8855274920576303972398) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 882810541734133802) (lf 1695823) (lf 1695823)) (node (lf 132507192107217) (lf 882786895388770324) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5033517067) (lf 3178869) (lf 5033517067) (lf 5033517067)) (node (lf 12349415560) (lf 8855446063959214129210) (lf 12349415560) (lf 12349415560)) (node (lf 1613973) (lf 1098986074036666436) (lf 1613973) (lf 1613973)) (node (lf 9150697582724241866934) (lf 93462515236900) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 114909770817673) (lf 123154966773776) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213598867) (lf 9298276037806919712880) (lf 133603213598867) (lf 133603213598867)) (node (lf 778319) (lf 8117233999950018412552) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 8117504232420335550502) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 8855446047466539712540) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998013082) (lf 1004410478975811604) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108807751488355205487820840) (lf 990866691792273416) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490073) (lf 990893080071340088) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 131953073193006) (lf 56628540203047) (lf 56628540203047)) (node (lf 8191291231262545068174) (lf 114362027737136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 945837291111579668) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206980094170578948) (lf 3416479) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15839084684) (lf 136352327729216) (lf 15839084684) (lf 15839084684)) (node (lf 1843415) (lf 111063493050442) (lf 1843415) (lf 1843415)) (node (lf 8389615707) (lf 990893079265738788) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 92369446043676) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 1004384089891045384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206689) (lf 1098953083654012936) (lf 15101206689) (lf 15101206689)) (node (lf 8658034753) (lf 101159096746032) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537319477261) (lf 100066832859176) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564847) (lf 4228251684) (lf 1564847) (lf 1564847)) (node (lf 15906726059) (lf 76969035464716) (lf 15906726059) (lf 15906726059)) (node (lf 3309861) (lf 1098992666072973372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 4764803079) (lf 4764803079)) (node (lf 819750800968704134) (lf 105565330604086) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 123159329751184) (lf 122607492726834) (lf 123159329751184) (lf 123159329751184)) (node (lf 1675407239156768868) (lf 7674728321559367811092) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 5301723143) (lf 8264843985735028801552) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176664260774) (lf 1966192) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410684874907) (lf 1062972122370768988) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084797) (lf 945866977925742628) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537312389) (lf 7084369465202851627036) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023607) (lf 1004418174752014344) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876069) (lf 945830694041813000) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 6979813424) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 8855301938875533361192) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 21743837188) (lf 115461539381284) (lf 21743837188) (lf 21743837188)) (node (lf 16980484331) (lf 882782497342357516) (lf 16980484331) (lf 16980484331)) (node (lf 3522863) (lf 8117504250012521594950) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 9298167919530025418806) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410953375891) (lf 120952453587004) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147507) (lf 990873288862040084) (lf 8121147507) (lf 8121147507))) (node (node (lf 44531361898509) (lf 100065222246416) (lf 44531361898509) (lf 44531361898509)) (node (lf 11216124826914795094032) (lf 138552290541646) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1567320846489067548) (lf 7453115184498247565320) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9445872513900345131228) (lf 134148204068900) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429905047) (lf 9150449837458353291292) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 909832137485139980) (lf 1531963) (lf 1531963)) (node (lf 7449944167) (lf 7674728314962298044424) (lf 7449944167) (lf 7449944167)) (node (lf 3260685) (lf 945870276460675120) (lf 3260685) (lf 3260685))) (node (node (lf 1237135) (lf 138549740404776) (lf 1237135) (lf 1237135)) (node (lf 126457663250566) (lf 105014501015590) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040943791) (lf 909804097522712588) (lf 16040943791) (lf 16040943791)) (node (lf 3391803) (lf 8707854109065387671632) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 12953329809) (lf 105564793733166) (lf 12953329809) (lf 12953329809)) (node (lf 43435743043599) (lf 105014769811498) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507124990160) (lf 990873288056274964) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 13624254603) (lf 3309941) (lf 13624254603) (lf 13624254603)) (node (lf 1342130966160039946) (lf 9298276008120105762874) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1098999269451923604) (lf 1004417079401119814) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528306077753) (lf 4026925092) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 936836693155233932) (lf 119856431841296) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16443138197) (lf 122606687084582) (lf 16443138197) (lf 16443138197)) (node (lf 1827023) (lf 765686706262540296) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 9003001991155533185062) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 9298239962830412316700) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 1004418175557320724) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449976939) (lf 9003074032256896827400) (lf 7449976939) (lf 7449976939)) (node (lf 3490077) (lf 936856480001851452) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794660253702) (lf 9150512897748741242926) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1712209) (lf 122610311200816) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 1098959680723877908) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 3359103) (lf 10537246859) (lf 10537246859)) (node (lf 26941189349391) (lf 9298122889031309770816) (lf 26941189349391) (lf 26941189349391)) (node (lf 16644833494) (lf 945870276460675135) (lf 16644833494) (lf 16644833494)) (node (lf 16980599019) (lf 108856349261860) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 9297915703657241051164) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 122604673597448) (lf 101717107859607) (lf 101717107859607)) (node (lf 942181) (lf 7674593206973476683784) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 936849882931986480) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569877) (lf 9297978760649094119464) (lf 51131384569877) (lf 51131384569877)) (node (lf 70922862567473) (lf 122607492284452) (lf 70922862567473) (lf 70922862567473)) (node (lf 16846250155) (lf 909804095509135372) (lf 16846250155) (lf 16846250155)) (node (lf 3227943) (lf 120953259130940) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652230) (lf 9298023804341949300790) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 1099000916571226162) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 8117477200926966628372) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956871) (lf 92368640737296) (lf 9731956871) (lf 9731956871)) (node (lf 35737416622121) (lf 119861129461846) (lf 35737416622121) (lf 35737416622121)) (node (lf 8191345281055680184474) (lf 129757338239080) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 945870276460675108) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 188435) (lf 7084387479601361141788) (lf 188435) (lf 188435)) (node (lf 4362543145) (lf 1062954524547579912) (lf 4362543145) (lf 4362543145)) (node (lf 7047258149) (lf 1098953083654111240) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 909834881834975280) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 113260972589096) (lf 221199) (lf 221199)) (node (lf 15302434948) (lf 12818645028) (lf 15302434948) (lf 15302434948)) (node (lf 16980484325) (lf 76972793659404) (lf 16980484325) (lf 16980484325)) (node (lf 3326257) (lf 9002956974950468698186) (lf 3326257) (lf 3326257)))) (node (node (node (lf 92918464454789) (lf 3342697) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999397) (lf 7600923351756606799930) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728709) (lf 1004411581708681284) (lf 1728709) (lf 1728709)) (node (lf 7986896951) (lf 1098959680724336660) (lf 7986896951) (lf 7986896951))) (node (node (lf 44532435656717) (lf 7084387473004291375120) (lf 44532435656717) (lf 44532435656717)) (node (lf 32439284424723) (lf 138553095848026) (lf 32439284424723) (lf 32439284424723)) (node (lf 16980353243) (lf 630578721601978376) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054703836) (lf 882796790993518630) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825377289) (lf 123155772080156) (lf 3825377289) (lf 3825377289)) (node (lf 94902964506261946789871642) (lf 122604942589964) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6912794663) (lf 8117459179931387346952) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 1098992666072973360) (lf 3375377) (lf 3375377))) (node (node (lf 1826959) (lf 9298167911833444024360) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 909832139229970470) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 8117513225325939146764) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277117) (lf 990907373722501202) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 1204363) (lf 1204363)) (node (lf 160531382312964) (lf 9150449847353957941294) (lf 160531382312964) (lf 160531382312964)) (node (lf 131405666967755) (lf 105015306240048) (lf 131405666967755) (lf 131405666967755)) (node (lf 1990771) (lf 9002758786880050085908) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 15772016811) (lf 131954281152576) (lf 15772016811) (lf 15772016811)) (node (lf 12618104422856248672278) (lf 108864469794886) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130745) (lf 114354578391076) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812111379) (lf 138548129792016) (lf 1812111379) (lf 1812111379)) (node (lf 134152768077972) (lf 122608700391487) (lf 134152768077972) (lf 134152768077972)) (node (lf 70925010313249) (lf 74770817515528) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445859000902036996286) (lf 828755793951522858) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 7084333443002902364200) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 122605479460884) (lf 1564735) (lf 1564735)) (node (lf 7449960523) (lf 7231790286609372577804) (lf 7449960523) (lf 7449960523)) (node (lf 3440927) (lf 936857579513495612) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 9298167915131978907694) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192721) (lf 860288695843356722) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 891794094777925652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246853) (lf 3473791) (lf 10537246853) (lf 10537246853)) (node (lf 91277957943850287122169870) (lf 9298167925027583557696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 67626206978123) (lf 1004423677276291154) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 120952453562404) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 95667980976156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 105012487651336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1594336947366314084) (lf 8117333079141820743688) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 17249018097) (lf 1062950674377408560) (lf 17249018097) (lf 17249018097))) (node (node (lf 86322065875085) (lf 8264979106917989695528) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268019740704) (lf 107764957872164) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68727060930661) (lf 76972793561100) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195179) (lf 134148204068924) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 136351656640566) (lf 22542605918217) (lf 22542605918217)) (node (lf 1522279352254488594) (lf 1004418177973239864) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16980582645) (lf 8117504222524730900500) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706443) (lf 6715398548333900709904) (lf 13892706443) (lf 13892706443)) (node (lf 62126769446959) (lf 136354475212896) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810525) (lf 1099008066416705644) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 1098992666072973348) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691175955) (lf 8855274910680699322396) (lf 3691175955) (lf 3691175955)) (node (lf 12416639145) (lf 105012755988492) (lf 12416639145) (lf 12416639145)) (node (lf 7852564549) (lf 828737105206640648) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 107759119401008) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 136350717116456) (lf 1319063) (lf 1319063)) (node (lf 1468229558850871302) (lf 134153237332004) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7584210991) (lf 828739304229896204) (lf 7584210991) (lf 7584210991)) (node (lf 3277107) (lf 1062960569982451786) (lf 3277107) (lf 3277107)))) (node (node (node (lf 92368641532038) (lf 3342701) (lf 92368641532038) (lf 92368641532038)) (node (lf 57727649128457) (lf 9298023806540972556346) (lf 57727649128457) (lf 57727649128457)) (node (lf 16443482323) (lf 1004417079266902084) (lf 16443482323) (lf 16443482323)) (node (lf 16712130803) (lf 91263491948580) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907429036952849072140) (lf 105562780467216) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1378164162030886930) (lf 136355548954736) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 15101304989) (lf 6272559592575707807752) (lf 15101304989) (lf 15101304989)) (node (lf 974959) (lf 828753594928267302) (lf 974959) (lf 974959))) (node (node (lf 1261038684136980488) (lf 113260167282716) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 94905178124557991190806554) (lf 860278798225293332) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16577781927) (lf 909801898499457032) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 1062970465587003440) (lf 3522833) (lf 3522833))) (node (node (lf 2214830097) (lf 100067235512366) (lf 2214830097) (lf 2214830097)) (node (lf 1486246156383641610) (lf 990896932522786854) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 62129722695729) (lf 990868890815528972) (lf 62129722695729) (lf 62129722695729)) (node (lf 3408193) (lf 1062970465587101788) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 794657) (lf 7084387489496965791790) (lf 794657) (lf 794657)) (node (lf 128656686538890) (lf 105014769352746) (lf 128656686538890) (lf 128656686538890)) (node (lf 111225898279995991999184944) (lf 9003074034455920082956) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 11342758024) (lf 131953878499386) (lf 11342758024) (lf 11342758024)) (node (lf 2007261) (lf 107764958167108) (lf 2007261) (lf 2007261)) (node (lf 16577781975) (lf 91266444738596) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520417976457) (lf 8855301925681393827856) (lf 88520417976457) (lf 88520417976457)) (node (lf 16308986035) (lf 8265123247394833252438) (lf 16308986035) (lf 16308986035)) (node (lf 794719) (lf 7305577260705321746440) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 91266444918822) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 136349911810076) (lf 6107389979) (lf 6107389979)) (node (lf 855786745484361882) (lf 1004400583371014164) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 62129454227497) (lf 9002947931467330224136) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326229) (lf 7674728338052042227762) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 136351119769646) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 122608834625584) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896947) (lf 882786895388868628) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1392780) (lf 119859653066816) (lf 1392780) (lf 1392780)) (node (lf 16577650887) (lf 1004417079669555274) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 134148203610148) (lf 2056315) (lf 2056315))) (node (node (lf 5570256915) (lf 6420223628153316507676) (lf 5570256915) (lf 5570256915)) (node (lf 93694038668630720082395158) (lf 1004379691844468744) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101305041) (lf 990866690986508296) (lf 15101305041) (lf 15101305041)) (node (lf 8658067521) (lf 8707854088174666743850) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237069837) (lf 9150368779262130241576) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581247) (lf 122606686879780) (lf 1581247) (lf 1581247)) (node (lf 16040960235) (lf 8707529812508821061644) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 990906273405468732) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (node (lf 132505178595473) (lf 945860937054306354) (lf 132505178595473) (lf 132505178595473)) (node (lf 1675407239156768882) (lf 81370840268820) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 3154239499) (lf 7084252365015470014480) (lf 3154239499) (lf 3154239499)) (node (lf 131403384971407) (lf 1753174) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139083) (lf 1099000918718709842) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 1062957271447273508) (lf 2072701) (lf 2072701))) (node (node (lf 10537312403) (lf 9150368772665060474908) (lf 10537312403) (lf 10537312403)) (node (lf 1515577) (lf 1004411577682149384) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 882780298319101960) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 114354578489392) (lf 17248821441) (lf 17248821441))) (node (node (lf 720662262378037388) (lf 7896071247040891846696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027620231119008) (lf 122609103093796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1639378441399517284) (lf 747674510937079820) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359023) (lf 8117504248913009967172) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3260771) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174537) (lf 136351656640566) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698569875) (lf 107764957872188) (lf 14698569875) (lf 14698569875)) (node (lf 2072821) (lf 945837292588253204) (lf 2072821) (lf 2072821))) (node (node (lf 1187857) (lf 9150368766067990708240) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 119860592590926) (lf 62126769446929) (lf 62126769446929)) (node (lf 1567320846489067610) (lf 6789032397843495747592) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304224719085) (lf 1062970465587003428) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642899) (lf 7896071240443822080028) (lf 14429642899) (lf 14429642899)) (node (lf 16711622825) (lf 882810539720867852) (lf 16711622825) (lf 16711622825)) (node (lf 16443547845) (lf 1062924286098374664) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 945866977925742640) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 123156577386536) (lf 1269903) (lf 1269903)) (node (lf 127008023044231) (lf 1004400584578973734) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175194319) (lf 1098955282677465100) (lf 16175194319) (lf 16175194319)) (node (lf 3506487) (lf 8707809073069113884752) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 9150422825756193669166) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 1004411579963850794) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419347153) (lf 909808493555646484) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9597722763) (lf 3195253) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 9150593969139103825978) (lf 1400875) (lf 1400875)) (node (lf 2007189) (lf 1099000917779185732) (lf 2007189) (lf 2007189)) (node (lf 2039929) (lf 936842186350477348) (lf 2039929) (lf 2039929))) (node (node (lf 720655664502898824) (lf 131951059927056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376620322962) (lf 122605479125012) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1843423) (lf 8707529810309797806088) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 936839988938145830) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 9150593952646429409308) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1004411578487455764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282160193960349040680) (lf 8707854069482969071624) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522841) (lf 8707854095871248138296) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 4630618117) (lf 4630618117)) (node (lf 56628003266567) (lf 136351119769646) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092566125297806) (lf 115461539381296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 990873288056373268) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206980094371930116) (lf 3441021) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1933452) (lf 138551351017536) (lf 1933452) (lf 1933452)) (node (lf 2040023) (lf 122609103339594) (lf 2040023) (lf 2040023)) (node (lf 8389615675) (lf 101162049536036) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 92369446043676) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 74771018842120) (lf 101717107957927) (lf 101717107957927)) (node (lf 9445746397716005126304) (lf 747672308155727880) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8657969249) (lf 882806686598234160) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129505521677) (lf 7896026211044618059816) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581121) (lf 12818186276) (lf 1581121) (lf 1581121)) (node (lf 16040943819) (lf 828739301008506892) (lf 16040943819) (lf 16040943819)) (node (lf 3326245) (lf 990907372917112892) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3277149) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531660455) (lf 8265006136212335362102) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131955422773392) (lf 1062954527366152242) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104933028083) (lf 9002893894868871446548) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301985295) (lf 6420223621556246741008) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260750) (lf 2031736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855771) (lf 1098999263142838335) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558125) (lf 990902974870536228) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1286293) (lf 100066027552796) (lf 1286293) (lf 1286293)) (node (lf 3825655849) (lf 990866690986729480) (lf 3825655849) (lf 3825655849)) (node (lf 7315726437) (lf 990866690986606600) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 129749620326448) (lf 3219847) (lf 3219847))) (node (node (lf 990878240020267148) (lf 9150449844055423057960) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 178127595151364) (lf 122609640030244) (lf 178127595151364) (lf 178127595151364)) (node (lf 139104396091621) (lf 936825693676109836) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178801) (lf 9002947965552190685254) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2751602697) (lf 3211625) (lf 2751602697) (lf 2751602697)) (node (lf 26940786647049) (lf 9298239977124063477814) (lf 26940786647049) (lf 26940786647049)) (node (lf 133605092909203) (lf 122610311200828) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147495) (lf 8707854076080038838292) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143082815497) (lf 8264961079325340647440) (lf 18143082815497) (lf 18143082815497)) (node (lf 11216124835161333678096) (lf 123159932829786) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101305051) (lf 7674476113383164837896) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606975724) (lf 1099008059235991588) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 963870385950048390) (lf 9298023790048298139676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487979) (lf 990868890009985036) (lf 33539064487979) (lf 33539064487979)) (node (lf 7986815079) (lf 8117450172732132589576) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 990906273405468720) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 8265105207707556298792) (lf 1564823) (lf 1564823)) (node (lf 126458200121478) (lf 882810541465698342) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040911055) (lf 8117504218126684389388) (lf 16040911055) (lf 16040911055)) (node (lf 3440955) (lf 9003002014245277368400) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 7600923345159537033262) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 1062954526829281322) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731837136) (lf 1062930883167944724) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11476787339) (lf 3342709) (lf 11476787339) (lf 11476787339)) (node (lf 1342130966965346314) (lf 1572928) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1761367) (lf 1004418178912763974) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 107756703318052) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 936836693155233928) (lf 123154966773776) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16443187349) (lf 105014501302310) (lf 16443187349) (lf 16443187349)) (node (lf 1843297) (lf 74770012209160) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 1062940778773151782) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 9298275991627431346204) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 990873288056496148) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255283307) (lf 666609713080860684) (lf 8255283307) (lf 8255283307)) (node (lf 3522845) (lf 990899676335603772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3293523) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192706764806) (lf 9298086850338686091310) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 62128917192783) (lf 12818645040) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 8117369114535909539860) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (node (lf 25841409253391) (lf 8265123235300205346880) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794139) (lf 1004418179583852624) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 111055640952868) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 6715398554930970476572) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 860278797419986952) (lf 135802102669479) (lf 135802102669479)) (node (lf 876647) (lf 8117315064743311228936) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 945857082320945200) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569869) (lf 7084387486198430908456) (lf 51131384569869) (lf 51131384569869)) (node (lf 70922862534705) (lf 105015708942372) (lf 70922862534705) (lf 70922862534705)) (node (lf 15772246187) (lf 936825693676011532) (lf 15772246187) (lf 15772246187)) (node (lf 3309863) (lf 1062970465587003452) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79187223900077411688054791) (lf 3440993) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1384489) (lf 1490998) (lf 1384489) (lf 1384489)) (node (lf 63228026183699) (lf 882810542673657912) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007283) (lf 8707773011286746021908) (lf 2007283) (lf 2007283))) (node (node (lf 11745239183) (lf 8264898028930557345808) (lf 11745239183) (lf 11745239183)) (node (lf 26941189333009) (lf 123159664394326) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956933029675162) (lf 134153237332072) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 990906273405468708) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 188423) (lf 102265050841116) (lf 188423) (lf 188423)) (node (lf 8120705081) (lf 1098983321566609416) (lf 8120705081) (lf 8120705081)) (node (lf 7852630117) (lf 7231925392399170682888) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 936856480001851440) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 119858042454056) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 14966128676) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 1098955282677366796) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162419) (lf 990902975675990090) (lf 3162419) (lf 3162419)))) (node (node (node (lf 756683911430455428) (lf 3178861) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727112224777) (lf 8265006138411358617658) (lf 57727112224777) (lf 57727112224777)) (node (lf 2007251) (lf 909834889686761540) (lf 2007251) (lf 2007251)) (node (lf 7986798679) (lf 9003074038853966594068) (lf 7986798679) (lf 7986798679))) (node (node (lf 44533509398541) (lf 102264245534736) (lf 44533509398541) (lf 44533509398541)) (node (lf 63225610002451) (lf 131956428636256) (lf 63225610002451) (lf 63225610002451)) (node (lf 14832853149) (lf 8707493781512778776584) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609204256988) (lf 891803990382477350) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10330428900450144256008) (lf 131951865233436) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 94905178124558541550665770) (lf 1062954524816015372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16040911047) (lf 8707754990291166740488) (lf 16040911047) (lf 16040911047)) (node (lf 3440913) (lf 115455700910128) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140627507527822) (lf 9150666016837537234984) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979607051) (lf 1004413778718703654) (lf 58829979607051) (lf 58829979607051)) (node (lf 1974385) (lf 945832894541742092) (lf 1974385) (lf 1974385)) (node (lf 3326269) (lf 8707854110164899299410) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 80273610948740) (lf 3195211) (lf 80273610948740) (lf 80273610948740)) (node (lf 160535408869413) (lf 9298023799943902789678) (lf 160535408869413) (lf 160535408869413)) (node (lf 114912858300559) (lf 122607492284464) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255348851) (lf 8117333085738890510356) (lf 8255348851) (lf 8255348851))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 12550758539) (lf 136352327729216) (lf 12550758539) (lf 12550758539)) (node (lf 12618104422856248573974) (lf 1062958376529264710) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283577) (lf 115454224236580) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 8265069165716397735952) (lf 3422724115) (lf 3422724115)) (node (lf 16376021140) (lf 107764958093380) (lf 16376021140) (lf 16376021140)) (node (lf 12986944728738600452128) (lf 882780298319003656) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105473) (lf 882798990016872490) (lf 2105473) (lf 2105473))) (node (node (lf 15944730714125) (lf 95668786282536) (lf 15944730714125) (lf 15944730714125)) (node (lf 532543) (lf 1062972117538930708) (lf 532543) (lf 532543)) (node (lf 7449960491) (lf 7453151215494289850380) (lf 7449960491) (lf 7449960491)) (node (lf 3473695) (lf 936859778536783932) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 9150666020136072118318) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271053890756686) (lf 882810542271004722) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007157) (lf 909808493555843092) (lf 2007157) (lf 2007157))) (node (node (lf 702640716170477700) (lf 3506559) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122137102) (lf 9150666030031676768320) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133398212635) (lf 115461539561554) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 6979813412) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 95667980976156) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 860285394489851912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 8707628889501600137224) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 1098979471933243440) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230797) (lf 8855274917277769089064) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624272032) (lf 122608700391460) (lf 106115624272032) (lf 106115624272032)) (node (lf 13429788193594314408036) (lf 1062926485121433612) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244331) (lf 1099008059235991612) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 138550679928886) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698602707) (lf 105015709335608) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 936830093333495828) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745222791) (lf 7084333429808762830864) (lf 11745222791) (lf 11745222791)) (node (lf 62125695688721) (lf 138553498501216) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725987057755) (lf 5460866824533992112136) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 990907372917112868) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838659603) (lf 9150422815860589019164) (lf 5838659603) (lf 5838659603)) (node (lf 16711622839) (lf 860278797688422412) (lf 16711622839) (lf 16711622839)) (node (lf 7852564517) (lf 882780298319200264) (lf 7852564517) (lf 7852564517)) (node (lf 3408135) (lf 1062957271447273520) (lf 3408135) (lf 3408135))) (node (node (lf 1319055) (lf 138549740404776) (lf 1319055) (lf 1319055)) (node (lf 1468229559387742214) (lf 134155384815652) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449927727) (lf 882782497342455820) (lf 7449927727) (lf 7449927727)) (node (lf 3309875) (lf 1098989367538286666) (lf 3309875) (lf 3309875)))) (node (node (node (lf 92368641532036) (lf 3285391) (lf 92368641532036) (lf 92368641532036)) (node (lf 57728185999369) (lf 1523770) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832787605) (lf 945863686705791044) (lf 14832787605) (lf 14832787605)) (node (lf 16712130791) (lf 882796790993436708) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907429036952849072136) (lf 105562780467216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12550856883) (lf 138554572243056) (lf 12550856883) (lf 12550856883)) (node (lf 139103322218653) (lf 666607514862911496) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 7231952430489609371686) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1261038684136964104) (lf 117658213859356) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 102816351084699) (lf 1004393986301149204) (lf 102816351084699) (lf 102816351084699)) (node (lf 15503777959) (lf 9002920909869565952008) (lf 15503777959) (lf 15503777959)) (node (lf 3178773) (lf 1098999263142838320) (lf 3178773) (lf 3178773))) (node (node (lf 4362346525) (lf 100067235512366) (lf 4362346525) (lf 4362346525)) (node (lf 1486246157188947978) (lf 105014501376038) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 62129722499121) (lf 8707854071681992327180) (lf 62129722499121) (lf 62129722499121)) (node (lf 3440961) (lf 1098999263142936668) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 4362346513) (lf 102266258800686) (lf 4362346513) (lf 4362346513)) (node (lf 128657491845258) (lf 860288695306485802) (lf 128657491845258) (lf 128657491845258)) (node (lf 111225898279995991998988336) (lf 81367081975828) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 2885804043) (lf 3506545) (lf 2885804043) (lf 2885804043)) (node (lf 101166412513416) (lf 136351925076026) (lf 101166412513416) (lf 101166412513416)) (node (lf 1810581) (lf 122608700686404) (lf 1810581) (lf 1810581)) (node (lf 16577781943) (lf 1062940778772611108) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697043081) (lf 9150449830861283524624) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308920467) (lf 9150666047623862812768) (lf 16308920467) (lf 16308920467)) (node (lf 778331) (lf 7453151213295266594824) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 882796793409601574) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 138548935098396) (lf 10537361555) (lf 10537361555)) (node (lf 1126004372998078634) (lf 122605479100436) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66528037642281) (lf 8117513223126915891208) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375385) (lf 891813885987225656) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 113261375242286) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532684431) (lf 111063492804656) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255332403) (lf 909808493555744788) (lf 8255332403) (lf 8255332403))) (node (node (lf 1206973497100812292) (lf 3375485) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1933482) (lf 123158187999296) (lf 1933482) (lf 1933482)) (node (lf 14430036119) (lf 1004418179181199434) (lf 14430036119) (lf 14430036119)) (node (lf 8389615731) (lf 97860561813540) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570453523) (lf 6862945485923151052828) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 666607515869544456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101304993) (lf 74773770305544) (lf 15101304993) (lf 15101304993)) (node (lf 8658034801) (lf 882803388063301680) (lf 8658034801) (lf 8658034801))) (node (node (lf 18143888187405) (lf 7084369471799921393704) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 105014769303588) (lf 1564859) (lf 1564859)) (node (lf 16846266603) (lf 9002677717688710758412) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 114356189265980) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1543577607) (lf 1543577607)) (node (lf 127005338427527) (lf 9150422830154240180278) (lf 127005338427527) (lf 127005338427527)) (node (lf 132506252353681) (lf 1004423675128807474) (lf 132506252353681) (lf 132506252353681)) (node (lf 1675405039932162148) (lf 1062930883168141332) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 5301723147) (lf 85771570872336) (lf 5301723147) (lf 5301723147)) (node (lf 131403384938639) (lf 1785946) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733373595) (lf 120959097700444) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 1098986069003108388) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1220755) (lf 9297942725255005323292) (lf 1220755) (lf 1220755)) (node (lf 35737953558569) (lf 909832137216704520) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990891) (lf 909801896485978120) (lf 1990891) (lf 1990891)) (node (lf 9482761497348356702400) (lf 115454224334896) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8117288054694580748428) (lf 8043645199630836695080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 114362027737124) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868452) (lf 828739301008605196) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3440943) (lf 1098986069003403332) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 138550679928886) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309182611) (lf 122608700391484) (lf 16309182611) (lf 16309182611)) (node (lf 2007269) (lf 8707809040083765051412) (lf 2007269) (lf 2007269))) (node (node (lf 9346855575561) (lf 7084369458605781860368) (lf 9346855575561) (lf 9346855575561)) (node (lf 11215908654132681310224) (lf 123159127523406) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1567305453124927516) (lf 630578718649188360) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141304224653533) (lf 1098999263142838308) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159239) (lf 8265006121918684200988) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184553) (lf 1004410478438940684) (lf 136902151184553) (lf 136902151184553)) (node (lf 134156258156740) (lf 1098953083654209544) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178765) (lf 990902974870536240) (lf 3178765) (lf 3178765))) (node (node (lf 1564827) (lf 131952670539816) (lf 1564827) (lf 1564827)) (node (lf 126458200178887) (lf 860288695038050342) (lf 126458200178887) (lf 126458200178887)) (node (lf 16175194287) (lf 7674728317161321299980) (lf 16175194287) (lf 16175194287)) (node (lf 3522871) (lf 9002956978249003581520) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1161938600137375748) (lf 3293509) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12953329821) (lf 9297996778346138517550) (lf 12953329821) (lf 12953329821)) (node (lf 44535523139599) (lf 1004418177033715754) (lf 44535523139599) (lf 44535523139599)) (node (lf 1153054011731837136) (lf 936830091722522644) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10403029131) (lf 3228021) (lf 10403029131) (lf 10403029131)) (node (lf 1342104577880973322) (lf 9298167921729048674362) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 16443482309) (lf 909835989198389318) (lf 16443482309) (lf 16443482309)) (node (lf 66528440393833) (lf 97859890708516) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7674566190327676371080) (lf 136349106503696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416606357) (lf 14965792804) (lf 12416606357) (lf 12416606357)) (node (lf 1827035) (lf 9002677715489687502856) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 990883184466690086) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 9298167905236374257692) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 1004413777510744084) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196222757368004648) (lf 9003001974662858768392) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391773) (lf 891820483057057852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012546469894) (lf 138550143057966) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8781650092566125265038) (lf 122609640030256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 81370840170516) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720907) (lf 3506557) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 8265069192104676802624) (lf 1433647) (lf 1433647)) (node (lf 16711950551) (lf 1062960575552520266) (lf 16711950551) (lf 16711950551)) (node (lf 8255135803) (lf 1062950674377408548) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 8264898035527627112476) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 105012487553032) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 6789149491433807593480) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 891813885987192880) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 8264961092519480180776) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222010417) (lf 14965669924) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040943787) (lf 76969840771084) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 1062964968028782652) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 1035923583082487942) (lf 8855301946572114755638) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1080987069898670224) (lf 1062972119552196658) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712114419) (lf 9002902902068126203924) (lf 16712114419) (lf 16712114419))) (node (node (lf 81605370723237347941498886) (lf 7084306408210998558736) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071961176664227982) (lf 2064508) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407790235) (lf 1099000919389798492) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558109) (lf 111057654333476) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1220741) (lf 100066027552796) (lf 1220741) (lf 1220741)) (node (lf 66524279136297) (lf 1004423672310235144) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852597349) (lf 74773770403848) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 134148203708464) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489035404) (lf 9298023796645367906344) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 178127595151364) (lf 120959097602084) (lf 178127595151364) (lf 178127595151364)) (node (lf 16175177957) (lf 945832893065068556) (lf 16175177957) (lf 16175177957)) (node (lf 3244337) (lf 8117504252211544850506) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061023700435124228) (lf 3228009) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 105565599039546) (lf 57727649128485) (lf 57727649128485)) (node (lf 1089990970954113170) (lf 12818645052) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8121147479) (lf 9003001981259928535060) (lf 8121147479) (lf 8121147479))) (node (node (lf 26939175837705) (lf 8855256889685120040976) (lf 26939175837705) (lf 26939175837705)) (node (lf 11216124835161333628944) (lf 131956025983066) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 139103322218715) (lf 7748263089678137262088) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975708) (lf 828753594659766310) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1543675913) (lf 1277980) (lf 1543675913) (lf 1543675913)) (node (lf 67624059232307) (lf 1004423672578670604) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047274567) (lf 882780300735184904) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 114356189265968) (lf 3326221) (lf 3326221))) (node (node (lf 1826967) (lf 8855446054063609479208) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442438) (lf 1004410480183771174) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911023) (lf 936825695286984716) (lf 16040911023) (lf 16040911023)) (node (lf 3506491) (lf 1098992666073170000) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 15101075617) (lf 8265006131814288850990) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644900102929432590) (lf 1098983323848310826) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541456) (lf 1098959680723779604) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 12550791339) (lf 117660629778496) (lf 12550791339) (lf 12550791339)) (node (lf 12618104422856248672326) (lf 990900782491205702) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710259417144) (lf 108856349163556) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 936836693155217544) (lf 131951059927056) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12349489300) (lf 14965792816) (lf 12349489300) (lf 12349489300)) (node (lf 70925010313297) (lf 801715503818375176) (lf 70925010313297) (lf 70925010313297)) (node (lf 1958111) (lf 828755793683021866) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 6715398561528040243240) (lf 14698373275) (lf 14698373275)) (node (lf 1423172670715281436) (lf 1004423673115541524) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7315742795) (lf 666609713886167052) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 107759119401020) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 8855446057362144362542) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412305) (lf 134153237332016) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 828743699323617300) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940485) (lf 3408255) (lf 9731940485) (lf 9731940485)) (node (lf 61026049777679) (lf 8855446067257749012544) (lf 61026049777679) (lf 61026049777679)) (node (lf 51133398278219) (lf 990906273405468735) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 114354578489380) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 6862972507520915324956) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 1004393985495842824) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 747672311913824264) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 990893079265738800) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280084) (lf 102265856147496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 12818284580) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 945832893064970252) (lf 1941613) (lf 1941613)) (node (lf 3326247) (lf 1098999263142838332) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 123157516910646) (lf 26940786663461) (lf 26940786663461)) (node (lf 1522279352254513235) (lf 891817741928415288) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 139104933028069) (lf 9002920916466635718676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892722831) (lf 8855193839290336739344) (lf 13892722831) (lf 13892722831)) (node (lf 62125695688745) (lf 131956025983066) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029609626) (lf 134155384815720) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 114356189265956) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 450583) (lf 102265050841116) (lf 450583) (lf 450583)) (node (lf 8120639529) (lf 1099000913752653832) (lf 8120639529) (lf 8120639529)) (node (lf 7315693637) (lf 7231952413996934955016) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 945863679390810160) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 123156577386536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 129755190755364) (lf 47834057990151) (lf 47834057990151)) (node (lf 1957999) (lf 7748461250260765179916) (lf 1957999) (lf 1957999)) (node (lf 3195187) (lf 8707854105766852788298) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79174032212100) (lf 3244397) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339370061833) (lf 8855301948771138011194) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728661) (lf 1004413780731969604) (lf 1728661) (lf 1728661)) (node (lf 7986798647) (lf 91262686642212) (lf 7986798647) (lf 7986798647))) (node (node (lf 44533509398537) (lf 102264245534736) (lf 44533509398537) (lf 44533509398537)) (node (lf 63225878437907) (lf 136354475212896) (lf 63225878437907) (lf 63225878437907)) (node (lf 139103053766813) (lf 9002641686692668473352) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 936839987327270950) (lf 1007735) (lf 1007735))) (node (node (lf 1261038684136980500) (lf 136349911810076) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 94905178124558541550665754) (lf 105013292859412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 7748542312855034740744) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 1062964968028782640) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 6863008546213539004462) (lf 1318945) (lf 1318945)) (node (lf 1486246157188972619) (lf 945860936248999974) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129856946281) (lf 8707809035685718540300) (lf 62129856946281) (lf 62129856946281)) (node (lf 3350935) (lf 9003002015344788996178) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 1315106069458231300) (lf 1425454) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 131405666967751) (lf 105015708942384) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679251) (lf 9002776801278559600660) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559947) (lf 3506553) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772115115) (lf 138551351017536) (lf 15772115115) (lf 15772115115)) (node (lf 14430134471) (lf 1062972120894373958) (lf 14430134471) (lf 14430134471)) (node (lf 16712114361) (lf 120952453464100) (lf 16712114361) (lf 16712114361))) (node (node (lf 5570207763) (lf 8855446040869469945872) (lf 5570207763) (lf 5570207763)) (node (lf 16376070292) (lf 122608834625599) (lf 16376070292) (lf 16376070292)) (node (lf 12987084341976450695200) (lf 891787497707962376) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 936842186350624810) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537051025429) (lf 95668786282536) (lf 33537051025429) (lf 33537051025429)) (node (lf 516155) (lf 1098983322371915796) (lf 516155) (lf 516155)) (node (lf 8255266891) (lf 7674512144379207122956) (lf 8255266891) (lf 8255266891)) (node (lf 3490079) (lf 990902974870536252) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 9298239972726016966702) (lf 127005875314855) (lf 127005875314855)) (node (lf 12396716473473078771728) (lf 1004410480989077554) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 68727597867123) (lf 936830091722719252) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 9298239982621621616704) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 104576584825608357357961242) (lf 122609640210514) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 129749620326436) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946329107) (lf 7600842270470639566876) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 882810539452432392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 801715503818473480) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 107756703416368) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 9297996775047603634216) (lf 88521223348365) (lf 88521223348365)) (node (lf 140750441922744) (lf 108864469516324) (lf 140750441922744) (lf 140750441922744)) (node (lf 13429788193594314408036) (lf 1098955282677268492) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260715) (lf 8117459212916736180292) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061863) (lf 117659958689846) (lf 31339370061863) (lf 31339370061863)) (node (lf 16309215443) (lf 1062954527768805432) (lf 16309215443) (lf 16309215443)) (node (lf 2040053) (lf 8707800032884510294036) (lf 2040053) (lf 2040053))) (node (node (lf 13892706439) (lf 95667175669776) (lf 13892706439) (lf 13892706439)) (node (lf 35737416572945) (lf 136355548954736) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332555816989) (lf 630578717038575624) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 115455700910116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838659591) (lf 105563585773596) (lf 5838659591) (lf 5838659591)) (node (lf 136901614297257) (lf 1004393985764278284) (lf 136901614297257) (lf 136901614297257)) (node (lf 6778560549) (lf 936823494652952584) (lf 6778560549) (lf 6778560549)) (node (lf 3457287) (lf 1098986069003108400) (lf 3457287) (lf 3457287))) (node (node (lf 1564833) (lf 113260972589096) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 860280998456541222) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 936825693676208140) (lf 7449731119) (lf 7449731119)) (node (lf 3326259) (lf 9003074068540780544074) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 101716168335497) (lf 123157785346106) (lf 101716168335497) (lf 101716168335497)) (node (lf 14161584277) (lf 1004418178778546244) (lf 14161584277) (lf 14161584277)) (node (lf 16712130743) (lf 909818389160312868) (lf 16712130743) (lf 16712130743))) (node (node (lf 79724190736521) (lf 7600923328666862616592) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 138555109113976) (lf 12282388627) (lf 12282388627)) (node (lf 16980353181) (lf 6567707497755597504520) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 828753597881057318) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 119857237147676) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 1004396185324437524) (lf 138001260109995) (lf 138001260109995)) (node (lf 1108016365720617126) (lf 7748569334452799012872) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227925) (lf 129749620686896) (lf 3227925) (lf 3227925))) (node (node (lf 6509830173) (lf 8264961095818015064110) (lf 6509830173) (lf 6509830173)) (node (lf 120410416439435) (lf 1062954526560845862) (lf 120410416439435) (lf 120410416439435)) (node (lf 70926084153393) (lf 9003001976861882023948) (lf 70926084153393) (lf 70926084153393)) (node (lf 3473729) (lf 9003074078436385194076) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 6509830161) (lf 8264979110216524578862) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173398212746) (lf 105014769451050) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 111225898279995991730552880) (lf 81367887282196) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5033287691) (lf 3539313) (lf 5033287691) (lf 5033287691)) (node (lf 101166412513416) (lf 138550948364346) (lf 101166412513416) (lf 101166412513416)) (node (lf 2007237) (lf 1062957277017636932) (lf 2007237) (lf 2007237)) (node (lf 16577650871) (lf 93461709930532) (lf 16577650871) (lf 16577650871))) (node (node (lf 114909770817677) (lf 1179664) (lf 114909770817677) (lf 114909770817677)) (node (lf 133602945163411) (lf 9298240000213807661152) (lf 133602945163411) (lf 133602945163411)) (node (lf 778327) (lf 7674512142180183867400) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 909818391173873702) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 7896134290838605381660) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998078618) (lf 882810540257738772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282196226605860044900) (lf 8707809033486695284744) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424537) (lf 8117513249515194957880) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 30239724199943) (lf 123156980039726) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092566125297862) (lf 122609103093808) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7718199347) (lf 936830091722620948) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094371930122) (lf 3391869) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 15839084684) (lf 131954281152576) (lf 15839084684) (lf 15839084684)) (node (lf 9076798001593970114710) (lf 1004423676739420234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 936846584397053988) (lf 8389615723) (lf 8389615723))) (node (node (lf 10134659219) (lf 7084306414808068325404) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 666607518017028104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248821457) (lf 1062924286098178056) (lf 17248821457) (lf 17248821457)) (node (lf 8658034785) (lf 97863514603568) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537319477269) (lf 100066832859176) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 122606955348004) (lf 1564855) (lf 1564855)) (node (lf 15906726091) (lf 747674506507878412) (lf 15906726091) (lf 15906726091)) (node (lf 3260709) (lf 1062963868517138492) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 127005875298439) (lf 105565330604086) (lf 127005875298439) (lf 127005875298439)) (node (lf 131956429430990) (lf 105015306682418) (lf 131956429430990) (lf 131956429430990)) (node (lf 1675407238955417700) (lf 1098959680723976212) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 3154239495) (lf 85771570872336) (lf 3154239495) (lf 3154239495)) (node (lf 855780147877691534) (lf 1835104) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003407855819) (lf 122610311299164) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084829) (lf 936859778536783908) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537312389) (lf 6863008536317934354460) (lf 10537312389) (lf 10537312389)) (node (lf 4362543159) (lf 1004413776705437704) (lf 4362543159) (lf 4362543159)) (node (lf 133056612319460) (lf 936823494652854280) (lf 133056612319460) (lf 133056612319460)) (node (lf 3162371) (lf 120952453562416) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084564) (lf 8265006128515753967656) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 21744091205) (lf 122609505796132) (lf 21744091205) (lf 21744091205)) (node (lf 16175177963) (lf 76969840869388) (lf 16175177963) (lf 16175177963)) (node (lf 3506479) (lf 9003074065242245660740) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 8855446061760190873654) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361377491) (lf 122608834625596) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 9002956945263654748180) (lf 2023543) (lf 2023543))) (node (node (lf 26939175854093) (lf 100065222246416) (lf 26939175854093) (lf 26939175854093)) (node (lf 11216124835161333678120) (lf 136353267253326) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1567320846287716380) (lf 7231754255613330292744) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139104664527069) (lf 129749620686884) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642887) (lf 8855301932278463594524) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120780456) (lf 1004411577950584844) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892455) (lf 7453367386077380771848) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 1098989367538040880) (lf 3244301) (lf 3244301))) (node (node (lf 1826971) (lf 136350717116456) (lf 1826971) (lf 1826971)) (node (lf 117661570228358) (lf 1004403883113906214) (lf 117661570228358) (lf 117661570228358)) (node (lf 16040943823) (lf 8117477196528920117260) (lf 16040943823) (lf 16040943823)) (node (lf 3359035) (lf 990906274210873424) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 15100813469) (lf 105564793733166) (lf 15100813469) (lf 15100813469)) (node (lf 61028197556295) (lf 990896932791222314) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541484) (lf 945837291111481364) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 1342130966965370923) (lf 9298239979323086733370) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14832672917) (lf 1004413780866187334) (lf 14832672917) (lf 14832672917)) (node (lf 70926621122665) (lf 101158828245028) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 936828446616682632) (lf 117657408552976) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443187379) (lf 12818571300) (lf 16443187379) (lf 16443187379)) (node (lf 1827031) (lf 747672307484622856) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 8707854085975643488294) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 9150666010240467468316) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 1004417076045676564) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 1062924286098735112) (lf 1925227) (lf 1925227)) (node (lf 3440925) (lf 909834881834975292) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109426215) (lf 8265069182209072152622) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8781650092016033906830) (lf 120959097602096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 1062930883168043028) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 3539325) (lf 9731940491) (lf 9731940491)) (node (lf 26941189349415) (lf 9298086860234290741312) (lf 26941189349415) (lf 26941189349415)) (node (lf 2040033) (lf 1099000918181838922) (lf 2040033) (lf 2040033)) (node (lf 16980599027) (lf 107756703416356) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 8855193845887406506012) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 74773166325768) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 747672308961034248) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 909828284765110320) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 9150404808059149271080) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221944865) (lf 105015306240036) (lf 35738221944865) (lf 35738221944865)) (node (lf 16846250187) (lf 882782497342259212) (lf 16846250187) (lf 16846250187)) (node (lf 3211559) (lf 1098993765584617532) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981128999046) (lf 9150449851752004452406) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131956429430928) (lf 1098983324385181746) (lf 131956429430928) (lf 131956429430928)) (node (lf 16980549875) (lf 7748542319452104507412) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956875) (lf 92368640737296) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 136353267253326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675210) (lf 129755190755432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889492573) (lf 1062960569982205988) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1237015) (lf 8855256896282189807644) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 105012488110088) (lf 8120639543) (lf 8120639543)) (node (lf 7047258181) (lf 1062924286098276360) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 891820483057057840) (lf 3260675) (lf 3260675))) (node (node (lf 270359) (lf 1376296) (lf 270359) (lf 270359)) (node (lf 178127595151364) (lf 122610311200804) (lf 178127595151364) (lf 178127595151364)) (node (lf 16980517101) (lf 990868890009862156) (lf 16980517101) (lf 16980517101)) (node (lf 3309873) (lf 8117513259410799607882) (lf 3309873) (lf 3309873)))) (node (node (node (lf 92918464454791) (lf 3309929) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833158153) (lf 105565599039546) (lf 31338833158153) (lf 31338833158153)) (node (lf 1810643) (lf 891820491177246788) (lf 1810643) (lf 1810643)) (node (lf 8121147447) (lf 1062930883168501780) (lf 8121147447) (lf 8121147447))) (node (node (lf 44531361882121) (lf 9150404794865009737744) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 136354072559706) (lf 1466419) (lf 1466419)) (node (lf 123709890977949) (lf 8117197971152999383048) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606910172) (lf 91263492030502) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 2214764553) (lf 113260167282716) (lf 2214764553) (lf 2214764553)) (node (lf 32439015923739) (lf 105012756545548) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274535) (lf 7453376393276635529224) (lf 7047274535) (lf 7047274535)) (node (lf 3162383) (lf 1062963868517138480) (lf 3162383) (lf 3162383))) (node (node (lf 1564815) (lf 9150593959243499175976) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 1004411579695415334) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 9002947933666353479692) (lf 16040714415) (lf 16040714415)) (node (lf 3522875) (lf 9003074071839315427408) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 1008911880453062800) (lf 8855301942174068244526) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 114912858300615) (lf 1099000916034355242) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663525072) (lf 8117315071340380995604) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 13624369291) (lf 3375481) (lf 13624369291) (lf 13624369291)) (node (lf 11745452171) (lf 123158187999296) (lf 11745452171) (lf 11745452171)) (node (lf 12617996332616565440534) (lf 1004423676470984774) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775554745) (lf 111055640854564) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1204243) (lf 136349106503696) (lf 1204243) (lf 1204243)) (node (lf 16376070322) (lf 12818571312) (lf 16376070322) (lf 16376070322)) (node (lf 53332555735073) (lf 828737101985251336) (lf 53332555735073) (lf 53332555735073)) (node (lf 1958079) (lf 882798990016774186) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 6862972514117985091624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1423205656265465884) (lf 105013293416468) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7315742763) (lf 666609714691473420) (lf 7315742763) (lf 7315742763)) (node (lf 3408159) (lf 1062957271447273532) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 96218610196615) (lf 9150593962542034059310) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434513) (lf 134155384815664) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 882786895388966932) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537279629) (lf 3441023) (lf 10537279629) (lf 10537279629)) (node (lf 91277957943850287122169894) (lf 9150593972437638709312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51133398278171) (lf 1004423677142073424) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 115454224334884) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 7084333436405832597532) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 860280996443275272) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 8707610875103090622472) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 101162049536048) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280076) (lf 102265856147496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288176160) (lf 14965768228) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 68727060930667) (lf 990868890009763852) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162411) (lf 129749620686908) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 131953610063926) (lf 31338833174565) (lf 31338833174565)) (node (lf 1522279351986053138) (lf 1004411580903374904) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 16980582645) (lf 7748569341049868779540) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222795) (lf 9297915697060171284496) (lf 11745222795) (lf 11745222795)) (node (lf 35737416622097) (lf 131956428636256) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956382669815962) (lf 1099008064269221996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 1062963868517138468) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 712727) (lf 8264979100320919928860) (lf 712727) (lf 712727)) (node (lf 12953526455) (lf 1004384090159480844) (lf 12953526455) (lf 12953526455)) (node (lf 7315693605) (lf 8117396129536604045320) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 990899676335603760) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 131952670539816) (lf 1319067) (lf 1319067)) (node (lf 56630687883271) (lf 129757338239012) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584211023) (lf 8117396131735627300876) (lf 7584211023) (lf 7584211023)) (node (lf 3227955) (lf 9003002010946742485066) (lf 3227955) (lf 3227955)))) (node (node (node (lf 92368171745412) (lf 3260781) (lf 92368171745412) (lf 92368171745412)) (node (lf 57728186064937) (lf 9150449853951027707962) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832787653) (lf 936856487451033668) (lf 14832787653) (lf 14832787653)) (node (lf 7986667575) (lf 828753594659684388) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907356971112272592904) (lf 8264979093723850162192) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1378164161762451474) (lf 138553498501216) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 16980386013) (lf 666607514057605128) (lf 16980386013) (lf 16980386013)) (node (lf 1007727) (lf 91266444820518) (lf 1007727) (lf 1007727))) (node (node (lf 1261038683465875464) (lf 138548935098396) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 94905178124558541550600218) (lf 122605478903828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 8117477194329896861704) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 120953259130928) (lf 3490065) (lf 3490065))) (node (node (lf 270365) (lf 7084369475098456277038) (lf 270365) (lf 270365)) (node (lf 1486237360290619402) (lf 1004418176765280294) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 62129722695761) (lf 9002956940865608237068) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375425) (lf 1098993765584797778) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 872488965) (lf 3260747) (lf 872488965) (lf 872488965)) (node (lf 1315106069458231300) (lf 123156980039726) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 114912858267791) (lf 107764957872176) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679219) (lf 828743699055116308) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559941) (lf 3539321) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053944579064422538) (lf 113262583201856) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16577650899) (lf 1098987173548294214) (lf 16577650899) (lf 16577650899)) (node (lf 17249018041) (lf 6979715108) (lf 17249018041) (lf 17249018041))) (node (node (lf 5570224147) (lf 9298167898639304491024) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 122609640030271) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095471648) (lf 909801896485879816) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067569) (lf 7674728333653995716650) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237069845) (lf 8264925063722461151272) (lf 51129237069845) (lf 51129237069845)) (node (lf 516151) (lf 1099000914557960212) (lf 516151) (lf 516151)) (node (lf 8255266859) (lf 8117234002149041668108) (lf 8255266859) (lf 8255266859)) (node (lf 3522847) (lf 1098989367538040892) (lf 3522847) (lf 3522847)))) (node (node (node (lf 882786900221427845) (lf 3539287) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 127004935774343) (lf 9298276001523035996206) (lf 127004935774343) (lf 127004935774343)) (node (lf 132506252353743) (lf 891817741525762098) (lf 132506252353743) (lf 132506252353743)) (node (lf 13724936103172250681444) (lf 945837291111677972) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154255887) (lf 6198808649475800924176) (lf 3154255887) (lf 3154255887)) (node (lf 96218744414351) (lf 9298276011418640646208) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 1062972121699680338) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 936856480001851428) (lf 16846119099) (lf 16846119099))) (node (node (lf 1243008891726479364) (lf 8264925057125391384604) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651826838) (lf 1004410478170505224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 828737101985349640) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 108856349261872) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506840682637) (lf 105564391079976) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231119008) (lf 122608834625572) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1639371844329750628) (lf 6789149493632830849036) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3309867) (lf 7674755369545411149892) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 123157516910646) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134419) (lf 1098983324787834936) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 9002947938064399990804) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892968591) (lf 8264925050528321617936) (lf 13892968591) (lf 13892968591)) (node (lf 62126769446953) (lf 138554572243056) (lf 62126769446953) (lf 62126769446953)) (node (lf 68725718605853) (lf 6124949611188743929864) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 1098993765584617508) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838921751) (lf 105563585773596) (lf 5838921751) (lf 5838921751)) (node (lf 12953526441) (lf 860280996711710732) (lf 12953526441) (lf 12953526441)) (node (lf 16443613413) (lf 990866690986704904) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 936857579513495600) (lf 3211529) (lf 3211529))) (node (node (lf 1826977) (lf 117659019165736) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 105014500917286) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194347) (lf 945832893065166860) (lf 16175194347) (lf 16175194347)) (node (lf 3359031) (lf 8117513262709334491216) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 101166412513416) (lf 117660227125306) (lf 101166412513416) (lf 101166412513416)) (node (lf 16443400341) (lf 990899682979577924) (lf 16443400341) (lf 16443400341)) (node (lf 16577880279) (lf 936839987327189028) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697059469) (lf 8043645186436697161744) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308953267) (lf 8265105228598277226574) (lf 16308953267) (lf 16308953267)) (node (lf 1135030266232520860) (lf 666607515668217864) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 882796790993616934) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 123155772080156) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 105013292957716) (lf 138001260109979) (lf 138001260109979)) (node (lf 66527500754985) (lf 8117504215927661133832) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277077) (lf 134148204068912) (lf 3277077) (lf 3277077))) (node (node (lf 270353) (lf 8855256906177794457646) (lf 270353) (lf 270353)) (node (lf 128657491869899) (lf 1098983323579875366) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129454063665) (lf 1062926485121990668) (lf 62129454063665) (lf 62129454063665)) (node (lf 3506497) (lf 1099008059235991656) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p32158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143484c46178752185a8a5c03b07a140c61d2903085930ea4164442f8a2210ba267c50d099d10a62888428884f1444213442d8a2210b219dc3a706750cfe1d3833e86830e9c1a0438b874a0e2a1c2c3a507090e0e1d28382894f143c2534339874e0ce219ec3a70679403e06b900e877b0e8c1de43bb87460eea26bc50d09ad134e28684d289a3143426844d58a1a1352295c50b0a55452610690d2a0ab0e9c82a51478bca18528a2c11300ba09328a1c1752283214c3c3c89b0f0d44fe75186d11d3944f616380db01a601ca3cbc79703a944ee09f90df079944e63f1883d90b220f23f0c89b0fc144de02e81f2a26b17943075133852a0e0a898c06b1a7d44be322912d879a2034448512b8f022242894c5790d410b1638c82c503e50fb6032857b07d9449e35a86af0615449606d80d70035448e281872f0a3944867158f47035a373a88fd11f06a20d1c4d344f58d6613d4376511f948e0d2c4df511d8752034c30b511b82fe06d288cc0cf03e5445e0fe885b036a1e4e4018792a22b1ad41c245218a061482889c5e10bbe151a888c8531133226c44c510f86aa0d4c1a789a4a21b02dc0e54f01830e02c40e14e178e66173c3754dc18b66151a527ce171b8206b47804387874a0e1a3e0c597010214e414888670fea1f024d7ca4f06a20d1c4d74a4f93960d2c527510b80b2093a884c5790aea1c62883c2950709441616d8a18a2071ad41c351019552260c1c68a84877f1cdc1df50ff90de1d864268760a1871cc485390c30a8e168c375502d806a01da3e1d02d0f8543f605f82ba87130e941c450fb874a1ad41c450f98312072287bc20b016e0442166c3a9059943d61d1820d077543ce2a7858ca1e3020414650ef859243b62f685e90a8d43ae0408292a1d3153c1e650e78e3e1b6a410c5a11042438a872c3a50c5618b41c250e381120a4a406c84d10191e064268780a1c30d5432250df901e1e0e3fa8782a1bb15042a186c0a02715ec80942cf8e1a1c243838243068207a416750db87461d0c10a83bea1b31d0c10a83c0a1af17641d082db017e0ae286ac0d30221434e39b83c0a1a31c8c1da50cf84220f02379c0b701621bcc02e801aa19b15541e550cb8aa6008c11050c98aa61b4c2e150c78aae165c0409061052243163db87a0a187429c3988718a183144428783eca147084c85150bf81120a423e9c2970532101208ac8a10fa5043e08a81db021d42f616a82df11b53f1e06a810c9d873b0c2ad85571f8d3b0e76185531d8942ee09b846c864f0e7c193475f8ebe201a847c39b211d42e601283caa16f0cac80950b58036405c183833ca167024420050b18316061c20050af8a1e406400d818503e542b63fb90ab91661f0a854c8510f1b22a43c650a78d621abc2a350a58422428e0698112a143024420143c387460f0a84fc181097d42762ec82d50c0d10ae28880df0855426e0488404a1331adc23084d2a12f034c08750958a060824847851f21271ffc42bc85910ad42461088112a11f08241dc508d873e08942ec82bb03a60ca2845c6ad03060dd2844c3a50d7a177c38c50878a1a0e9435f8718a10b00f41e8508381a60736108810a8397072c0eb81cca103046c09f421f8aa2087a83fc57100a20f6a83ec0950a820a7c83dc18d003541e612c9077843a41d603687a30ebf228c3af50738bca184a838c7330dd141be43a87a4a0db20dc4598784a0d709cc10e50698da2170a833c26d0439419629d83e8a0c71b4432350618052088282fc5950b7d41762cb85bea0b70f2c2e19059901221d644a8874a0af1b4c32347518ea2223c32350558d0e05a419e48199032228440250538be6112a828c81911421e82827c10500e941362ac904b805e0f3a824c11d027d411e2ad8220a08b07f40ea851d0f2a22cc4275043823a1162820c13f0f4e1dfe43d877ea07f06bc055503d82ae19b40bc869520771e2442c889ca073178c309503783b60764166870f067d185e2f282cc8b8b0e7c0aa866f06521a543ef88b3112d01ee35984d280f301ec00780788b83171429785c08c2318443808616a06b16542e150338b66026420150318d7a0e1240dc5470be218ac38c41298a66162a093c129024e07ca3d6c58d10361eb2215c5ef08550b2e1d482caa00b14442f7842e8de706e40de80b103e6049c80246f18de21bf437950058176006c0dc81bd200940be00190248f6b144421547598eb21ed23d9c7b3102b213440a502d916621f2408c8a110311d263a48810a05715bc11850299022206e45088688f6f22843db48139026206a811c597204520c63a88830a04f0004435c56d07b11d2e3a5886a8fb31d443ec48138e96204a812c59507f11f5640e8895105d1ebe3d788a30fa9408e43985c290430fe43aa87be858f0ea416347558eaa20823dcc7af11461ee2810c7250d25407e45087aca03b1f5c3ddc8950f75406e2b7858c8eeb220c3ba501982c6059c00d501782ca058400d50158a1a0354068801b08c6134c26885af08050f061d183c0a027019412743b787360eda808c06f00e2006a807c7050e020a5c165500d830e062c202500ba01617ec2fb8f48a0173d2c2ff8fb6a0132b245638439120d401e02e900580c207ca471c2d905c6238a801d003200a007c0118d92a00b400c67b802919b5400e0108027005a3372800c2090769) (ReplayFast.packedGroup 6 0x457e390915ea48f449416640bd8baa02f2922c0df0599490e0c481c6a48319dc193523ba47605e291fc15f0cee43ba91ec7430a551fb63c887ec8f2705fc3558793036d48ee3c3875ca1fb011c2b790fca4730a5c1655237873a1f9c3ad8375029e0bbc19e5235846a0b24163870f03d20cfa8b3c0df22cd48ce3b6880ea4631634917c74b100d41ce1509072a45b083c8eb51bfa37e0ee2915c035220e006a914d15d229d489e0f18112a44b1e1c3fd83b8a44710c408752218b9e184a8bcc20922f1487e0ca8386a43b20ec4294d319b02348412d8d30a43711fc03d5219876e06dc3c887fea42f47141e644fb8e6a13ea8eed1df052a0f040eb81db23b9485638491a4a4271d048674187830a061c8085211816642ba8ecc17f23b1483e0c28187003547661c891d8a41b0844869520b83160722904c18921f5481e0c28143038d1bbe37f87070ddd48163b68878a40719fc38c52018c621c628ffc20d23fb1d041e051fb8bba0ae28fcc58d23ef1d2c3d151f58e020b328f9c02b015147c602d8074a3df16c414f51ed8e8e47ae3d082208ef302fc2ec8778a3d30a548d281e321f5479e0bf838d036d47961c98723076d478e0fc91e1235f0e448d751e189c21c8428f51df852a1bf4380838903c646928eed1a50e120e228edc17f23b31aac1bb51d78e7e14aa8eac2090e5e14828e9c7410c29474611a833f03d2185a8e7c82710c5461e430883b093502f605e81d1230d4736290914102f122be39688aea39701a41118282a39305fc0db878d10a2146a8e3c21d238b1eac40751c380e202d408751c1876a46fe8b68178a37b405c19f51bb819610528dcc6bf09ad46de2e68546a36b02d4057801aa367116c26b51b18cee057c24d51af8d5605fc1ce84e10e4207f4281884f10a21f9c3c6888f06ee0dd40da81b70dba1b6c83480810b2e187c08d85bf10e61edc08a879d05220bdc33a85db10bd46ae16b80bf235546b601c80baa3570edc8bf80f8a353176416c88aea34f034c8d2c295059522be8c291730c091e4e36e8793115d468e0c186ad06ed468614582a6a33f034c87b519d80b209328afd15f0a3d466e0ab817889f7083c27d852aa333062c26a519788b6133a209c5d7082546562bd83eaa327078c08651918302137c8c7c6a9097d463683785c2a2df45bc302518b832a1afc26a51898f1621228c3c37705160b2a8c2c1fb2301460e3ff88570a41460639683b6a2ff1ddc3ff517d81a60b2a8bdc0d322d145e639783b722ef424c28f51759102181a8b9c801110d45c63a38804a2df2214290516d8f121ffa442c857110945ae069829522d3179416551678bde0b2a8b2c5dd0575458e35484bca2c3453c8afc6dd22bb223c428515b84ce3a7a8acc88f0db9455e3ff8857224545564068798a2a7217c42751518eb6213a899c20d0785441e02a805703e543f63a98798a1df0754431477981f218143bc8886a1a3178c2164073802a01ca85fc559225d42f62f18614a16b3a4c2ac8ea2a13f1c8484ac4e1229d42363f6872109c2215c8a750818bca0b2283cc7ef10b541a636d85530db91bce01c86f2a02b033c80a42c587520b12833c3a7216941162819044a0c70ea4877503f85aa423281bc02320f11476393851ca003009c81f49af8aa6418a45ec55b20ad22ee2a9906891730e6c84a45c5869e171245bc3a5226522d601290e89043022441048b3874243f2458c3a9220d22a688789ae914f0b8485e48a387364342450c5a1217d226e3a08612912b141484f488383ba40da42cc02d208d21360179080908f154483343b987360ee215cc3a10571147e281851e86530e7c19442bb87420aea192c39f06490c8e1cf832286e70e741b942bd87420af215bc3a1056d200e1cd9000876b0e6c1da44bf8a0a12fa209c50908251dbe401876e9003200c40047ef90061fba3f2c8030fc91f2640187c88f17200c3c5477990061de20eac85903a91e4642c8790904f216441347f590b2211a3bbc8590eed1e2642c8788801b1fd400647f38fea1fca3e8c7f50fa11eae3fa87aa8edb1fd43b647638fea1d8a3eec7f50fb91d4e426875290572134415476b909a1daa419c84d10651d5e44187569103220c440483b913620ea447c8a9114d210e45488428fd322a43f4485f9166217a3adc8b30eb521064598840906f22cc41b4825916620923f3c8b30fcd1f7e45987de90f721ec447484b90f6212a3f8c87b0fe1207644a881c8f9b22543e64767912a1d9a414c8a310511e76450879c819b2284066474791421d1a416c8a110591bee45c86fa90cf22f437d4865916a1bea431c8bb0df5218645b86fa90bf22c437d453990c614e242ec8610a711e7e42f85388f3b217429c479b90ce14e23ccc8650a7107563ce81d48f2b1e6c0ea476f8f3e07523aec79903a91d6e3ca81d4819b1dbc06640538eb6014a3abc75d00a500363ab800c8ea71d4c006474f8e9e00323a6c74d00191d1e3a3800c86f30e741bc4371873a0dc21bac39d06e90dde1ce8376897b141425e44958a0e125224cc5070931125e28384968937141c24d44158a1210528a7c5030a39146e281851aa24708248915115874a445203dc50d00f50efe1d183bea2070e9488150b78af642da847c72f211d438e2d090e2a17718dc85d514d8aae4182832c05b20c9422e1ce908aa133)) (q (ReplayFast.packedGroup 6 0x1ea41c880c285632e845fd855106da00b411087a710f61ea43c087a1105a4bd409d8b13074a0e641d383a9074618ec975831d06360d0c17792f117ea412422b81ad033a069c32388bd16b60e445fe8a4114060a8492c8bdd05622f7a1b6cba117f615445bc89cb06860c345f48be12596094c10d87a70fe24b7c970836b06da2f72970c3a5074e0e8c5208395250e05540fb8bf18fc61e240ba436d96f2272c1898bff17f64b7c347868d17421544965825304361e9443a830d17c22fa4589870d0e0a0e641d483a305164bfc5fe86eb25ce2fc43698a1b06da16f42fc92e0a5ff2de45f483a5075216a4150829f16b601f497f81b3090a2fe297fcba100522fec2a892cb04a6086c97ec7a90ed602a296fcba117f61544965825304361e9c43d87a90ed62de44e5836306262ffc975830d17c22fa41d283a9074629dc320836b07221b4c5ee8bfd0b520a8497f52cb96f2272c1898bff25d60c345f08be917422fec2a883a507520e8c97e92cb04364b7c4d987a90f4e0dac3b5887b17ba19042d482a107224bfe14f8b5b00fa00a405452cb97f64b2c5d052fd874e0e8c345836693970e9c1d18be513961a2c14088a8a5f70e9c1d483a3069e27da4e5c9cb17422fec5f28271074a0e8c97cc2811365272e97c831117c22f945d08bfb04e2154410d8be90f461d2c38b870507460dac5ee89cb0cb2193432d828117be4bec4e485890c1e171c2b38546a5f717cc2fc92a917f9272e5d08bfb17ca09c41d189caa5f32e845fd8be504e21c1438983a317fe1a8434889cb8502272a97bc1b117d1030e3c08ba1005a4bd409f81f716260e941cc83a707520e8c32e8663157e29e45288a1b250e05fc0aa87e303aa031c0618752a5d7187c9758be0a5eb047408d8bf525e22f82979c61f005a08843d0811502360bdc3d3887b0c8e191438e85c4a5e30e941d392ef826e18dc18552ed8b4e174a975c3a5074e186430e830b026e2fd2974c09b23412fc62cb8bf117b94b9e5fe8be90e1a0e9438283a317fe1bac3698a78a5cb21d42de52e38ece0292970c5d9056e1f263e48866a5bf2ff45f4870d0e0a0e8c96f8bfea1c3187c08d834b05ee045444490e0a5bf1bac36989cca5bb152c96dc5f90b7d2fc61d283a90b1e165414f809917e14b662cb90ea8ecf1d9c3d252d78ada01241ed52d58ada43ca969c2210c8a4b4643d87a6a59f00dc1e852cd8c3e1912965c26d17bd4b261358bdea27344e424d52c7874e0ea4962c0590491493e2ec924ea587110c86852c1873a1aac42f52bf8fbe1fda95ec80110cd4aee2a183e908d711ac25352b98e72183a900c63524014ade35586dca56b148c22452398036449491c52b3805a0862958c56322954abe39f8213088a14aa956c2cb059a4aae14c82390a8d4aa62d485d2a54f1bfc387860ea54b19b40ab849aa547065435f84d28db71c8436d52a1819e034400d5293a2fe0ee2948c17f0d560dd291ec2152479420e342834083f307e442788550eb61dd40cd80f6951319dc0af83288fd7084406987eb25220b2a534c4e1036d1fb60ab866d09311fae1088ae921064834069828b25124a4c11192130fda02dc8ee90d907820eec38d835714d22c14583898915121fac5334a6995ea29a44bf8a8114be1fae1c891db250e1f843f54a6993e21614534529f8f561e6a94ec2ef0c760c6a3f6c21115d21fb294dcf7d1b1e09ac773524984220eea852c26f1d3d2ba61b0873d07851fb68528ae921060a2c04d80b723ba260c9248203150a05fc1c887ec8f270e443c947ed8fda476a852c211214a0eea94bd29725363aac1358f36a53709e41398e8ea52f34fc6ac826d1a2d429694b8ae90e42080c10880d32526088c145834306ae429494d821101a64a4c16091a4a14b080c0aa92870fc6215c3c4852102f210c403490a4a5374a6c521839112994a6e4a6872109c2453c42787e723b6290a94bc0b721052ba694b8ae8a533148494387e58fca216a94bc2110e360f02574c21101a64a4c1118ae906ae0eea94ad01700360bf419e5293859a4a4638083c0a51b0c041c34ae9a512034c10883c10e020b34948901324c21cf48fe920d15fa4a34574843315f54a4610883c10e7a4834218928d15f94a3e23984a6a51b080c29088530fc24a1c5324a698b8a29a2944c21125114a2e2198972a1070844841928986be0eea935c34f24d54a1e1a7928582aa19bc1945283873a1aac2eb885ea50305a4253527f840605e293ec66d0d2549ae0aa926ca107420c867874101a61c04166821124d6483414c83bb06ae442c29d927b8ba60aaa93cc185038504c609a813103e549de22d84b0a4eb10bc22352738296070a938c15502ae2972937c011002a01da936c727239b080c8e6526b85960b1c38085ed07860d7c1ab910aa4d306240e15267874a06240f9526583120e22567c90d15ba10dc56752638dfa1852930c5ef01be10b2920c15f2481497e1bb925d8fd21fe2918d2310795496e10290d70e5a42ac3fb83b88fdb1fb40db47d38bde459c06f82cd0fa608dc11c83eb085d49660af867703aa1f8c193525781b6090416651518a06055c8a88520a4ab011c11952458bde4912929c1e906814946225852aa49f0b6c302524d8f121f8a925caf5249313844c1515d806a01d219cc16106711b6e8a7915d0db528c606080bf1461) (ReplayFast.packedGroup 6 0x2f540188b0f16a24b1c13e825318ba087434887a30e964b52587c03116350bce982856d0c3e0e941d383a916b630fc5968049004a2c3c1298249049600542a0829f174a165c1798799178220549838402961f0094587856d0732313c5e092f319ae2e9261fc63b0e2e1c1438992c704fa183c5d58bb30d4217e43488adc97fb0bd45fe8bd1199e312c6234bfd97f62ff45de8c3f1936312e0188b5304a608743d4880d21992ff66258b5304a62ff490b8bd497fb2d4c12992f10ada0e941d383a9242e2f2430e8bfd04a215042a1830b003204ac14f8b75174a00bc66bc59722aa0f325fec3a5074e0ea40208015002e01641858b2d0a8a22d414f880517fa2e925a9c3a5074e0ea4124824b002e4b8217ac3a5074e0ea417a930918964c3400b80590616150c316824b19122d4c5ec825319ad4c3662583a70752092412882530ace4c345dc8c8704364c463d1874b0b164c3e2fc8c1ea61b0e9c1d4824904a64c3497f8bd4a61b0e941d383a904a2150c185812b0ace092412992ff16ea00bc1e688070e96162c2fc8baaa5ff00c497f4c4b97f60e9c1d48c3b187e2ebc6258031261a0924129821f04a615b43d1874b0b1617e460c530d8062016459d8b1b84e62c6a984cc8316b62f4217ac2f519064c165e8930526122d3a985c08f053d4c265e88031186609ac58d530788120f62982c031258e094c5a2530381020292311c523089d0bd617a862326022d6c6448b3d190e4b1c13e8253183e314c2fc821b0f421e8c08a874b0b1211cc63d8627024a0d3c17b521780622d1690b821c96832fec1d383a90492092c9638041002a15045a08b4508061024435530197f60e9c1d485670ada094402c8b408c470bd45fd8b2d177a2f54963856d04a62eac2fc858b10da21d4311905f1781188e979905d17490bd65fd83a5074e0ea4311825304e609241258bb9177a2f5402080150a82159c012829f174a0bcc5e08403081221ac3a4880521710bce2cb83a5074e02241e588050f3a1d1c17a82f31485188e5fd862318de335c5de52ff993e0f2a58dd2ff0439188e1cc8b1b17722c3c5ea8c4f0c462f02646c5f71591313e012856d009216541e58805189e201a311c025161e15b4024839925e62e942cb8c8d10de1e642c5858d0c4e189431187250bea218c41e83cb100a1d243f683daa5ff1ea4646c80d21712c6e2b6804917f61c5c0f783990046335c58d8c87043e32343d087a90f4630243a487610e964bcc435806d0b1610bc97ec0e30be610dc2258c76a5e70e941d492c98b66026414f52598bf2162a66bc0312172327e4078c958f56087a646c56d0092165c10e87a10f46313e3a4879d0e9621ac1ed86270c4a188c2c5858d0bae1fb43928c43907a218a60ad25908ad304e011821e97fb15b4980418381862fec0c185490ac615841d483a70a76092c129825100b20e9429e8015053e14fc00b830b25fa010460a8c13177a327c64d848117fa008c64a84050da22fac6464c1597a2334c623848925e62e5a609c3a507520a7c6278ba5182a304c24080231886303c10f92d1135d313e2b68c4f17b22f5462185970f3a4bfc9644c4f8ada008c9818c4f19ae11c42cb8cc1043a189c94f53038ada310c10f87a126031d243ce886b0b42165c204840319594bfe44489ae9887187c30e847118854bf65a98b5116822d3c5968b371676165c2b6861f25f31e743d0821aa5ef47dc2c552f5801e0f42975c2e305b62842973d2eb14c51f1e47d88dd05b224521d9c5410805060e973850701862fec1d2871703de0e640ee81e5074e0ea41d1908522960f44007801109022ff412881c50a8210142178a9314f628745298ac512da2b0433b815f03061ab40fd85dd01964b2c3e387e310c60aec1d98a88a5d70d1c1a78aa8a5cf030c5fd81eb0e2611c42538ac2a5c3150c18552df823a187422b52db8b1e42828fcc55123f2087a965c50901960752829c40901c6414a964c4811799496641987a897ff1d4c3d44bfd8e1a0794238848109a52fee1d383a917f315ec032825097eb169c84d4beb8aae0884837903497d301d45f2c01501752f863d5822097bf15745ad4bdd8f421ea43d288110ed621d41fc80a5086e16fa061c0c317f52e8604192fc96f3105c81940c381862de45d0855109122fac5adc031242e0882599c49d1627016c1f549cb811216841fd448d810602a2061d2f516261e9c43d8ba1005a1ea43c0813f091a030c4e58bfe8187030c975864707262fa2246cba116662fe42ae855b17d612345ff4b13974200b411085490aba2fac9678b1296672e844e58bff10b22e8497a802d0f521e0497b813e96272ccc5d092c92565272e5d0802d090e2fac2ae89cb0f5208824e5cba10aba00b41b6c80d079d030e0618be88563016c82740c397422fec2a8836d005a08843d4876b02760e940ee81e507520e8c0618be105622d6c0e181ad12a20dac5ee89cb0b520a7c03e80a893970aac158c0c317c22e845fd855106da00b411087a510ea0e941d482b106d62f74150808f053e2ff45ef858f25b50ac61b680c317c20ac45ff8ba117f6154401682210f4e1fc43d0811525ea0be41ca862703622fd423c8bf881870ac45ff8bfb17420e941d1830f17ca09c497c8ba117f615441b6802d04421ea43c092f5027e0ac45ff8ba117f615441b6802d0442))) (q (q (ReplayFast.packedGroup 6 0x2f2430e8545209e2e948878bd50ec2303c3238889105a1164259909b178202242d09056981f15148278ba5060a030c1d283a917560abc5da86d5179a303c0448bc117ea45541c7839309e624d28aac3a507520e8c501839109e624da607c0c3055e0e941d483a3181e280c1c88937038202c405c8b75003600bc09f80410e8e1dea607c0c3055e0eb41c7839317660a3418687bf16ea1e04017813e8fa30e941d483a314220e3c5024761a21e2f54978800b0ec22dd41868bb3176a15148278ba5179218743e8864523122eaa3e8c8930fa2222401c904f174a030c38681e520ae16845e0809117ea134c0e080bb01c62eac12e8c0ea0af1edc8278ba50186415c148510f8a8a413c5d2859725e22f2430e8bb5111b1b4c323888d10ea432282bc2af1755334e80f8230999f0e645dc854f17a10e66179839897d300cc5f44bfb8026006405d43998732334c0618031199d2cde08b8b368b13148c088439999a62fec2c48399242d2c5e406904c8733030c12a8b7f018609541cc8c35061e30721ccc0c304aa00c4978822118562c5c1cc4cd38b12320a62dc255183d0e6630e811d01860e643d087a90f4e20b43c0887b08ae116482486450c8e19b40ab86a909be06040fb871d0d2a40f444e80470fea07543a38087097d301e30e905697f716240618311161e151429f830d17f62d8c629803904ae086c3d087a50f6e1f348278c0918c6030c60380e3183e303e15783ad05c9301e60f904f1812318c0618705055e0eb415288a1221e31cc2f98bf50122174c27a80ba97f70c34061803117f6224c3d5821d04aa095c60e4bfb96de0c3458785450c320c445fd904f19a6191c62d8c070daa12146074c5b98da186432386d522aa316c8c4c0c3075a0abc97d5155890a30ba887c2af05cd413e1d283a926152fee01880c317f6333e12b8b4497f70c34587861905de19145fd45898186096c97f858898ef1a4432242b180660ac2637d18902f11626061825b04362d8c3d087a70f4a1edc80f887b0f9a162459e8c6f190e4c3c64380c304b6088c38b87050746333c644830f18c6314c3078c1f05020eb44e44c6f8066335c6048c6f183e030c2b7825b055e08c4174804101c601d2637ccd71812030c2b7825b0be6307c2ff82af18ee08c4450810500a231cc6378417089516263d0901f16c6030c2b7825b008e08c42c48c8719ae30241578c1e99af0e941d485a926151626061825b0ade01a43d1874b0f4e21ec66b930f0b11335e0618223074e0e8c6678c89061e0a148878c52999f4bc463d861d117a318a662c4b507f533062a182509977086c64dd06f0b7d32662b68c5f8bee162a62ec56d16d317fc2c54813881640bc409902696bf2d7c9798b68989f15b42c54c4b80b24572623c81307f130fe08e90490c8e137c22c4c398dae2faa5fdcc5f062230e25cbc3a507520bd25a9c34706a629625a7c545053d2cde08e83a5074e4bc4185862d19811d8608d811d175e4bc45e4475f8d1619121b6c025079a1d7c03642f585560a8c2d4829e830720543cc40c38306030c179c2f30aa2153c5dc42f3990615745e840c38306030c179836d166e320c018876105ea2d145a7826b18651d8662d876104a609bc9638b4e8ec3316c0188bfb19320e943828713074608743d4876116a62d3c024817100da2e5c62586a10622311c6368c33051203b41d68b6f13660a8461f4c4b98b60e9c1d1828911512d4e018821d0f520e9c1d4805904a2150c5a94c3f86d630425a9c78100622d4a5fec0e322b92d6e25384b096a731b461f848b08e6120c5cb8cbb198a04740d8813e968300cc8274b3b8a82174a59bc0c303060db41798b5b17fa0db490b8031074a0e9c1d4825304e6092412592c716a64c0400a854116760a7c30f8b3704421e843a4879d0b422d025fec0c303062ff261fc31d161e0c5a5fecbfb18de15b45fe8b3d00460124139821d0f421ea43d187490ec21d2c1ec806d0b16102497e4bfd874e0ea4963805905ea094c1288c530a7615043488bfd0d8619245e2cbc511252ff65fd8c6f0ada086c2e987a30be61d2c2c44b5b8186060c1b682f316b6060c0618c890abe198c5fe825304e64b1c59e4bfd81862fec0c18c6f0ada16d41d383a904361e843d487a30f6e1d243b0874b0b1a162c2f987250ba615042d385a904a231cc604804100b222841ec8b3d0bb2102c01187c300d92f163d5821a961f0e941d388b382560c2a3e1c2db249e1f0c459436d85e62ee45e8836d161d2ef62f9858a96a30d3c5234b1b8b4e4282587cbfb177a0e9c1d48b0f04a62c6c596805905ea09445d9853b0a822d4443783c7901a0f1a5a8c56d25aa162c34885f317b2198c2e94b1b8ada012445a88050e920f6420488070e96203c3b1802500da162c07184370be6112c5e24b0f874e0e8c454836717650db6345836d05ea0d8c5968b53004a2ebc32e83cd17b2202c30f887b0c890db63458bfb177a2f4438b8705074e1c4c1d48bb30d42157c32c836d165a4b1c02c825304a24b542a0886f0ba6203430a83cb003a00ac03a810516b10db6012827b25aa0db443742f584fa4b1a179c2f517f60bcc6378c831772321c2b68b0f167a09cc011931104392c3e5fd8c6f0ada4b1c13e8253183e314c2fc8691043647dc2c442f385ea2fec5fe82f316b62ef2179d30505e6) (ReplayFast.packedGroup 6 0x11642598405090235dc8298bdd1afd0dd600e80c71a52156c0ae92ff0c3a00dc42c87a10f521e9c416878110f6116422b90490c8e19142828157034a066c0d7871d0d5219b436e88ab115a20ec3fa849b097e020c3a9804d03aa12045a5415d818e34a42ad80530c3a00dc01e801d002208843d0882d08b212cc2028d05096a05721b7cbe11069031e694803d006e04742ad861d003a08843d3887b0c8e031c36a815c818f00f401b811d19fd014e6948037007a00742c78053018e047467b8d05208e1e84408822b02bb120468440c79a52014c30e8037007a007400780c719ee34142ad808323d615042c7882d0f3a1d1c22b849307ae340a063cd2902ba339c0ae855b006e014c2c7861d003a20d43cd8457018e15b41eb88590f421d1c0418d78818f003c2a0849307d6014c01b801d1ade4c54063415d806e014c2c7861d1a3e0574417881d0efa08ae0418cc482bb00dc22c84b50ef9048e98a877c818f12046b840538b1e187401b803d003a003c2d385b306de0bbc0918cf71a4e344408e85530102301c3dd90eb0522031c029879c818f00dc439879480a720b43a3845908ae0574063822b07ae422c3f4805282470dbc177801d007a00dc2d985a70b1e18742ad86730442047409187a10f4e2c9c5928d0b19f21edc3ce887b117a431c87586470c8a176c355871d0cd621943f4837486df00dc01e836f0ce6049408e8cfc8ce7156c007801d006e18742d385b304421e9c43d86450c8e1c743d288750b1e1e843ce882d0a82116422b850509261aa41f5874d117619cc2408d388ce719cc04090c70e8e0e842ed815d018e08ac1eb87570df51d3669d8d7301020f5c3a3436f801e007401e80370b66169c2c7861d165e33dc5958d271a22345408e855301024b641b787bb05221d3443a879591761df62408d228e9b047430e882f0efa21743a6845720920574063822b07ae06943ca47bb8a82163c3df87bb10661d4c42e845709260f5c68e52d985f2407496c4d1d87d63472694c037003a00f4686811d1a524c3c6c8931126194c3e01b930f1af634a401e8d0d023a007400885a7080a12cc98b882d08b214c497f8d64a62f00dc01e8d0d023a00743bd9311027d4c3e01b803d1a1a00749879315810604740d784b5027e1dec408882d07f64c4e29b8458a62306bc987c4811b192f76041859517b94c26984813e8f2b1d5c3ca530da0824532984c459105a1dea681c3eb1a054c1e0d69048a60b1acc26753018d06151a97fc1ad2082088297ec5a708054bee2d984049933152c64c91f704394bce077810f120d4bc62918446a5c317cc22750538b2a409496390530b7d4b1e04180a4a4ab09cc60952198b2a17dc2df51e584e6087a8c4c56d00920f62812c0832049301e60381ad11221e0482451558656093a887c56f24a9413e8ed872324ba0ed2673c7ab10b1335e33086ea999f1a1c9404c5b8a7a14ec20b83e9002a100a59bc0290046339a3ecc29b03220e0a3d7c12505f21ebc11047bd805a0dac08d82930f7a1edc3ec87a105f214c411047b184620ba43e687b08faf095410e428f810a2f7c14744798e520ed42608692851f02141888b631876030c5c38479023600b46318b37044214bc2988557190e335c604836b25660be411287d70f760a3a59bcc6318762e1c08d802d0f521e0409f81b118fe120c18d44798186316c08d802d166e3224631821902361e843d481150f020bdc09f8627036231ec23c8c7e966f156c30f821d05ee1ebe08a87a0845f2cdc3d0821d0a6214b417b87af045d2cde80f8115166d2f6600c829e979b47943ad87f6979307ec90c4b75824a2dd25d7c55d174b00c41104b758c4e116258bd2cb10c508a606183a5075208a4113879b0e8e163c03ec07d053d227e2fc8c82911b002c17c48778aba1d8601883ca8983200444f408586222ee45ac8761176a2ecc5d7808516ea0c4c5ec85590c3e13045d28cd7209e2f542c7888c8fb721ec43b44c197660c4c5ec8559176a13040928cce89830dac30f82f90fb61f5c08a88330f76222432386d30daa2f545e690e317822fd425984c108b22f22042cbaf03ba079409d831b162e02123eec2f90fba1e6a607c7290d26227c400820107712c3e40083b8948b1ca41dc408582362ed406183a5075229145d2836b010a189c5e48bab055e2c3c49a4085976a046c5228ba506d600bc17c87db0fba1e04042813f17922c3e0d884791799291666b8bd50aaa2c3a042cbb5101e20d422c8085148a43345ea4a4589661b9c5fa8bcd096a2f02042c0c3074a0ea41d190cd17aa335c5d28bab06d60abc50689350726280a006c085009600323b0cbaf01860c845ac87610aaa15645ea8bd9181e291282bc4b508b1303e66b8ba501860c841d283a707460d4c6078a40948b335c5d28a45181f0dac5da4a45874a0e9c32e8a448ec32ebc3b08b7509162f646078ccf88ea2f22607c61f01860c841d383a3024a0bdc3ed81151066222422c86470c8a0d4c0a584851292137c5e647598eb2203a59bc22f0a6a0bda3b0c13b07330d0c18a43118732333c5dc876117b20c445ba8bb5166e2c3a58bc483038d2c3e01783cf101e1e0c09f81b109062f323b0c399199e2d649788bc917721d845878b75181e2e9466b8bb517aa301c58b8890981f0e6406183a917560abc50e4761a5e2)) (q (ReplayFast.packedGroup 6 0x11c1b68b9901de2e3a090c261170103ae00685110a1e2e2c1f68b7b07b62c2c2808b4b165212045c480eb09062e7a075c54d008e099c00f8083079620144078807203e20443b1874b046608c41fd83f700da16342c5866f019617642ce80ef0d1e473c20a40458136003428781df03ce14042888b27008a2e545c68b0b038a2e7c041854d03462e2401583cf100a203c403901f10221db43a583db07e20fec2cc859d02422e2c1f68b4b16f62ca402380eb04ce1d1c879823302b21a34348868f0f1605d2090cb9f172a2e242a6802b079e201440880830136077c0f381c507e20fec2ce85990a6e0fdc287850d0822056c568854d00560f3c40283d502421d1a0adc451092104860ad854d00560f3c405884b10f62c2c28785010a1a2e4485d8b83024206ac33686448357126441f883b0ede21840d5851909c90fc61ed854d00560f3c405887b100a1d24585850f0a02143425a84b9172242ec5c1861f259a1a34347879d0b320fc4431883d081e125424c804f07b1103e285850f0a222bfc26e898687b7143c288856f0ada2dec1f68b8a834714342388b91096a2b12022c48916ea2c9c00684750d8e153c015804503463294657861d079e20143ce850f0a2215bc2b68bf307da323a0d1c02b001a153c23a850f0a0214440418819163e330c3f688b518a2201440788070e92407c408876d0e960fec1fc80eb09722c640d18c9307da2fdc2b78047221e08c42c6858b0cde17640aa868f0975068e2b68049081e068c1ed4819805608ac40c83ce8fdb00342a784750a16143c5a48b4b079e324c403874b09622fb43458bf725aa0984616404596ea2c9c363802b001a153c23a85331116329466180830b3216741e78805101621ec0228b491696324c3f6805117da2fda3f6c4751696324c3a48ca50106330c29b85330e8e0f6c435815b07e220da022c475008a03b461641a38b1a1a343478c430fd90116628802b0a9e0f3c407876d01d6201c3a58b1f0a02028c0d18bcb04e62f741b6868d0d1e01148774c518a9e010c072836d163309cc5e540eb805606ac07580a291172c9c58c8caf16ea1b1c006853711151e2e3c5886697db1c0c285850f0e2212c460386a0911700ac4454b1996ea2c9c363802b001a153c1e78805105a1c0c285850f0e222c8458c8c5109620c343504bdd8a9e09cc2c648378a16143403486450d1a1a44575926d02ee102c3c2883709352c6629b8b2716ea1b1c015800d1117153c5ee83ce8d8f142c2878c75115a1b1a3aac50f0a2215bc2b68bed07da31c2363cc8b08ea31f430e800d0a9a2c642808bbb0d8e14cc322888b0e961634366c26d18411b1e25a861d0a9a08ac40f875510f620c43cc863f08aa11642b4856b0ada1b1c366815b230d312659081250e9d12ee25d84b921dd301e01a8c0184fa2f8602c807697a7143c2888c0107da32825bacb7508ea32e25bacb27001a33345ba8489190215345f04b998a1614441b6858b01c617cc2264b858a16143c2584b75805612246404885910a1812593c00d09162e545938b8c96e309b45c04b2781062ddc0148b250f521dac05481b317092c962a89060964312d45ba400d801a2c0e285850f0cba12c2580c50d0a2242ca426c0510ae20f62419c61d10664122424c105089100360068c85109212046638471197a143428890b3195612d4426474d8e2a1c0c285851108921d34223484d8a1a2b12424c00d190a12046638b7103be079c2448b99038a1fbe0d7896c8e9f20c43a7400d801a00c45e9419f8d4212c2006ccd5001a067c09d8451078a1fbc248484584061c9c8a791110d291fbe285861d0ab20f3c405887b101e1e0c28690490c8e12f60cc8b24833f3354006861d033e15641e7880b10f62e6432384bd090a331a25ec4b50da22c9c655400d833e33542ac83cf101621ec4028115101e2c8428785010a1a32f485d8c49001a11d45cc400d8c3e1e0c2ac884d0236191c32281f703020f5c17c82f709be12f41c88155108a21243f087ef0ede4a1c00691da833f33542ac83cf101621ec4078783100a0454590850f0a1a301c65e90bb1892187c2378cc708ea2e64426811b0c8a07dc0cf82f7160213843234b018a16143c280850d0a222c0c580815f0fda031441d875c99a3055c10187212286453a603cc0719a933161aa903c980f15645f0c3cf0c3a2f764058b6790f61d7e285850f0ebd2d7602d90c087eb165425a83f49697143c28885da8ea31d444054b2f8ac2452a595c50d0a2202642d98406964f18946684b258d8613fa3afc75f0961032624186ea818b0314064874692df142c28788ad8d1612c2455c50f0a1a42ea419d12b0c8d1efe0a581c68f770cf419f879585fe08f42a3477d819647ea3abd0bb09211bee37d851e8e9b183c0f881df0ac24b3c8a5810a8dbb1b741dc46fb910a181a36ed1750ff919ce1f383e5001e14ec1e8466b96ce0fb45ae46258a1a14441ffc5a707fd176e02d83e6897f1afc0ca838887af189435582f886eb01948ca415da51625ba091d22f0b15031e13c925880a7075c8c9403d9a52014c0638037007a33dc08e861d003a00440918d1f080a12cc22c88350f060572091c037007a33dc00e812282bb41240d7877c818f014c69480c702ba0dd42ad861d006e0074008914d261a1e843d487a5035e2044416876b10ea) (q (ReplayFast.packedGroup 6 0xa410e4b95805a08725c6c027260d2e2e01583ce9707152c90c4b8187424b2a5bec2e324b51476281851c96f71c9c2e24ad182ca2b42423c687108d2dde133910e966f00c459b446b8cfe11aa5bac39125212dc60fe91e0869b0d34337903e90071cbc4014b6981aa4b0a5b3c1d703c604425aed29704d209dc6924b45841a0f02593c4f3164d2d0e3378326966b023c04582ca964f116c58fc18b09a52c7638787090c72444a58cc06307cd2c4600b816325752c2e2b983e895ff017c0f94ad184760cfa544c27504f642924c3c35b06c6092a4b7c11b0a3122e6061825904aa2ce2450c51101aa07ca445c20102e921262bd90a6908f11cc940483789ba453a3f6c61505061784128479f8bce151a3ccc72f11711d8e04b84c508091d8638087090dd11d56109844502211c460fd91e6818b0304062876501491b36393927c8d8f448c16f885b1002423a335c02d106518fe6578b2b182d186630f82f68b33047482b458d905a115a28cc02d2082087223fc50b0a2221221edc47f090e2eec2a8851907b600b410e87a90f0200b42398c7d023a319409f81b1090632022bfcc9510e1146623f84870d9a2eea23fc1ab08e611fc1ed802f0a3230b42a783cd100e1d2c1ea850b0a2209dc2c58c5d0be6111c659451988fe11cc3cf8c5888ff122c1e3811d09160f1c017854f079a203c3d58783027e120c5d28bcf03622eda115c4b5262608aa236c85907db431445041ed902a1ea20d5c1ed0a1e14440d541ed8afe1b1c1f68bd30c3a07b431f802304e6154423f43ed87b611b42bf86c703da18fc01182730aa205c42c683ed043a05b43d08115105a14622c6c1ed0c7e05c418785988aff15fc2398bd28aff143c28690bb07da07b431f827318261e9c43d861f0aa21d7a28cc62705ee115c5448677227111b608e811b08da1b1c31b83ec83db2d2c6338b4b177e1464648850b0a2207b4424858c8a332d2c5df8b4b184617fc1ea855104da4bdc10d41ed83da150c2a8804508da139601692fe88db143c2868117023a11b4363447f843a2d9c3d341ed96ba2efc0f683ed0afe1664138855111561b1c5ae83d508fe302c2728c710a3216345808c8f0b42121c5e9861d25f114665ae84e518e207b41f6857f0b3209c42a888ab0d8e00a410e87a710f6121c5e9869108ed13960f683ed0afe166413884e488ff07b41f68b5d17de016423f8045078e163401a812b011e006a23fcb5d1656323c0f683ed0afe16641388551005a08743d4880d08fe0f34638447f83da0fb445586c70afe16645ae847f090e18745e9447f84e21544016821d0f4e21ec3d083d50f3a163c2ca8c9d0ac2151c3168c7717a507b65ae8bef00b21c540f881ed0e220bbc28c833d049e0944165861917a611fc09d831488ff2efc2a8825307aa01141e3858d08fe1b1c3138b2b191e086c3d0879d0b2a0a8464e46198c760c5a28ccb5d17de14645df866b17de09f402c850f0a1a15440168c2304da08743d081150f32186431386c708da004c03b466b97de301c1e3457f96ba1d8a1f6c50f0a221d821eac56d0ade159c0cf857f0eaa19ac5f783ed0c7e0f5424483c687db00dc60043d58ada15bc3f68bd30afe1d541f6856b0ad214b429a850100420f5483587a10f4e20b443d883708e21b1a41bc11d08ae1164322864702ae1a3c3549186903306c436a88328fdb15fc24387548aff067c2b6856f0afe2f4c3cfc69d17091e6618f832b1882046c17b457f8f3200bc2bf83d487db143c2888b1d07da2c422bfc52d0a6a15fa3ccc56d0ade14b429a83c707aa122c0188bd30aff44bc1e6857f238d1e2e968821c8ec72fbc13e805922a91d8662083ed17c51b1e287851117ee0fb4649419f8e06142c28787111606067a335c50f0a220f9231fc50f0a222d0c1f68b348b33143c2888c5707da2f9a2c6c50f0a2219aa28cc27d22150f56287851107a91396018855116890f6e24583c7801a2ddc28c804516ae0f1c5cd800d0b322e245bb8031173e13942a883cb0a1a2fd45c6855107b620142c6879c8b331d345cf84e5001a2ddc2a883db171e16643cf874b170216762a8826d16d11666286804516ae0f1c5cd8bf5171a16362d082a116f90f1e5bb85990b1a2e7c272800d07b615443cc880d078e2e3c3a6876117110f1e2cc83db173e139442e88750bee16ec1e386d1171212045ca45998b2a165c5c68b2b16f916365bb800d0a3314642438b888a33154401883cb101e1eac5b8821c878f0f1c3cc44e58a1e143430e861f172242ec5c144bb83e2077c08944b990d21d2483f44958da218fa23bc61d0c89114e0239036808b011431280451656104604d82a681d700a44234045808a1214075440f881621321f8c81120490f562b7856d03572e8c1f68bbe83470824397815ba2ae0ee20acd233079503ae0228b8d01d605640ad8b89005600342a783cb100e1d2c405887b101e1db404183db0a161434288848308de2e7c5c8861d12de161c31f85f30d86113427f80e30332028a0adc74d02b32e3c090c40b0a222b02075cb8d008a00345c580eb02422e240ac8b9b0ac2143c28892f507cd0566288850f07da2dec5a58b29008e099c00f84771722020c1ed854b0b2a05643d0821d16ed05663a384530f3904860068b8b0056153c288850f07da2dec1ed83cf100e1d2c0908b4b1652) (ReplayFast.packedGroup 6 0x44c068935aa6af27ec16c8a4894eb2af44b3839114e9339e67384a1088242469a385ad0549250e4a1896889431c3c2589357015e42442f380d526ba128498b8429094e116c20244a1a6ba42442f59357015e02dc2588717020e4ab4250847308be116c23a88a1032e4d7e152837b06354ab666792ad05054d7684884b107be4d6e141828906b24cb2848d357016a12c4673870f088e0a0c98b9359094e117c950909126874d0c549535980ca2c2a9a5c70f26954d5e2588ce70e1e043c15385ad268e035420e93570216076458e84a708e215929abc10f0e1e035420e810b03b24d2e990879e9c2f194470b506795a2419a673cce726954d562ef85e10a8e1ab418291b4a6a7151c18391b4a6a34d3c258531783b24c5a9a7c70f2642444a673c0af016a184422284b119ce40649a44ce78c2217842f18ce6a69b07dc4b2534b821e11149a5810b03b217842f18ce7269146ee49b91bb12c14d26258870f26914d2e25885e10bc61c3c0f4805f26934c8458e84a708e215948895347a67e17c29a2d1e715994d0e56482d914394cfe2ba82829287250c16c898e93134cfc4c453418a7a17c299fc2d9127d4cc626b933095d7137c575533d8e121c3c31c846500354cee384870125e21bb2996c7170e121c54380932ca6732c146558abaa66f16ac201533581aa111a999cb05156e0b6451b533189fe1242997c08d011607ca02fc05f07d14cb68848250a44f075c913532b85f6440c947c1e1067944ae89584b0963b4a3c25846ad890611bc58e46778cee1ab298ac1d9262920de32786388d5b140c3568836a65313740c09044a15313848548a68a64f137c55153258d561aa4539921f15654c8e28492c0a6431174253531f8606324298ec38d1941119e2338638a637081c21a8520a63313c484c51e18cc6478290fc303243d059619e833b02ca093298bc1e902254c560f4811083db49540f692d6a627062417d8386a6230fa4667530f804641d492a479f8bd61e7a986c303070d4c1e0af87faa5ff22640af863b24f94be6384870f08ba194c31c446188c2133a97bc2ff067518de31b8546a5eb0d7c1de524185fe0cf224cc03300ed057e33b815f0e121c3c41d87e10932490422882ef0c712d76336869484eb2d7413a9296a5cb4a0430852d9840605548a152d582ae40523cbc7e90f2d0dce3558372a45348a495b47ed822603443f652d186a632aa95dd2bb09614b2e13682551a694b0e08e851899cf339c60b8282a57f11c425352ad8e1e339c1288061094d4676956919ca577116c667519d9daa09547855145a33a4512956c26d04c239fa948c27904be09ac741528b80b201d265ec36319794a062f18448a4c71c9c2905143a286146a92dc2fb20a949660b48340a46711bc26b40a782aa1e1c44c817904f2029a917d1cb24d5445e88b851e935705540ab89aaa43308d414050a9a152453a8fdc2fb063547ae3ba80f6996706346598386a0db41b40bc51e789c20e4c65051e189fa1bb262fc20318bd476e11a91cf86b20a028e6cec104d635b28bbc2fb22ee440a6c0cd8104f209b4690517783c20d025a1c1551685360676a826b1b01200e39791771005471e39391c184064a628d5c72b0a4131de3928c76a35304ec177831aa32b10cc655519386be32528c3c56d23f101b6024806d189d45d6093816aa2af19bc1a7869498bf1cac62f8520a2ab19942b251518e46405289cc72f239944be09981f2a07740ec0bc512b88ea129a1f6c3ed043944460119255009241d2887c17920761a4a87fc78902f143ae0b4833ea18f00c410e4cd399a61e82862c01700e9430626a88fea1674b943d250a583f60e4c4514d1d82163474087508b90861fe2835c0290006335e3b3821c839f41441fd417b8e121c0466b417782f6073c0bb506182fe1aac68a505b87d2036c16350579a7601942f78b0aa0832a4c81fc353159540f6258846f094d09de0c6901084bb09dc12e8e82a06f1ca480ac201238135e61b184b09ae700dc03a4d7180ae129a6b7c35904a134ee032824c9a73343c1308d2499f3018467c4cc38e5208046614d2980c612941f54c9d93da32744e44d1d8426111a68ac66f02aa43ba688c05900ae0d02681c727040614823dcc155239908c63dc823099fb17bc2254cf98662093a66accf90bf6335267ccee70bfe3b5a673c41d00ca0fa266ac5f91da931460088c50998f01241b64cc3a50e4afc1da4cbd8e021c3c32d86a09977008468d4cb3825e07ca657d1430a4132ae1048c9c994b07a40854ca1a246424c4014c9d8e5e460c401406da1fe01b264ac21107851ab635691528157106481940a78cde1a52001c0ab0006029a649c30d038532460c48386991f0e1c0979010990b10742234c778c021a5444c887e98cf034c1634c5f90aa22043004c5d858217c262bc0d30416044a624c0831891314600a80749887075c0f1810a9883082c0e14c238832428260bc05b07d1048e09183ca982704fc00580a89817082c0854c01912e1a4a5fbc53f0a760cac8aa8bf3802e0c2a5f7c1e320292fb62ab8cba8f5f189c3d74be7a1da4ab25f1c70924c52f7610191508ef30b6c3bc4bd38aaa416a5dfc54d18ed2ede0148c98892b154c24a4ba58a96317a063c54b018d1f0e2ec87c294d307f45344ba38e5a46a25cdc205235520de0fe88369733))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c8f389328c33294416b8a0082a349f448285e308ca175438788eb02a2240446f891f119223dc48d820106a62304882817f0d56142406588a306b24ab20a8c8eb24fa24142f1846504061c9c2f9825312324ccc47788c311b60bb447e88f1212a13841d087cb019605fc355884f208a045436d87e723d6054430c8b7491df0d4c9c648eba4fa119497588ef271e2404475891f11920e4c5a2538f91f624649c6d1e7118d4bae1ac938ea4fb4bac9c6503b82ae40ec93e53b1802a31449ad53af8e2e1c2438a870106b24dc49c99109239d4eb60a581caa73314fc9cb50c1a35e425638e9094914b47643f388a5256e136426f90c0a6672304461839111e147ae3ef87e7250e0abc8ec51cb89ee1bb25a2c155069e472a4ffc651063523664ff88d892871c2438086510dda1c3c18189430c712b469999399168a47ac9cc8b45041e2b428f5c60927112b4605880b915a144169c289011236247c47588f704021424337838f25821fdc6594b4588ca47ac3809399168a441448953858e524e129d5c0c1017e28ba525ca4b05ae27f29d4c03301754c9e9938aaaa74f0a241988282a74b23fc0c088c291830e3c1c988c0a747005c47644c1898249f29d0c65109f61e7c2255333a6664e643808b4512414cce9cc84650e022d143e351cb9986472c81b4ad195a20d6438b8715054a4d940c493330036441c141933f226d4e7e384870109ee12829cec359239e08f42a382ff27294e6e10081f711854e662328be517d24d6a9cbc5a30ba547ae38092f523d54e2e1039262a3d724142f19397144a4e64103938b0e4e026c29088550eea47ac0348288a3d7081c07b91eb018202fc1a98a12944b10d451282d7153d4e669c5939706b24e648e08a48a7330b5c8e089faa3d7081c8f5539788ca241a9cac653062d47ae393852124da21540e991ea920b241438092f4a727168c917c5d10a8d2b463878ad1149b0a2414080592659241649089048db3223c36c49ff949a0b8c4ff51c18e4e48bc8e05391a232006a89bc7170e2a4ce489b8250a5170a04019928aa7174e3438092f525d5385e3848e170b9e05ec8894a4da71629329bed37d05494e3e384870f251f0bec9478386a71b119448b490588ca1f1a476c03300e9236647288d911d923be4778353069e2392477c905068e23ba9c5c2db13ed4e2627c922ca5d7288c16b8a9a90371c5c38487150e021c3c15286eb0ca21e7c2d6881a93ff0b5c4ff48d985b22362510c3df00cd24869758a20923b247449082e3271924769c5891ca20b2a5c51dc2d7143d248655a82d71469238e49088e315760b5c51d48e391c64412490d38912414e3616d8a14a717237c16c8900a713238c482537d811e02ea9aac5ff16f52f960078be49443288416b8a98a69f05040e14307860e4042232d37d269e1194038806f255e11149a893550eaa1ab4889830525414d56957844526a24d529c3c08325c54e0e06582bca6a317343084a73855602bc08180fd14e54d3e232937d270601bc03885cd0c12178c585934f262a4d429a7c5cd0bc62c2c057934f09614e1638e8ab8a70711949be82ab27030414308534fa0324d3a3d8c0510f614dde038806f0e120a8c13b907d26f60e1a9bac2130e2e1c54380810501fa4ddc29591b50dce4dd2881c2a316ce4dec881522989c248a29bfc2fb0fb1324e0c48c93070d4df6380919326854dee14d830120214de62af85d2a6ef168c38b8715020603f42e9855f236a4dd6093911906354dc632882ff062d446638b8715025e44ba13bc7170e2a4d949a391188323064413b4c8f8536323a9b6c21301aa110408853598e5a0ed29abc33d04fa0d029a3c09526c946868d082bca55b48dc3fb52998be215d4140529582664042539ca73202132ce39483b494e71c5c3848715054a32cc9b2496592ca29cc1c88ab8a49713745514a87950e254c4c24a87a3ce26261c68a86929f492c57e49438dce11ec18d47ed8e121c0427884a18cc61bb2232c701219e12842d18465021e18243f68441268d1fb625884a108ca043c3048431194a168c9a382890506035420e822326ba4d2c2e8834306b2250a232c4a10e02253c98b84650bc61734144828326b24d4410983590fd9119625087090542253c9138389262e168c38b934711420a0c10984b1131217ac2d185d126960f7c3cf932d26a611948da49898ba614fc2af828305121c3c9ad8359002e0194185912b0635253e25080b70b461c5c38487150e0210c430480ff020e4d1c2f58441083a0a2414184b10686088c956847308de04c437691b50476250e4a18a9713122b6c1c9936d2529250e4a1872b26e247049ab49438406250c4a7936925314dce0aa8322a6e32b844ba91e71535254e1c78952a6df3e9c2fc8fa494d7407c5bb494f949a29ac4a791e714cd4db616c8cab146e330c4fe536b81aa10a24a1c94315754da63938729156920de068806688cb1c243878465106d4d9e384838726c9031e2b680c6a0ef008c83b5075804641d410c533980c24cb2999c709054a4a349b24943a666250c8f38b08a52b4ce49b3820325294d9e55a8cc314cd4a56655872725322932568cad125294d962d6829ea6c7228422350918e121c04848817b0dd64d86328879ea6bb082c05b810aa68315cc1f24ca583b23292673c53b26811286250821319ce) (ReplayFast.packedGroup 6 0x90488f8a251b0228be5498ac714f632841c6815c944b26fc49489b5071a2892460c5d109b2198c539891b06b60d0c2558a2f03462a4a3c7c5d10542489c87d80af016a1c2438086630dda13643f68465273e168c906809b0bde17ac51988c112360d6c1a184ab0a8e4d0c54981a315a629544a8815f0f1d29e67ac8bdf1d3d23062f588c107be12c2539c70f207929c62b9905714e1284e4cd89bf05b2275a503cd471d323db45098a07261d29c663385f094cf1c2438086eb02f62936328911292d70e344b54a4b938e24b41c689b88df71cac37d4a3b95321e6456b4a3986a22a4a519c5e721364daa509ca131a6128be54b8ad714aa2b4c8769307127928964df89d713a246544ea4a1b89ee14aa509ca1304ce09cc73f4a139daa09647854a0d805e42fa503c049008e3bca500c02d1a0127f62ab821c93ef15547614993804a22d48e291e482b7385c0ad88a51326056c53947bd81121ef24b0c20112c1264e0ad9090931b07f48e4496b82fe2f224b1d2bf09612586101934c92a325c43888a7c927f156c0d7866a927b1cb41dc48ff8aba485a0adc15b11fe0a8c2f682970bca17bc0698d1d00e201bc46043258cde0c9247fc15b0bda02d447f46058e5a181247fc0af0542319c11b88c082b7173c0ad44658e121c048f0415b927a056a1bcc7e706f1056e23280b7275e0a8c2e8820b02b61c2447f806f265a0a04649934724e5119649e85d102b61c048c9846511fe01a44a88447275e2a4c49f8a4c92b7460c847495182b6174447f810505460424038806f00d2119421887012326168c2da87090baa11042f8929926ee41f41a1814f191e2a4c4a8898315f2440445749518e5208048df48ff8b464cfc2f8844126b60a0c030823b11fe12c20adc7090e02056c1b1865904ef0c7424286ec82b7056c38091931525056e2e884650b46254413b815b275e29320adc15b158d255e2198ac082b72b2c331815a927f0d0c2e88957211e1fec3c3893e92af08044ab872d07721fec56587870fc229543cf8155168619448d4817292af2c14533936902aa46fa13bc06f04264dd41519315220609da4a8c70f26b60a0c9139317267e08ec03291370a8e084c99084b0927f294c0aa927e82b70d0c10087090e02056c26c86ec82b71ca40ad493d8e021c3c1b1890492671cac8b74885910a146a48fc83b0f1d180e396860292371c0438789058cb21a82480c6f506ed1eee1ac87ba91ff15d499685f100ca4d2a47ec1d903d2043247bc297015e0a9a478c8f1071e0e4c4ab48f1951a0e344c6445f88be12c2477c29524c923ae14a83032229239604d82a291bf446418548db86160c6a464c2950549230e2f688a50ca24e4a460c7090e1e006c9c98651060a0c6c0968638914b1c2438086eb02f6194487648a396e241e48ec47b18ae21ec2412c0af016a43b48da830526791f2e3e5838f0726256a3e5c993071a2a423cbcce7272d1d6e21886108db71c5c38a85ad053e4d1c04981f28c3313c4374415182a2241436d85cd15a211948898709263e186236dcad1055505465688151120a173c155461985464ec49b241518e024bd40a8861912be0b5c49d461988ca0544463441589d613520a8cad1120a054493e84150c321b6c412871d03ee178c2ef85d5055618243ad939d0f2e0e8405f8a9f0a1229bc8308a488f2f0aac304875b03ee178c5018a1313ee1f2c1ce817f0a1203040aa8796904b07dc1a982d70726228c3fb87e70c321f2e15582a30c120a2c3ad91d914091b6e55582d7145918662e682aa882b49f40a8890515a2119420a843126a2186438e86db0f96178c38482ab054616d414590330eb623c49a388a48f971194568890524fa105421893510c321b6c0fb835311461fdc3f382a30516476447a8905082a10c49a881510eb717842ef87090e02151c181838703ae1ab429546db8e3a07dc2f185e10bbe1c242ea933307264bac46d88fd11ca151c1d080cb0a12487c9d288ff0d52345230cc465123110564828ad108ca246420a85e305560a8c3048fa51bba3ad4819802901d64e1c7cd4415872623ea0a8c70125ea054215ec051046505460a882bd0f9624142f1927d15a21b6c3878aa503fe4eac1cd835305ae24fc5038a2f072605fc355850911461ffc3fb81d502aa27f41ac9236857b080c93e87270a062b4448281510db6178c2f085df0be6175446084150c3202fc4618343069e1d6c8e78a25044623249318951109e4b0485588250cda0af48dd896305160f4c82a82a7199e173431b48c9817e425442790ab057a0a2c151475b92921d6c84a48c3920a17cc10186190bc617842ef85d50e1e230c1ac8a25051201a4936814f2482151c2e690652691230e1d087270a06230c4a8894912c21aac33791532635230e84a884f0eb647ac538843523811d6e8d78a408c3324dc8608a02882b140c2f185e10bbe17543878aaf14f225ac50d80c1086a4c6c1ce817f17ba213c55890ab104a1d6c20a814f02aa0f4c30c84a706b241548758637044617348d048c186a60b5c46191e7126a24f41c788c0918725145068a33071a230621a92d08db7178c2f085df0e124bac15585cd149a0d0c36d93851496151c337921f06060e1c0be87cb073e1c242ea81ff02aa28ec50a8ab3155a4c942828b168f972ae416b8a388db728948e086191492)) (q (ReplayFast.packedGroup 6 0xb6446550eb93320b6c46650c386ea0b342f79340a183006c892805905993bf612a82691df90ede10283b6a16b3f6c7fd84b51fed1f2628483a10bba1f2415d477391321dca848d29301f141f6387833ea0f3081407b917f0769017e2a1805ea0eb0c7418a862d0615162679b85891d1d41960ed81e3016e31049a781472541418627e86f0a0af1c2437e860ea08b402c7a14f138cb21bc24adc20912b53c3638486fd0c250f6e1ed800c9e171ce430a425984b2011c5ffcbff043124be2ca92dc9247248c49782d9124d24961c789249e0706bc0d98e209deb15842e94eef81324b24946801a9323249c4e68391136525961c7899091e323c44b248c18582281a43fc8c110fd317656d8a97072625c2335c55b0cd516b62d68c5c94371cd450d49f78b6a27da741c727270939fe0ff939a9c2f1c949b44d8f8e6e4bd26b8c68124812d0e1a78b42962319fc5884d598aae2e6269dc6b9263d308e34390ea955f15ec69d446b8b56308a0b1c16308d5031603f80c482bf016c6b8415b82b6057a12bcef704ae3a7a526c57520ad229620e8b0a90371b9c18e415f8cc6057a2c4c25b1dd90aa6557835506a22aa213bc2130a55057e384870104ed056e0ad815f0cc229320bdc013002e01da0afc7090e021bac2e7815b8e121c042c486eb061e19640bd920d02be056c387926f06ce344403b881b016a45dc4529365055134e608282aa9a6b34d44954d37954e2a0c1c689809a6b26dc1c689c0961f46745874d3191d643b255cc05b161528be74c8bdf1ea5289614b82a28b13198c9cf815b0b12483450983430e121c0437684d9241a11922c4c0d30e121c043768ab9144a084c2c44a258bde1fac38487010dda13640ad8ab906864bc48cf82a308ca0b0414a8a25145e4672695c561259d10862b98421182d281e02c8a069a2b43545034cf1835e04fc00580a2998f1564017912d0c912b465688f48990b34c44eb4ab982be1c04081810514362ae2587ce991eda096c77a4ad19d22096c7774ab982be056c019807700b248341a187090e02198c15086ed227a13642328a1394262a4c540c2d11439119654981a3158d057e0af84650556292e304810e88cb4e7c232491b81a6042a47ec38d150117f668a8ad104e6096478644658e121c042fe8464910b45dc14f478f840622122fec15f0e121c0438786630dda17f448d810f194a321481e45fd8cc6056c2fe878f06b6331c99d85ef146a20923c7c7090e02198c37685d10b4648340af815b0f1e15cc82b8c85212e23f251ac5750495250e14a83888c07180c49e48c191820b4416f8a3491fb23f42f848858e562212412cab9104917f60af85fd055522be0878c43194a4d8a2fec5fd123617440af810f194a3214525844690ff21fc4e348879a5624f22fec15f0bfa0aaa302c6050e5a080458788868bfb056c2e88343241a057c38b87150e1e043c6218ca50862111c64288a10bde17ac0fa820b149619641ad85fd1286430a2fec7090e02196437684d90b6a175445784f1095617f2525d34b096123f647e870f0bd60d9c1a082ff0a8d22be4578a4b1266068c4e44c5d8aea317266fccf104ca337a699cd4f04e63a82698c9e313bb10cc4ee449782ae125a556caad1e263b9c12c8d8e955b2ab4693825b1a6d2ab61398aac9a5f080c8a14603a2e6180a696c0d3021932766959180915f22bc64e495792ae2b22695d1730c0934968e28bae915f22bc499892c915f24cc45789c69a2b34cc691825b1b11343e6d48e05035e3a72663c15f021d323e6dc82591b85317e10883be97bb337c12d8cf0962f36e41338da695a33b841338e8095734a449658d38956b09041b34a7394e60d9a559c5591dd12ac61359074955f279c1a989c0955b3a141338ee6952302248b8481b8aea0a94160881a951b0c74539c32b063529c62ad8f80947728ec4f68d251a1e099468b49ed93da09c412b8d3493db27b46ac4a3b947609ec131826f1d0528ee50a8e7704ce3aaa50ac27304b23bf2503c575049927b612d8d2c938b009485f49c3a16a156c2ae8f5c937717440bd49a58bee353a412c9a51a9a209468949a5934a456c73a49a584e6096477b49979a9a09c4689496b9d2a331c749482584e6096c69547ed8c3a191a33bc6771ac2346412d8d2e8cef19dc75d82671cf119de12c82731e05057e0af87090e02119633186ea82bf173c3848701273e119421880ff020e111c20e85d1016a02bc05b815f0cee4d843764677a41a056c33b478f88de1e3a33bc9610fda1b9c26c85ef0bd616d42ea882512360d6c4c38343090a12ac18d93910f3e019c4a1814f0bfa4a4433b88c10a36214c3c3927e91832ad416a8a148cef0b7c1689139146917f646089c9138e26cc4e189c5124e269462f85fd073a19da460c87f1942230416c8923071a265a460c9bb071a24ba43fc9ed05b2267a0afc5eb0e121c0425085d10b6a483438b87150baa1c3c26c86e71182246c1ad83430956258451d8933152e2b4c52a90c30c0a057c43f48c1a41a1b9c0ad8825890a11bc18e878f86ce333c2584465a73e168c0ad920d0136038c38b87090e2a1c04913866308ca1bb426c82a121f61e3c53888250be244249a18a0715262b1c53d872f12d60572412c5d102b6168c1508a71244e43ec26c84650cc64c5c90680d318ce044c0fa88c1104a) (ReplayFast.packedGroup 6 0x2cf6287920294d3480418549bb8a7e174a3e0c2e3086e327233ac9bb1a6119c63f384e10d5605fc8ec839125824adc8348a690ce219d43e04b2d8aba2e2a572c11d09ca14c4984412d806a04b255dc7250ff61ff444c888122061a52559c0c3165a097c5d54a098e46060426f8bc894071a044fac2ff068125261c6918502fe497a4a2c741077924d635c930c913f0844574488d8e823252409c54f06d91f4651a861482ef05dc10092248ecf169c202434585a20d12366d17503e5170e01487ae88f71c1c25344118a9e2aca050c02904421d9c05043ad82b2000a190c35115750bde29d83ea851b0ea439f85e50e3108be1d38161225e08b633e833c8453483c0e14219a226183a0e0c229062230ec60f81c10d9a302410c8c87074a1c5c38283a91906183c2fc8a0906d6318a114c1c1043210420e0cbb9183e07045b1822907520e949648c730432321c2ca889f044d08a660f80c304aa2ee2113c557193635620e0c219190e0ea41d292c918e6165404d8c6317720a3c1138c1f0186095410c8c870aae086c3d28875074a0e8c5f685c305b21b5c63f81c112be0e445374227983e030c5dc825518c60864643855704361e9443a83a9074a4b2463985950fa2170a10ccc63183e0e941d4822d0d9a16a4150829f16c608bc5dc80290d9a030c12a82190f421ea43d587810ed60a3461d8227064206cc63f8115062611ec6448c7b0ab6187c092822905ed0c865dc802907520e9436692c918e6020c05080e301da314459e42f18ade162a113c3a9074a1b349648c730106030c0ee83a707462e1c78081ad023602843a382d7044e2522146c3a5074e4bbc1868c7b171a2e1a117c3a50752307c11686cd0b520a7c00c82a116c60e9c83a8c1f01862ee412a802904321ea43b583a507521b349648c730106029460f83a507521b342d4829f002a038c076915d167908b660f80c3177209546318223074a0ea41d1828d18124b242d482a118e60a7c5b18083002a00a4117822d18a60eb450189990432204c5fe827e845f00a40618255074a07741d483a3170e3c040d68219126e24d41c78813128a0b8c2e78940845b2d8c0148c1f018609541868c3b05e2086411787a10012407c11642f196c600a460f80c304aa08643d0901f022a0bc419083130c3e3222178c0c304aa00a410c82f104b22cf440980e318a1204e3d287cd0f521dac172838d01410c8606182f9001240ac641428d983e030c5dc8255074a0e9c1d4828b0546026c188828f18760dac4fa832118a60c4c644855b0c3e086c3d087b7022a223414646cd81860abc60442098ff6226441d878706a608248758727254a055c5ae86cd211e49fc2a6804920510d161a282251dd91d367818d950362371a000c001179d114e3099008808b02043a340018a1614445b68813001a011464b8b4b169a06ac2a88c310a1614440008453087210dc5724045986200345b6804517be32045808ca70a1614445978cc90e9a204e2238cb68e9b204c64c4001808a2f7c6408b01194e0f542c5886910e21d243d5821d24aa00045a68b4b192e21ac205874d196d2db60228bdf190200ec9654045986232e464080450ab6121c666404596da011462284e518d532e65b680290aba08743d4880d17151e2e2ad878b0fd9311608e811b188930c6006826d1861311662288ab19714b2e38a87032326183a669c11d0a5b187422c42918ac24bb2118c08119a614bc29682310521334e10e8cd30f4214cc3db829099a7334c10e52bf8e82183a875d0eb2126456a277c18b041e13bc0e34843908620e2956c3a90bda1c6294cc20b016e072287bd1130c29064e83290f6831f064c0c751e58066479290bd217085906560ca86bf070d4a4e2af860ca52327bc4d6834f221d48762af921c831f063c00d44d783c6108c26b4fc784163f1a93ed2cf021d485e0f484a68d771aec93e51b9832a46e235dc4a9242d1ade35b86bb0a8d4a362f187b4a4fb140c563526d8ab61b543f6526381aa10b2920c097080948de06a90f6a45f00ec04880baa43f16942d384cea43b169c2a352178a0e2b0a8f5c10311414796048801aa3c309c45ca412d825a006a8e4c74925ad0bde31382f6a38b1cdc1de43fb8b2a0fea3ebc55d0fad205e40b87ab24a947068d5921d093546fe395851ea3771b4c2a985bc900708244014435920e2b1c21a8ac0a36f0e9c33e8718a353171c8db4cc583fe01ac66251a181324bea8cfc065233d401e8038250a33f15ec1f4519d8ab64b4a577c0db049d18ce26f8aee8c5f18cc3178718a32b19fc38c8633094d464e2b083d081af4bf481980d7059518ae483806b139d18a631586290e31460e13e80788983081439484c10771460684d86bd0b660e228b2c141028e4492839c0cb22c9232e8bd873f088a41cc46550298ff61ffc41d8857254a4c6c627902910d545fe2e78610a2ef19ec33c8546a11f0d4484751738dd645c62e4922ea2df0d8c144516d840a4a4c07d515b85c624f28a9c43f0bc6450e39f8614a11f01ac16e927f22da423a89cc73d192944de1b083bca233173c89a50eb8e5643aa88ac3fd085d441639886e8a2071be430350eb840e10e429049a186a6423a46ac09b051d232e06987548b13232c4d088d505ae272212bc58904ae09c41328e74924315dc38c47c792421f1a465d0eb05c6))) (q (q (ReplayFast.packedGroup 6 0x458c84590a4a0572abc215919ea003156c1388bc5177d060e0c183d88bbb17749c149218e1e1c0435048bb8ae6248203ed01f20561d1c156807c8ed3400436887690eda21ec43c86470a6e22ea98fc61f23392aee2c28aba8fbb046c30f87dca61f08945bd436b83ca0daa914c1fd245142a60fe90a8a60f08149874d958e464c1a50ac7231b2928261c98a088c331acc30c47d780621f5a4f6ca1513d94c4604793669567117498848b991722aca5b1c0dd16c52e1e2f28b86a08f00a482344118aba10428f0c55123c1456e102915a851b142c1464cf1804e33c2053c34b014d445e0fe9116a4531c849144a339466498a833c68120cd4c462a19310a06f0d4c81b4a1584de28520c2c185269d330e1a38cc2a63703543da530f85ae0ee295bc72b256d4c361b18316a613340c97dc34f15ce214a12cc02304b1482e57387fa878707641e1436586ca1cf2106c20d2415181e2c2860699bb08041a886dc97bb030497d4b17962e2f7466e47c1840a1f02983c38f076d49463809250a5f71ca48b6509583fa4252846c1f7211a2dd2847c7070dfe423c1c34ae78cde05543c387e1113205d45a1869302764a72219caf515ce10cc57c52eb812246b2969c6090c1618a2965cadb15d625c2890c55d0a9e3a7a6eec67b0af92f4e0128bd28e9b1d348904ca78bc63c2a453cddd1f4606bc71e4589914e1622572c1ad15c932066408ca7151d1b7639686dca56f081c21c8778a53f082c93952918e7244d245bd1a503c622da4adc72f12b549fe39c86a0a4f71c24376525f85ae41ca5e6c39b03022f3292ec67d067d496633783490d25489638386ec8c27056c309520382b630ea8f6c7330b9e47260ad860ea2331ccc88c4caf840632ba8a0cc630c1d14768a0851ca30b082c05b891aa2ff055c445437385160bbc1b9517585f60c52899c7412265457e1a990a4a2370e4488d46d98db22142871c2df0f311f062eb87c08c4f23fc79541258c4e0492863c447089e407606a842e979f00a45e7436b83ce1c6217cc55d218d0496092836b05f2407487151438052020c8f651378aae165494f8220a25f1c849944231805208c2896c0230aae326c10e50a98e4242a2888c15b22f91cf639e83bca207472440250eb8ab20db215ec4b5139509762b882bc84af097412b4c8f8cc61bc23c7c5d90f1d2c5e58b8273191d423e0eb83c2a0db0d7c87a5069841a0efa814c73d226d4016392858519893c1e3a092f49e0b0bec18b4f03852a0a8a780c391256d3bf60f081d9038d3bb62f184269d9b037c8024eab8a76150c10c4cb98cfa0cec89481648fcb080c84a87e5168531ce1ab894493d727ac4f14b0ba4ba429200ec01d00b601e403b849901a600d4585857b20260aac5468c6b8ca6285a547ca8f13c92c2e9228b0b0599307e37286e10e31285e2af8a74845b0d6c116499f9d76098473c401d803a01e2470ca1714220b4c47d487f99722342297c99f05ae271a00ecaaf00b601a40718c6b00ee126400e803710fe3aac1088eed0812035463981110862105c2978c1f0e4e238260fc9f30e5623861dd83571d9914be4708c83183e020c05287650eda20444078b8b0a5e0fe2776ceab241a016c24c83e90a761504909927a9d9b0d0c3dc89a69d573b344e749eb9256479c4f449a385f60d024ccc4430c21265624e849090ff016c03b803524de12646358aaf00d20f4c4ca8ecd10fe176c1f48eab0a76150c61189991426111439f90f6933327bc4e389ad0e52080433781551dda4a4243fd36d10fe27bc4e3844306a6080491b917f188a24b44f889eb07263aac81b8c2302aa26b24cad0d913c643644ca82d524262b5a4cac99521b2289a4cac05b00ee00d4937849918d62abc0348ecd133e268c4cc936d0e520d4c10085db1d56308c4ca866f02aa443c776c63b06393b3602d926f093231ac557825d1d56176c9b684b09d570d9c61882fb05e939f622291429b2b0e3c95b4c7381aa110c0884c6b9b2a31cc6354da789c207f48af4c7382122ba2635ce7d14252416398890484bb31ac12e8c7291c3369c12a88e09b4f370c1368da69cfb365422184ab0bb536566ca87391a62185273dc4c70921365644f8a129a63178c55c4ccd8b46169438c4cc982aa0d3c93f4cb993820b5c4ce4cb7a3ce22fa59dc53b16752a3e2f98c8105c6234253ad0ed0a8e16a416549658b4616a48be495994ea25944ac8393151d25961c689648cab491499b8654994f0b7c16e8914990323ec64089c0993b076c38082ca8cab40cc164464b8c9619542a34c998426044264bd24520653256805936e991344b43234c878e7243da641cc831cf609847604c8384da09547824c1f983e09b412a8f06983f3b341308e7c9207151460f48e184c236e2453c8a712062382640c2e1154d285e16e82d111b9240e16982d11205238647082dd142d31fe249845698f7153c2b7812298e731ac73b82611d5531ae1368efc98c717940a84c5b8556023c1524119833a046409f4c538dfe1c3c30a426984d223fa622c15720da4a9261dc0d3059930c63439258983f0a648314c098b5e130c2024bfda342459c20043b398b6105c1e8800f00220ecc1f44bcf8c3a46725e4c83508ad205e40b9188977310248c44b87846a0b3216cc34705b2221a5b6c17f072206da5b1c5e307be10b25a6c2732221) (ReplayFast.packedGroup 6 0x2a261d2830107b6006a534cf6f1d323dac6e58d59141b06bc4bbc9770f5127760c784d2938b07740f78110932f1adc2674977804e1e043b58c129177025494a48ab825e05aa26ac70d09a922467c381af1ba921762ad8b949053155c2ad8e7290131b443c544078a6e163c22c84b3080d201e95192c88ebf03cc0148cd70ebd1efe097804c8ebf00a496341cf8b2a073a38cd303008a1d9238ac6d70b811c0e1c0829e8de71acc0cb4539823a06bc013822b0ef604fa25ec08309790fee2a98595096a187442e8539103a20c41fd46cd84d623fa363cb2f0ac249f20b0c161027119ee6819093134118fe4eb88cf13aa498c4ee43c385f60f0a317c06100ba01322f3c1e3216240342f3842c8c53009c0d790488c4b153480d45fb92fa068a2c3c095009914b67518f7f04e63542200c403080216bc269421ba6360fa2031c5570435000600080628a23000445d450f80024ca2286c00125a5142e0008ccc8a03000460f44bb80021b3223fc00114d110ee00092ac845f000411743ef800246521edc001265d0f66000862e87ab000431443c98002401a1e3c001236d0b16000920084eb00049334131800204c2134c001245507ce000910683cf000416241ab800244220cfc0010de5049e000908882430004093404f80021c62026c00103e500361a18a8904ea265a004c5fb1899000600481e7000212141e3400988fe0484017800d21d2202443a800916561894026825b0242153c1348ba7009e2f5a026c0090c4a0fbc1348121005e0034874880910ea153c1ed804d19b218fc027c5f720b901360268121005e0034874880b10f61a445df861d033d0136004862516560484017800d21d2202443a847f009a013c0cfc0090c4a09a4090802f001a43a4403874b0a9e0f542c38a0d0bee187c60d404f8242153c0f380010b0a11bc606905d197d013600483ef024200bc00690e9101621ec4078783100a20b42a7819f00d2047430e90490a5a1fb484581f72322055c637400989761404006847f0f7e2c341348121005e003487488071052202c43d880510221d242a783d508fe06ac1ed840b17b60f6445580070012013c0268a0d0c8e0fdc1e48585225e10ea280c269024200bc00690e9100e1d2c40288110e920f5423f82710b3a096c0d5840b07b2001c004804f009a0fdc1e481f70302067c0348501162a48ea25dcbc3001a09a4090802f21d2201c3a583d50b3a309a23fc121005e11fc874800c88ff201c3a5847f04d2048400683d50a9e162c2ff8bac88ff23fc0904269970a2c0c345812103ce000425d848508de09a45c78b91173e11fc30e8b57005642fa134c121078a00bc2858a0d0c3a31644bb82691155142e09083c518c225dc1348bda89770d0c3458121033e01a40f380010a16143c242800d078e0f542a7802f079a201c3a590f30b0e0d841ad84bb152e080439682df07721ffc569815721fd12ee0cf806903ce1b1c39587b9148d048625d812108fe2d945de8b8903ce00042378c7d0a1a22443c08b8d18c914362868b03191619ec3af450d9606322c2a6800c88a741bc82f41f1a5c62c920efc1ad0141048663c819f169631c40ef812118e9077e580862518f21c540f887030a16077c0888452897b453401492e288ff11fc0cf43f38c3a32220cfc3f3033e12ec5dd419f87e62cc40cf8b850d161a745ed88ab13890fce1f98b8500461a2c00683d504e647e225dc1e7090200021f9c1e700020fcc2408b3e87e70fcc5918d2516590fce0f380010a16143424083f316622cfc2ae8031177a2ca4241846f16aa2d2408e84bb0f521e9c3c0887b186e04fa25dc3f303ce00042408b3f175e2cc21f9c4bb03ce0004240800d07e631e44c98bc687e712ec5a3800d187a0f540f3800109022ef486483c7097a154492a85110f421ea43d5882d03ce0004241846f191631f433d811d08b21e6c1f98752897b079c000850b0a1a2eec2a7848308de22d45ed8bcb101e202c455811d0f0621ec32384bd027d2ef60f3848500012d1e58081e7000212045a38c751786328c00685118aba30f4139907701c6144225dc4310e2a1c0c28584bb0c2a402225dc431097514462ae850b0a220f5413992550f461d2c5de844ca1bf1e8c3a58c4e986f12f43f64c21804647e24bbc50f0a1a30dc610861f0c3a25da610cc21217e30da115c811105a08aa864d0c9005e009459450c99712008459f4c4d84d644b21e4c02f027e437c1e44c2d805246721fdc3fb001614b2455c61d0c3e22ac5e54c1b8a1e143462690bb197d2ec610d87a70f4a21ec43a86470a6e4322455c8ab176125de6168c1a92a7254c4bb47bf84c2096c5d6470b8da219aa0f3c4d903be079c38587bf268d1c2e3858703094130b685d8c2ca497492c4af534993d2136c4f04caf82ae32ba9a3c50b0a1a4b2e965897da682261426d897ca68313742708af0987b011c02481aa8cf7187430f8c7d115630f233cc67b0cf21c3c8d492b89cf7130c73d5221a6a243da847c7332441254e4a9895c87870d5c847928f067a1bf41e1465b8cb619342a3533f86862234454533d850201e2845c11d08ad32262ae803119111d462ac86d10ea24332811c4bf06152bfe26f908a9397272c408902280c7018c57f533b8e6e1282994d22b03894c9690781c4a643037400d5163817202c480c508b8302)) (q (ReplayFast.packedGroup 6 0x4ec65789eb155532be39084e1195e25ea9b3d36126c6484c0d1c34303451afe18d8491026e11fa0d1c51324a6068c54945dd8e7211849b093630b8e17348bb86090d3a110c0ee8c430546013c81985dd09b225f435f84d108ea4bbc18d45dd85460a2c230843126c24d8c90982030886144c1a1851b109e42ac92981a3104a284454f82230bb92a065498a8121614d8e832935ca6c3118408282ab09564d8236cc7210db14d86230860902f6040439c869d26c20ea48d2911d08fe301c18d536188c20414304844324de171c2e691770e72176c962857d024e0bd24f5ca8719551b6636c851e88c311849098a9288c30d0c230810f016e1ce428991470fa220944f54a819502273a230cca7068611820d1ca810345118639c91470c2a49bc30893370b9a444c5f181930756144c23081a31502494a230c4d908c225f2926d1470c2a48a499641eb8cfe11740f584a6878f056c1e34cc9a50e4934664535b85de2dd23d8c2af0f6106ae08481010099059611180c30e721f443088be318a649f40d586a10c5a059259ecb3d009d3aae39c8eaaa453088c0618059244e18ba844c30502713b1e84483409d4f0e449144e8b8362146273bcea71da23b1c74581251d69345e8fb82f893db27b47478d1704be39da9aac2d112b54d3e2f28a3491ab23544e240b38c5e0932056c0ad0166006a9a6ce9117be3cf29a5c475199d07960c581e4982b187408e8c14a68f0e4c655515182aa4542997c1fb0771305660a8858a00f05040a3801a83cb07941b58189200d0eb601583aca65312242438a8ca61f268c3605303a15a41ca980c4b10d0e258a973c02903e12c362ef85e11619420e06181aa9df72c64557908307c9355677d82671aa9102e2058f40a5c7276c4ea84e112510436109810c915b124c45652d3831e134226ac1e509a94ab675c8d5f04e63ec2837c47f06351a5e34b906e86ff0dfc099830aa52f39ec5fa5295874e405c00d804d02660d02920c18f24814a161b3830b06291f2606587c8a4d30c6c934830a9aa319f42858d5094a327341a58a509aaf355c7c482731d514586390916080a7014c0e2527d8e72314c643855f0d412d2e0f98b4a844b0894839526b89ba2b1a006c00d252d17ee2fd8a92a4cf00bc6c946838d0615f24efc9e91382279c4ef871d25a940de0ab9036940f1794503525393d6270291dcacb158e49ac529522b93ce26a493589e2868b28744e7834514a5484617e8160a403405c1b34c4786aa0d444b4440f8b4202242058c47081d47e61ad91f0a3eb26fc4ad89d499730d6c32e8cb8a3e31ce475592a70c1e1a842ef865aa393158c1e851b9802a09228dbc37d183d2cc60008b31009946561d381690d0e01341c0804ea2f32b1c566896d09c22b1c8bc8a92a25f278c4f3867b138101b67488f491a8209cc03651099d223d241398d40a20f294c4e78ac715964c3c50e50ff8e661baa036ce911e92350479f8551004601b26e0c9351b8143ce0848105030e49ca309c7330c25172e39985cb21ed43a62a7854b1eb5302e9508c0aa19300bc7024a718aae29c22fdc5fb158d42c6549895b158d1a1634292e6915f040c4574bf182aa2fc494345a58b4a1b02583d0dd24ee129a4fbd2530c2d0f661ea83d891771c9c38e8b06915f03f409090108abb08441d188ae8ab315642ae89f71dd50e2e1c586b91175424e160827e98f304b41478130824f0e94027812718f1422e0a2801aa1130bf4950506f8a16196a82ec0ad2421406e9778490a00f142c3604eb78e66183a62cc01518b107be39991c883bb07740f7810a9d4b18bc1244dd59b720f6c0cb41c5841607126e5c1ab079136e608380ff00993586340804e9aa30d6c32d86a0972300545c84cd989fe11bc8dc49058cfa0d6c48243c78e620f1a66bc3a9009e0b343408579049d33462708cd0999b17941d4873922ee013a65fc92b114626da651cdb311fe37924d8c3471361322e84a80a710a5322610b83670662013263ec5a518f31ae42a34b91801e2e4259ecb3d260131d629484b098e3245c47d8cc311d131be5239285153530de2948523095230da1ecc3d909212d4e4be8ca096a3192c49048bb8d7a151a233c6b708cd1a165a98b508d031a1434085468b5f16bc02747bf91761efa632c65b063104e622f813898c317fc52b8cc31531316600c816a987b048418c4c37809a12ec0b581310921309e9aa91c6983f1a6434f804e824709e40914c1b94ae330c56e4c138cc6117c0a28490981b024c0704bdb984612c24cac99509610f8e1f184b096b7117c5ad4bd78e72196c5e5d1770d412f1e1dd83bd03b647d25e1c57d214d2efe6218c40977b2e7c38389049777025c97e4baf83c6076c8b281c294cf1ccc533860e866f088c06182c5066e2eb62858546974f088c061804d202e0f225cfc6590e621baa5cac52903e52e4600b90c0971f078c5c4c1db038d2e1638386fd0d412d960df81bb00992d5e1ea82c506352d5601a831c969705ac0264b498ca60c725a3c56d02452c86136826b1ac11f5637183d4857b3a2475c8eb31d4a3adc15e87d516412cfe0108818966312941f341238a9e048a596c03723e12cae1ac8bf8965308440884b2386562fe258ac6df0dc6013a586c65b12412c0e0d5825096031b4436b8f4c95a72b4c6dd854b1b712b4e2a885571bfd) (q (ReplayFast.packedGroup 6 0x405c19e422f956e27ba0b2c2ab0b8e04c40b28ca50266173408784430d020d048cf84b1199e211c35f41699e863ad41368fa482cb04cc09882ab0b8e08f42e686811a2208bc30583a70c12013c2e7844302ca12c44468169186246a40d58aaf160e0e04151422f847a05940998131262a314c19e8341180e2abc2588847063505962f28b91223a04c4121823d17c200d40b2844315660aaa0b2d11d0262090c06981330c2231ac18d4133826605948fc813083df1f6c2de4133826605944cc413383de04c411780af016a405c05b8165074e18449538db9067e04cc8cf82fb1e3107be098832b045e02dc0b2823d2702484c0f78825210f0aa49295065802a093278cd2bb032d35c612b89ce87c740cc153422f855605961f18f190262171c39c8d71054245ec05780b5202e1734340823d067e2f2c0b2862d020e03fc8d4822f048e46d278cc13106b60f8e6b881310b9a171c34082fd05fe46d48d49113048e0f8c2be4d718b9a04c42e386811ae23c646b885cd0262171c34085cf074e0bfc17d91a9222641943059087194a0cfc2bd8b06a10f08f4098810124de0bd4833c2430c2d419609882ff23520bec6b885cd0b8e1a0411e9315021e0cfc80dc24324de0bd255bc35106aa2ada4f7c9c706a627ba6b8c1310656447419683430b9a171c340921313460c3415182f508c231042e7823d24de32be4129252847b04c41ac823c963b4c546299356956746a4446cab3096108f6098888d0b8e173458e80b5015e419c8d48681047a46f258ec88d02620e9c8e7823d235235c417f93150a1a0c5a53ec23d066d22361559381055604c405a80af202e0e9c3088287254e36e411d833d026646d2098c88d01ae04c453e9381051129f61558131826245ec44680d301ae0a5c2e68be7051201c42f290c1060a4e52098c88d01ae29f458e80af05020a241118bf9020a040c07e80c318a604c42584b1d911a035c1448b1d0202042430586090b9a223403785c701ae29f4140822317f209440618579096204c400c901b09160a8c6578314a037223406b82810446030c2e685c714fa0a8c18b8caf995e11fa58ed31518a6223453e80d705022fe458e8a7d18a64c5406b84b1094e11d418e4f85a49a0a02794c6791e33197493f488da3da2232422c66f10893be6920804c997f04cc02648f1a5c6275440189be83eb07d44784b0b997e27a2568d2c7240a417a52dc2a31df20bd2498c3ef2351223653e8ad114b61ec405b89308f6302dc8b580d7111a17cc0719381020a4b14150825716164cfc59887b09617314c39c86a121ca49f252dc2ab1616043c1518ad114b6182c52585cd0b8e035c657c3a509622cf41be831509160c5a598c92913b60e4c4df4b0b85562cc45688caf054645ac96280d70c1618242e685c7074a12c45858b3d006a3be61be8314995f2b44598916b258a2d9c657820b21f212146204b3181ae2b448b592c50e720e9415582a3161a171c2e6861517ae110c08481011bba14441c08b3095a32b4477c80b720353be656880b714fa035c44685f301c64e04150917b258a095c49288a90f633c6477c8f290f6200747c24ad195a24d8c80dca7d1263035c4984ad195a218442188a7d1b8301a491d4ccda4de05ec03b84b103e6057c93b8196868b0d145494b0789622cf43838b06961701dc258805b0d0646a433f845d02bd2a1e2708acc83eb2a1c0fa4ad194fa035c5688ccd1263003406b888d161524964988924999b2b4453e8caf01ae22346434caf81ae223412b8b0a990f442c2a1817b17c200d49424b0b9152494a568c5c701ae082c0c282a303264194304860b26ba49bc14f8b97218211fc01a831494fb035c8f88a5b81ae26f2309c5c70b9a184a4dec5cd0b8e1ce4309c65d17950c265868614839b173c30940d781ae0c240e689918e7e084c9578445016a02bc73e8611249a0a0c03780fd272229020e6c0d7095e0732498c99107260e344de4925926224944934a47925224e44ae895305a22b420c6c18d23691e4e39181fb0f2527ae18183848613035c22288cb0eaa043c5b380cf1cfa18445f185e1235227ac151830905e927ae22286110b9a1d5406788cb039a27ac17a4a418b9a1ab250ac1a319b247ba4f5cb67126a321a06bc0d7158d25f653e838f15b51b6656d8971152e2c2c36c49478322118236cc97123b229f206bd1ed01ad177680d831a81af035c909834315262b348f3896c8a373b4c47f8fc281af035c0c9906521e64d72184c29b070e0c2480844d59b824b22098c0712022406409884a681af47b406b4461812a0a7a0faca6f12be0e4455540d781ae0736909836681af484c06b41a3a46613fa06bc0d726c24d8c23084310e72144c1a19135034617749298a2d26aa2aaa0d1c0d70e7244d49b093630345035e9b0936308c2110c21885b50b8e18242e684d522f645ac069911d01ae3334150810b039a088c3518c4303ea146c26c897d09a24bbc34e86bf88ea0c6a28dc3430a36214c3f086bf0d3a1b6409d831b05de4dcc52d46d9a5b2296a35fc51b10a2223c42987e10e42458436c863b0d7e04ec18d82ef26e6251c4a98f011481251e50a91e7128d1afe96c894b0726291a2eec4e112d9135639c846108624d849b185c70b9a45dc90986090d3a110c1a185dd229642849b384d912fa421c26a84ab0d7e) (ReplayFast.packedGroup 6 0x5ec30083ad021204042558b4b025a41ac0cc837b1249000e5ef8da91d4600ac1e7880f10161db443d8003259a06b4746830d1c090eb6088807924de15d430084af075918065cb815b1876230c60f43ad80f2064c2ba811106c20d0c071868b0956494c53c934d068604b45ef8da90c0231741d691e7035a334454a457582220d6c03c817b13ea301c88592c50a8615d48d3830b0d360c6a514c39314d9281e2d49378933f056c9cb488581064b9a3f9c13725de0a6c00d469b8cb22ada34bd11f1615190634d86968c03270c0968bdf1b523a8c5c58cc71016381443d830d140e1902219c035218104b65b48f58822304b403c9249025a0d5c3f9801d21b204442188dc0822304b403c87eb258a433c38086fd21b2084490689f500d22d9c0c9811124c6033c17a838705de18042198c85110a441a3f9c12d06ae01e410887eb075601a486c90cf0dfa1fcc218923a8fe72d9c08880cf05ea0e1c49a830f061a0c04950803714f2267c9a6831b13860c2c1b487f31b923a4c7118b25035a1e9c3f883948fe72f7c1e58da91c0a203c0d687f30729267e4b28dc9004e388a4b2cbdf005636a2461c6b505e922162c2888515e629843f28afa8c032c3c915444585a60b845144379939e2b2c2c28ac883e325948be815b0ba504b6151807901c604b41bc936d118622a40f889f51426180414a815b190e30ea0f8cdc51d1e00a479b81f10102111478a48c386f204b403c899f054616a44fa8a1301a60a5c64c8527148e003c01a831d0abe4de446186df19ad291e0bd901717c241f486049f386a627ca4efc3350631267e03c837926da04b407182a3088b0aa48198dc51d1e3cbc014808303e23cda1bcc12d00f227d41bc88a9054611144cf815b142630ec14a8c86933f04b41bc88a9088a27d430046f588ea057a300c2a30b522adc2e98a13062e0c7429f8295116511167478bdf1a563caa1bcc12d054616a41bc85d126e21a048b8932b20362f6a1bcc12d054611144fa8ab706f20c5c18e8a1305fa00d42fdd257247111164608bda86f30a8c2d4812d13ea0aa42e98561161504b615185a90bf60d9c03c89f51426034c14b837902b6174461d92570d020cac1218a75214e19444ff812d0c710de615185fb13ea284c14b829500f2034c1458367074e0d0c2da8069156e1114109936d193210c4978817b148e0bbc195830d065a30ec886804d0baa2b240be89df160e292c69a87250c0231dc16f887d0dea0de45374445854616a44fa85d30ac217ec5098295068601e42229245088e064c84381f519062f7c4cf4445854611141b3494192460b444a049df95260b7c25489de926f248c16a8936962b26045538af323ce2bea442c9810b0a260a2fdc36700f22c5415185a924de17ec0ad85d118761a0444245fb9a5627d42fd814b139e4d3453c8ae5160d17ee1b38b1524de27d415185a9068601e42e98ab70a760c6c17d82f501a6491460b85fb25e244343a6896c8bf7064c2fd4a4b956e47ec5254b1586ce0e9c02c8333054623045e6902d162a2a325e6c2a30b520d9c02c89f5205a4de4546444580b240b454684b1088a2abc42345fb99324aec2fd41cd839a2f7c7a78f511de23d4c2078f1696d33bc412d8e9295cb16145724a4184862902590c2430a8d2c767998dc51e5e3cd429c8e1e96173cac5ef8e8e948f0c6c01a8c072402291a583cafd15520e4c4c14ae593022bec1c98aa6956f4de42d482a2937715144dd4ab38b0a245a525d1011a6e161469a4a47a1821c3c1a04a41857e285a503c61f1d1927d606b807893df0cac162c2c50d5926d60ec81c2933309cc610499186a64b52282c1fb0a090b6610082d892071ca492c48e18a7a240a465c6b913d522ee39288ba8c6b07f484f437f8c6a0dfa446c22321051ec62bc804e8f27141c91f45058a0a2f3216cc5d905b11d5606b8d1c875b153c1d646bf805a2b92356c5cd2352444c2be4445951a0afc1218c6a868b238443f40e181c20132183c36703b247f211ec14b235908b625f90ba839b3a5474b8e751d32103c7434073802201ca0b2cb0b13c504c616e8a9281af04c422281cd01ad04ce24c817b032e07ca06bc131255e1114109873f1cfa18442e680d71496044c06891b521ee0c1435640d78262111430885cd1cfa177c2f092af02ca035c4c8806f26a6290206bc131088a18440b290d9016e026c73e85b50bc24abc26c88cb0426451409980d70f62095c52389db137e1e4c4da41338262232c1098e7d0bc211148a286110b9a1cfc0b290f701fa02bc05a8c5305fe04ca0b2c131088a084c39f8165045a035c7c2422d82621d5406784450c22173439f8b1d060e43da0b2c131088a084c73e875500aa345430893150b9a314c39f90f702ca27d406b4165826211141098e7d1a2a4c5462988cb21b60cfc1a241339a224a52098c13102ca19f4099822d016a02bc1ad86be845b0594098823d02663294116423d911a04c40b2867d026608f468884991332040439c83a71aa2419c65c49998262059433e8739026608f430a9315140e0d02446c13123f20592036c06d08872c8468c82791d75102e79f840b1e8505960b280af016a04cc11e81310886171c2e682a122f6405c3408341155e2da44464443826218442218133111b12c4618919f199e211c23a8a8c8fb72aac270895e8d7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6a5edc27f128a248c5ed88a8953747549c58a9a9a23351c74c8f6d13263d4a65bc0d711a127b6101930892470a1c4f689ce91af035c48348d38132248a466c8cd11a632dc46b4a2181ba288245fc8cd117e0e4c46b4ce3a4ee485a66fc95d12e219ec4ba4cd7832a4602668d059079533361fe801a998f2a941a98af4998b15f4093446388c62c7a65fc48509060c7264dcbe5049908668aa82188cbf193c32f8546990f13dc64749e193c6270449589e109ba1e624edc21713a70f6c05d492994a62a4c6618aca90ff274c49489bf13b621fc5044c298aae326c11045fb8bca17ea60ec29d071122ce18b88b30639067e0a0819e970b00e459a80bb028648e25b4c5e5248d20ce36988328f9742cc10e44998f961262528c01714a12746670803d1a911f0646789bf13a21f044eb40b3911a02ca5a5c2131a5915de8cf85769633035c2244a59a35e18d24eccd1317be350a2bbcc2307ca2c642bb833e86970d2c1aa8a588c93269c1a789d884c7192466f827b04c6370a587c8ff1a252c16893933a94a300540cb862e8c93376467182671b7d190e097830a8a63192429886429497080449e49ff829a422a499c5d9126526d623f9399061526c649e83b91c2e2c1224cc49914ee0e4455f49a3a6fe41ec1c14111959a2b2c5498ac3022225f65668a93072625b2188c31107d525a62d88a4a8e77449c37646978ece321c976468795062a9c1c78afa8c7f25f4552461f8e12498a282c1570a0918062ad8ffe881f18045ef8f8d1f1e3bfc2078f1a8c033ac47448e79081e3aca24cc7cb12d10eb617f89fe8623437428842578dc61b7c4e4417da6f21d14285417ba34210aa099c1e11369000e03c813307520e8c06b8a1302660e9c1d18003223e3072001c1331756000c24c805b00f2041461480c30e2e0e9c1d1810301ae038c1b3868b02f61cec619825b0c7d05ee5d5809b03820c44147803118320c4c61a861f217d04ce0bd848900f204cc924869702f904ce03c800302fa040c5a5813282fb000c03c81030932015c0198be102fa095c57483ac84af05f4001807900662f8412b92490551095e5b48f2a82fb04cc2578003093201e40bd810302662ba40f981b900b60d0c0828686826705ec001849900ae01e4081805b02660f0486c86ff225504ce03c817b000612641868103020a0d9c68886ff02661214295417b8006268c0bd92b1063905ee12b800300f2040c0bd89a3093207cc5748343000601e408281030e76126402d8b2f02fa035c0198be1013601a405b92b109022944587835b1e2618049af89248c03180449389c72152273212bc00300f20414081817b13461cec24c805b165e015c06b80e300662f8465f913924ba095c2438921170a18fc79884811ede3dc48828f6b0da226c265fc00300f20414081817b13461cec5748cbe8e771cec240852a997f0d0c001849900b601e408280b70d0d268e4d184af02f5321e29f90229347268c0bd80790006040c5a5cae90d2d268e4d1817a8d0f2a4c34390b0934701e4001849900b6040c082803317c235c405b8343145e1a1c5748a928d0f035c4b68ac700ee479c931815b159905ee0018079020a05ec4d1868714f3120491e4687800601e424c805700b64924258868712c5268e0bd90d902f601e49248079000602dc53c8103006612c434389a319991a1e37f868713e9268e03c800301ae00cc5f08c87169505ee34b817a826701e400180b7026505ee0018a7922962cbc24092b10a7a0c7403c8003016e040c24c81f300ae04140198be102f649bc1b381330a561bfc38089a3218211841524cb98b4e1d8a53cc07901ae0de453c41338962000c24c805b00f2040c0198be124de0d9c95d8c3105f604ca643c00300660a5489e4c838e4a331263bc5f71ef10ce61d3812f067131760169136984300bc89d4c0792760b544c04bcd803604be0978cbe96d3095c5a7c8ff1d1d07160c584f303892d2e56489cf05aa2872590c26d11fd2c2e2b78ef28b5716ac2024b079d2223fc79e45af8e621a822d5c5ab0b5d2a5606a8b2894a3284c930807688771204202847109a5079e21d8cf903cd109e214842724c2076c0f486da94971ad414f4a4789f24eb2460c031118129063988bca94732b743028a9a93eb433c1b349f38e621bb24e4c3a71ac1270e7d18deb035a396249bd03324c649843848eee9247195434d45b38b660a7c0ca91a08c9b193449b82df124526ce0ad8500936326c452849ad86f626465a7830a8993132424848a3914626ca4b3c29916410c8619089f313910c861aa832092af28e44e749418056499a460c029005a3662452c18908c1203e02d88a49017111c39ec42f0d3746840ca92c88007000c155464d9282259a088c71d132101de4ab8ac68007044434d873d000601e44fa82a30b5201dc5098c3b124217b432d407782f649bc03c8be1006a0c5418e864d00ed1a6e088836100061a5e4fa85748c0332ac4d6915113e115d64e78a9305be2b220aec99d1382279416c89a88007000c08889f50d3501de15188c100ee4b148d3830a80ef0a8c17d8a4105e9000e08880030e7a057401a848917c201dc02b83ada4ba1a5a0aec31d000704444fa869b1a56000a096c15d12e1000e088868b00f2038c4e1934d00063d747498dc900524c7c79282a324de2e5c2ba836106b6) (ReplayFast.packedGroup 6 0x30c15f8237052e2f3209cc5d1061a05340a2848508ea27ac6d68dbf085e18e48d083fd003609142d9412d854604e405b80af0686053c913816902d62a4c3c7832302fa0e14563934502590e161958b3b22ce035459582510852005c34b4323816e0d0c1868485028a11d45638383236a254c0328b5309a2134c30f8b1a82fb26ec59d831b0abe48749cb817c82d304e40a79227262e0a8c05b80e30ba2198c0ad90fb03e20c8c18d816915260e143c7c2830b0f20944e7438586862cac54692630bba2b1c53d812d09b24c720b4ca2f02d2284c020828306c60d6459584b104a24bbc2bc84a68647056c91380e3028a121423a91b500f601045fa816902fb4c6c03b4169971628bc5588d811daa204c75f414f854604e405b80b5015e16d41a18431088e03fc0839167029e2cec4dd83231656261c5d381e1070a05f4128824b002e258420d831b02d2408c0a892cb0f1d106e4dd8b3b0abe48749cb842e870b0c3423a84b1094e2e8c383838512a50c8e14188250b0d053e1518139088e459c08380ff0862026c1a1866302b6053c147831b025e46d40b48283104a284c8fa416981360a3c5958a8d0c5e10bc65c8bf5097e17720a7c15b0cc6174408380ff061a05142428475236a36fc31c83e10afa08fc123841b06cd04e622783430b6a0a8c04d8799029e05a41919009017202c40cc8a2f0f8e36045478363046e12c4907801b0926458c08b845f02720c3c2c684111a6e3afa191c44f201205ae4be8aec829f0d0c2da82a301361e6456e816b151a053c90484fd0bb9053e1a185b50546026c3cc816b089e402415183430b6a026c3cc8add06360bbc54685c90ba2088c5768a2f0f8e360402f8a8f06c608e425891710c6e232c33f8491094e13640a7832311f223141c688f286470c8c3f188570f222a6c4a88a96864731bc19184bb85c6295a0b5c223018600e40cf816b0176085c5f2835b0956023404584ba82d32cec1a185b501361e6411180c300720c340cf8be5235a1f644a9816913b60cc41284799850620943cc89bf13ae27544678205256e0b8c443899b0baa0b220b5c19f235a022c0468bfb17ca088c061830d007217442278c8913b60d640b58f15235a022c5f28b8525f22f9a15ec2bd1a3b41dc5ef8d5a8ef702c405c801a8b1b2e2c68e80210a3204fc76c8ed10ef618742c6417d8446030c199817d15193c6618692eb1d5f11d40924add8dbe1b8c3288adc833f088c061819e96572cac5574ba388622e8a1b6ceaf06da34621f6ce911e92350440b8f3e82d30ab48b3844d20122c6c0b48eb51e3a35747d28f9b004615441f640e18c5e0cc4070405fa2ce467c831805f058d18e68b890a70c713c563e38ef2994703b46514eff9d3223fc7a94ef9846a0a0a779d009145d3aee965851a9d6313f40e54e8983c6076c0e14e798446030a605c1430292302a6b4cb3b04992cde59d83c894d7360474c8f6d04e6351a514ce9d1eee09cc6a54989897e1f64202495392a6262451483690722254a3d9cebb17be3e523acc6af14d63aec73c8eaf1a322ddc3ac87b294d72cdc69b8a6a971734845ef8d68941f2abc1248a3500ba10ba3ccc8cf13ae10e44ea478f8f32283c54c878f152d1e663cc8ad71716287a724c4b108ea0f7c2534d1d9c9223fc70649b18bb2218a499cd1d1266256c4d8872314be482c57a4e7d830a49a245dc8bb0e421cac5844a9d953a013a4f5c0d92641195e02e842c88371cc432b8223155e030c4f5888d0bd61acc21787670022005420d8331049127ae11180c30ba245c48538d71049a27ac27884fd14a139de5498d9912d9376e3cf8bb494d7087447f87a11f2a3bfc5358d5a9bb310b406c87669b872abc9a58a8c9b5b1c0493d4c83825e11fa508cacb1592241c5618379190524ce5538a1112662a92357cdad11fe376a1d6c6af1b7e370c1d685dc9b8711d418686388eaf1d5c18d4ba395922a4c4b68ba314393706380857c9b7f1bfc9124bb587ba1a0a56ec88d22e12a7644685f0824b2bb473b88ff024929b60e088ff176925764ae8a9d1d4e29b251cc9b50635288e5118add0bb228e26ccc38d14f535c62e890a70dd92f0e2e88bc29ac33e4447f8eb497871bb43848bc29aa306b46fc4d378822156c2a88fc495db3ad45ef8f9095c72b8c5768437122134d69568ce59d7223fc7c9498993122a72668c201171717644434b318b0a4272491c18b09a11f0669a87c08f6710445c5425d8f66097247ec64f0dbe14448b841259e3e3e0c7df81251f8108b618d8491045a1772389c7070e1e1c4c59e441b8b4e106c77c48f19d72381c0d78dac915325f48bc46f3954a23f44bf461399a216fa13dc24b111a1ad411180c304960924752888d002a005c379426f84de09ec7704587966223c22bbcd5b01da376a184c0f301ea3392162c0930b0d0866309873f124608642e382870b9a0b145e59177061210fc30490db223e0e9c2bb83d50d590c2616286130e7e0c22162c2190b9a0a1c2e389230c261cfc69b843f0c12436c45483a70d020cec2bb82c49a6f08642e682871246184c39f90db18a643dc97b88a884330a1c8f892a70c26436c491873f11520cec17f821897b7241c54982d71439184e5ed87390c262f6c39c80d71a5b4b943074d1d9556256c57b4d159e9a3d2c3688f469443059c5104c5998b2)) (q (ReplayFast.packedGroup 6 0x17e02f919f0a76416a12cc11b04b1097e0ed852a84ab097c12a8d208ceb07642534427a592109a320c1b1036636722f3c0ff24e916ce21685e71711024e92282a305ea13b40494577923a238c4f688d88a4b0d64292455d9d62197c27e91651b5a0b32292ca2f123a238c46c8e1713d90af615e8b8a89f3078c21744ed992e4b22049c093085d0af65588ebf21d63b62059c0b321b20af21e4c3c905050eb658383ad0d5d10a689282c6875b15dc07688ff1a310e3611b801a81a30344715436d8bba462c3ab42bd81660af48678701241a2cec2ae82a122fa0d7c1ab824b0f1d0af6804844f01660d7c15e433380be2aba15ec62b171509ee81982a284873c5c47f8e8684833dac6f580ed1afd08b62808bc2833f36fc5e1416b84f209b468d412d961e350a068cd0901da367a059c0d10166161a068c2830167067c150816b045a2abc0688223018602cc096834316764de4187824b0c82211c8188241016e28444e74241967609342da827b042648a421887d51426254c120817c845b03440b580b304a6067c150822d016e4de418790310f8e2b345838a7b071e2a4a116c19f054203442af816b0446030c059812d045a084c59d937925da0d6418782512062005c03092291baa13ac2398996845b2cec5f28d6e833f03440598ab681a305ac059812d0b6a0d0c116819f0426034405b8b3b0496451421887d5142605f41ad8a2317be3a445728e9e81a3084c08580d11ad1067e0b5822d016604b412182a1033e09ea121c12d148e05ac11685890166273c0be897d04832f7c748422d82d602cc09682430426038c129822301860d8c1ac824105422cec1e48251244e148c2938441163602dc02089bb167612a41168689061a11d428585d30a9225f415e42418426088c0618240848705ac059812d0486067c1508a46848705ac05987c704a625f4583419f8546067c546824284f72cec64d4243967626ec128801700ba01845f2820f033e09d446d424198862cda0e4c1c921f211820b5c2410abe05ac059869d06ce0c4c19582430906281c8b382a3163611cc3298c6b132e43b40f181db01a622dc22581c719020e345174241825a12bc0b585b506ce0ccc198832b04822a3413d91670546067c01c84751346467c2538697015e28443e0427b82d60d9c19582970d2d05ae11c8253016605ac2af830f0626120c503916705462c6c239865318d6265c2a381e303b6034c2259031024a071c1c6416b846e04b413d820f09f2481c0b5877b054505ae15082c102d509ee11a823704a6088c06180b3025a09ec254836d22ce0a8c1168b1b08ea0c340a6814513fe44948da808d0fb230dc2688f19071b254c566896d15c6137c69a436d852a0a5c4ff85dc84f70d8c11a8253044602cc0968523214612a427587d312fa2c1c3d98aed18c22b3a127c20f038d079e9228c3b089502ce1b680b30b0d04d633a91e8816704b41d684fb06da1cd42e485d115ba04d450980b304ee1bb435a8a930c5629ec4b6838d1a8102ce5578223018613ec39a85250dc209ec059868103c61d8c2148a9c826b2b741d6836d025a1cd409a8d710486065e2578366826b088c0618add09f61cd427685250dc222348b888eb026a29441274135911a17242e88681065627240f38639058204d40cb808d05450eb61b6812d0b6a0d0c21883ad0b6620943eaca13137e275c668899a8b674914901844a875b12bc1d644f7a2ce468476643ad8a461cd456e8d710af60d9c1988243048e088c0618529151a0eb41ed89fe86db04b41b682830b661cd456e87d509f613dc37682770d6a1f1c2ba47d595ba0d6411180c30e6a148c2948d710dda08fc35a85dd095231644ff45b38ba20a0c11c90a7025a1cd456e91ca86db0db409685b305051e664838ac915262df450e45b38e6a2b7459583ad021e13ec3e384f70dda1ad42bace7726990eb615187350a4614a43768dad0d6a0bd49648093085e042c225436d825a1cd41d48283054608dc11c82970582187c8b84139804a00bc67b412d8b6604b415085750db204e40878431051616d41a18295075a0a5c150810f03ba111c922836d06ce198c19586968b6704e409682a10aea043c218834315010db62e88447248a17bc60f86b310921d9c7664139825a15d409c82830b660a8436c835904a6038c2d48b3b0ba609442a4804112fa34741b646d99886302c62045b38542043c218828b0b6a0d0c8c28295075b254c36c8cab12b904e60968283054215d408781dd06c6111c06a85d10b520eb42588add1656056c2c68139085e124493b91a0875b174414a8297046e0b041d68be68b1b26cc37287128aeb04b414583430aea16cc3cc858d10491e664df89d7119e2df44cd45b38aea0a0c2c6c2230b6a241c5638ac91526402450e872f0f8515d62c68343201215d4858458d86c616342d9812d052e0a542d485d326f2161c5fb869786362ad44ff461f93fe2d5a2c6c12d05060afc1608235046e16cc3a28297052a16a415085d326f215242278253075227fc258803f0636124c91c8c8325de045c10b8199201216322d9c5b3089e40245178d81151d16ce0968297052a0ea4141823704720b048b883ad8faa27fc1d686e516ad0e166518b8a86470a0c1ae8bf882d705ac0e5417d9d263d641398d4282d705040a3923882d30c0417a414f8446) (ReplayFast.packedGroup 6 0xa8c93280b7274626d20c2c2a104be082c73e41018bde04040f5844b0542082c0c24187816609f438b8709028207ac0c382a3016206e40de8268830f02cc12f8187090a4a6212fc0b318a2113c107869683d717bc080844b052e40420b4cd3708223b142a68ec08223241c54982e3159104066338cfc8157024c38b80b301562fa4037810308ba157418d40ab815602cc151809306b205dc10d816302020c6c088879702d201c40378b67126e4daa0b4c28b06be1812088c9bb0e2e1c0438782950586237c4da81d90026005c03a8c9916b504060b18093272e02ac059835f02ee09f410d830d070e0404037936b0942339a080c0350e1e01a403a847502be0442055c0b30546024c2d1835902c616d459d89bb272e15240b4831b015601c4037810902024e4414d88de81570a8c055844f0a461d5a0b4c2a308620d7c1ac817706860c340b4806f094205442f8844112c224ca0b4c0350156094c628844f089601d42f7804102a24d941b484750a46128c35784fa812707ac1af8359016605dc13e821b02c626ec0b4831b0592024c0c9825f11da005c02b8055061609d41078f1484bf0d7c1ac8e7d041e402429240938636024c22785290a46481c921830a82d3058c0f58359016605dc13e821b04be01c461d806f0cbe0c6c0b484b10b860c6c98a8b6705461fcc49b8491094e1c1c0d141698426157464c80cf02d24a822aec09b0ab9197e059825f04fa07ac1ac821b01270404082806f187601c418d82a30b52251c3f9809325e21242049c2a3012610bc1be8eee84bf07ac1af835901662fa40b189bb06360a8c145825f0c0b0d0c3cc45c38136040c2aec0fd236a0a3c097425f97220a5403a8013061507ae18680b3006a0d7c1ac827d0436058c2da825f187601bc2ae9263032612140a291b52542326403b81ea8abb01bc61d8253020a040415185a9128e202c291929913fe30dc3ec855c84bf02cc01a80751722052c1af834317d2097a2b9c3a518fa307a164c2c9059a0a8474444f593d610b2212cbd9061510867ac88ff1d3d0e1e46982a28437058c10d85a326f2086c27a81630166000c1b1880f157248dc0018071084a15cc59984210e2e1c2413e805b11b60e1c2e180af02064e4418d45c3a6da2d9c9984387a46e000c1a1845d152a0c341c3445d815e22ba1c3d36d16ce0e1c0fa934c8437058c27a845d0166157c02d821b0166041455b44a39d263c947aa85c31b911176059816309ea117425480b300b62cec1f489bb00060d8c22e84a5093a128c1af835900e21d1430284910cbe064c98d84ff09862354027465f80b6041408484171cfa13fc0c791b30e1a06aa302c0b300060d7c13e8c3b04a60c340a589ff015e1f6415184ed0b52251c98d81ab0abb254c53644fb9d3a23fc7ab44f58166016c0b18b3b07d6000c13e83e9248a13d4254835f1e2913d6059805b02c62cec22784a907d5128651289fe88bb2cec589421b96764bb410d42d99d263d4471187bd1e4908b65fa82a283d7094c1ac851b05b207ac47f8f91036637920f5ceb5036636ca0f3c8c30dd9058e0b180b302ef0d8c001416382c605dc0ad82a101661c5c2e88be911da079c8a4805700aa1f1c5b28dad2742113c80486e282ef058c0ad816302ee0d0c0f590d904be05dc0b181eb21b217542da83430bde2b244838a9315820b8c21b860483d702cc001827d04a61c3c2e485d1089e402425886e302a243b42f6855d08ba129c0ec81e921a60b1c14a8e771ac1079e019800311da09f400b8428833f1544272416382c6079c1098a1b0166058c0bb8523000609f439a8663033d079e059816321b205dc1a181e703d613ec5f482a305164d343cc91e91ced07ae0598735000609f4225852303d623b45f48055085e2fd4277831309e907ae04986b50941079e059800304fa058c86c873502ee233c3e391e9059a2e440f381db00ea08b42958013006a1b9c837416382ee02cc258800304fa1a0c32f806f03d645c433f816308ba46d498a84a683d71cbc0f591708cbf02cc25885c9089e40248b8865f0dc619fc22e88cf0a02057c8ae84908e5f02cc223810502120404217800300de01c413e85c92482024c15186b505360e1c3df90108dc7221c001462597f647921f9c0c3038230cc5d58c351a2e18920bbc0b300060d8c0bb90d901660f4c034834315962a4c1008c4509522b0a12fc2a305161e620bbc0b3000622dc0ad88b70166097c02d85c90ba21b0c1a188d902ee026c057810301fa404463c8c130dce212461a81c117560fcc6154177a41a17242e88069138a21245638a930e5e05dc258849d02761b8a46cc8b7241a097c1a18431216122de12f844f20123db41bc888784a63bfa12fc0b30b92174400e827d116e436446d88870e6a233c3e3884903ce097c16648b78166007413e88db116e02cc00e827d11b2236e00e8ab9248a054246cc8cf0166016c25880750946127401a85010dc7124437188fc919f0e8c1d487c6916f4834443cc3b2685212637086e5167a144458948139956492a16cc94d12be260416c893a8fab26ac69747d3944212c202fc05f17f11ece7028bdf1c451e3e6188efa8eaf12a41b646af97be259474b8da91d1a312474d425796560a0a116c5c90ba20e9c34082570459017e8b3805e81bf430c06d80df07cd1a5e1508c9305e9))) (q (q (ReplayFast.packedGroup 6 0xa0c8e183c924522a242a0930a826f043c14182372146315c069835f04a60d0c06b91b5060204dc1828be70dc215940fa80d709022024372d00b16291b862b080928d7b2a644b98ad514122b7a31bc3631329163674c8d471eda2d347af457d86c612c42488637093a15f2192c8e101ae024c2b0828306b20d8c35e88f90b920c9437086e50b1a1e7a192c8e111e60a0c1ac836306be23e406b8093068636fc1928b2b165e32944b14325a21a172418d82ef0ac21af4141822301ae08e40f891a70c6e35c4150871b188601ec4b0843110064404379852110a61f841928a5290072b1c4098803152523e606b82c38126158416148f391c21abe10980d701262cbc8c9891b054600442d4829f1dea1ad43574673895219ca375c735224e1baa475c421025a25ac47f8b4d1e9d2386155810701fe0a0c4708237236a238e097831a91c30a0c1558359020e03fc18d88db825e236c15248df81ae4d0a46dc34100c246d2064c3630de2032481e48d981ae01da46ac4a907cd1f4e06b87d3088d234e36a8b011f01232e7bc86d31ef51c0e05b810e8793489c1e445b18e021c2437544cd8aae46346ac436b992a41120bec29b054505ae0b5817c812f106404b84cd06d5025604a836b0b621c0a461cfe71afe3f245a68ed28ab3156476148bb80ca006a41bc83725291fce75a8fa51aba2d347cc426f84de355a266c4cd08091bbe06f84f681931bfc38380c90ddd132681887f2898b468426284c89017054440548b786ea0a0a397c72f0a8d1f1e4ea87c715b1229e9658f6a910f024c153410b81ae042c0874849902a3b9c2a98ee8902b15442a6854b1dd5203e5388ea10a963a7a404ce3d1aba3ea475a8fa11f463e9c010880882174cd408547f39196151a3e3c58515ad1da62a987688d2f24d487d86971676151a300c21d13fa18021a0c04d025e1b9a14ec29d0549038680b80e106811f060fb820312fd05ae0b591cc8f7b448474985511eb112e63e084b905f21e843d187490e961ef47b0907f1ded12e625c8e9e8f833d3c778907f102a21bc6278f5889733a5425c8e748f7f3d7447f8ea2897312e462747bd8b16313c58547b1846a49123cfc88d0d110b6679e82d91e2d012647f8d131d3e381474a8e971d363a1c01288b500920474548479988021342344cb570d122eb23cbcdf919de09cc6db41a383c6068a3c9c88d04a11cbe37f8dc084f7428413d47138446030c305860914fa11fa386c88d235118161258a3521ba1ec212fccc111650906120860504bd0afe15f8c0c84e333fc72182731c0d09be1378d8904e2348a319c6d30c6518965f286248a4b4d0429246e7812a26b235ec0d7133d1abe39a91ca83db01740f645eb8bd62ed2279c5131175118e27984628d2f1af460e467186b2000a32fc7210ce119061a78ae68c73041c6ea46338aa62ec21cfc39f0f25172e2e586108247009409143bd877a32741dd461fa3164bba1f6c3ed1385181607a80f319dd17c611a8c228b870a8405c82908b471bfc38945779da63fac6f58bcf1fbd15761a88a18871b0a5c1c642e3922e0b8c57c4539847235c2292caeb15ed142e57e86331305128e275919689434c9c4af446d9232231c26f891088bb15848428eb0885319ac7b44291966a0b2c5c780ba84b31204049413583ce05dc1ad81010126158409a869f0d320f44009842905224e5c2e98b3b137615cc2d4850b0616030c6018b39184a2dfc5d58c1901120962214c35b01260c6c893841b890227ca09ac1e706b60d8c08080930ac216241d4841b0e6204d41e88013063611fc2408dac8837174c59d89bb11c22bbc53a44119b8e38847a08f470a723d12207d0131d9a283a205c9eb0f3e1ed20f3c0930ac2079c161c5d30b522cbc15141e783ce0d9c0018101012615842da8b2f07a247ec5468eb10022209417a92450f81091e87682fd248d079e0f3840b0125079e1618359012615841e88011001e2cbc0808247265a09442a08b3b081e079c38d8735201215dc3a68cde881f088c06186e10dca14044468b57167a1a22161c093058608d420542c381260b0c205cd2b05050b0e0498b2f02220a8c08080930ac208dc1238239075216a414b82c10816174c2a3861f12c21c6c372874d20120b0a205c3a9054616a414b82c10ba6151c39a861e85870b0c4ba43ed8c82229a161c94b261225c2123c09303960a8c2d48ef50dc21b9412342699f9a3b4c7908feb08da396212fcd4b01de373a123c22301862c0c446917305822d5a114d21f0ba5086e4cb84d1048e063a0f6c2bf049107ae11b9238837b48e412841879b7e18e20b1cd471d323d7c0f68f6c824b102c1f641018912024a059cdad272d024e059800306be02cc080806f00e2024c1898125016e082c114412581260c3c059810100de157c13e82530436058c0c3809b05420414057810301fa46d463c937925da40c40928953081d04060598185012604042af827d0436058c0c38033054210a497687c70399061e0498163156d040605981630436024c0c28ab70066112c4f5841a81571b6c21740938156024c38b87090e020d64059817702c604040c98c51030a061c0a8814b06363bcc4da820f0d2e49920c3c193030a1c5c384870111de052c51c418580264312080c163137602ac04987170e121c041ac80b304fa061c18d8101030a) (ReplayFast.packedGroup 6 0x18245ab831b054206545468017089243640cb4017881e459c5fa8249002e408a0cac0b3165e024c2e685c70c12182c2e7809506360724224819503da0d6c196824483db02540598b2f01260654305860916ae171c2e68547039211246ed81ed1bba0d9a0f6c31b083e105c28883e106fe22ac1b6804d16ca085a0e4c0930c12182c2e385cd063614a4291843f21b2065c8fd832f057e27220bed2cb09f50516766842f03c6076c0f4847b1b9504ce7938d3d04e63a32059c095016617342e386090c1604cc0be835906c605142588b3d0b8e2d5c17e82392351051604a814502fa00fc1ac80b30c16182409985290b8e0c6c15181c9029e005c17e8b0282fb0254059860b0c12171c2e6814502660a741928311048e112460f835b0b9e05f40e5821703d905f620784c3181213dc0be8604848f02540598609062204cc29481ed86b60c6c15181ed048d0c96304860b0af62d5c8d4431182660254059860b0c12171c2e68145053a29ca181c62b13b10a761af835706c247f486c90130962076c224842f167a39ec11fc4f723721012099c095016617342e386090c16173c141823f053a0b240e581330a464ad4122835b183e0bf6151831b16ae0df4212424586ce09144e4868114064c3a14ec095028a08fc05982830b9e0d0c14e82fd0b9e2094257925285fb17342e3828306ce1a043058609139247ec2e386090c16173c24883d90d5a1b0424e927718ea10fc15fc5c70b9e12441ec84a90d5a1b041f384cb00010a761a18523195d09161b384b1139217ac35b423f832a02ca0a2c0950166464c00986090c1607240a2403d9b0a00f467741c996ae1c34151831b16ae2a341be830a828b02540598283104a065424081cb2326004c00786090c16173c218834305460c6c5ab828b03920d6c8fd8145047d07261b391b7061506562e686090c160d8486c8b57096211246ed91a8816704d404986e1089e0d5c1b0874323261204059831b002612a45828b3b0d110516304860b21b210fc1b3832f11aa27ba04ac431068604ec186809500722cbc04985cf0c1618242e385cd032a12140a592eb017611d40e4808d09a20d7c8148357259605142fe89d525b2269a0e4c44900724bac4ed80bb17ca11d40f081e90fb2134421784a50621065604a8b2f012618242e7843f1636052c29190d90a5200e404d80bb17ca11d44e9808b011a2cd42688c3706b20cc4412887e82831c9c4f64095861a122404985cf0c1618242e385cd05460254224814104a620940a2835b183e103c34d91a101321adc12289fe828b12c40a2814d08ea168c0ca8367202619d48fe41958bf6370a0a0c4890126173c30586090b8e173404a844905460c3409d843102820d841b1835b0296307c14580930b9a173c1a18217119a08fc2b98295032a1ae41c08ea5259627846ed87d50a5d0506224848901260a8c14585cd0b8e182430585cf086212c40a58145029a11d42d189eb028207248fe81d9094e0f74093816483930a2c1a1821706ce465411f4141828a05344f5830d053a0a0a04ac4890a52148c21f84af21b20a8c0a08253104a0d9c34080948283436415182fd06ce1a0415f8141028e17ec0e442bf86ce0c7c151830d012a27dc3c78cc5124a1d6204ac331028a05342fd80950c5e0afc02642fd85460a0c17e8141028e0e340e442fda1b20af6483897d07590a761c682570e7908fe492823e848f1a7c8db8c82847f258411f89f11372271c827892c847f32ac49388a31399059e0b380b7177d08a625e8dce82cf0aac0b3822901fe041c11f8357078202bc18d8565054a04bc46d91b50dce2644000829d126a1cba11fc0af016a059c1148169240236e405a80af24020d9c08380ff01ae0c6c1528a8d23f60cbc98586db252a20dc2a08095047e28842938446847f0f9418087d2845305a43f58367055602d418d8565151a0bfc123416784520aac18d816901fe041c8a582a5025e14f4985837b236a47ec6dc816713ea0d9c3a184b084530c6c0b480d701a6232447b87eb054a0aac1b380b5020e2a3417e832d065e13b461d92450c7220dc38484470946037a0b4c363019104061098a1a819305a406480d7020105a60b482aa830f1b4c3c5416982d2064c0b480c9061a061c9138283054a02bc01c825301ae038c0a289ff11760e34020931124c601dc2c684890579061e14180af042648a44ff4169819205a414180ff020e048418680d7016e46d437080930542018411f848f08fa13240c382290c7105a60b480c9061a0a0c07f8107024200e405791b5054a22ec03082370d3603fc12980d701c6179c405870f101e258c475416981920d7c3578039015e0a9407f81070242094c141838d1176035c071848902d24d0c475430184260354220811285ef28ac5a289fa83eb0bdc1e841378bfe31da064c325021e0c9418d81370192035c0bdcb2f012503261ac81f50de213c41ac8283262e03248cf8b2b02f6017a0fac2130dd604bc06983010549064e06b86c7012504de18d8325026e0d7c1b183590686035c1418257021e489c0c982a113762cec37082510d2e2fca0c9c10f015e0a0c913819301ae0a9418082130e8a0f2430f81f5053a0df444683030a8e159446c843b26d5187e91380e30b1a05449319033142a230c965861f0f310f2606b80e30dca1fca180d317021e)) (q (ReplayFast.packedGroup 6 0xdb62e78a6686c336645494349a36a08dc61d43458e5a0e6c1a4866f257a456a198c6590ba21724520432f9bb20ffa196d1fb06cd0c96001825311fd0c46010830784e61e2a17bc57f0b390ba62ab84530fad0b9614482e5055a2caa172c2e905ca17cc17b43038bee30a217ec55104e6437c92a42f7875604d2091c5f90a96048c299861285b309f400142d7a31217cc204844a859f1aac1c88da6857f13f415f8c8e85932d5403a42bf8cc6173c12b809302960c7212bc257090e418215ec5b11d6d0a7600d823b061509ee2d990a084af2cbc22e42499e1a43fa123c5570f9509161408002848707740b4423d80522e845cc421b8052008c670420984a6080e001800c83db08244d041e58e8244d201fc147007d074e2f7842b23420b2a0e4cb19088d071e16f8351077106e621f9038834701bc00141978006043a0cac003022505d6101851d02e905f6695809282b300ac0ac91f281ef23044a0408591fe0212070cb4f1e5502ce331861880e301c49509011011e3262039c0d72501017e5fc865704a101365648907086e2b02024c8ff1eb100d61b18359002e024c0598be318a600d4150804d0506017c03984b100922c6c5fa85e319c501261b184b106b20a0c02f8c5317c60d7c1298049086a2bb407080f724ca458c81e84a708e6177207bc953097e336475d40e1861a3aba039c73f051a013c581933917ca01745b2922c809b00d41508093002e314c5f1835918a223b45f4827d00ae015402d926516ca1ab411e86530bb900d6049801718a6171c059836306b2094c01a828300e612c424980e10bc601240268b63007e490407b84f508be485a07bc36309620a0c12b857b094a48e484491a881c3088c21a919f02c60e1448688e7238e2422039c2830446314c5f1835f06861cfc146804f0bc62b345608a1d120e2a4c391925f215a4c1a026d35106260c34151869b234208e493082372352119c1f540499dda10ac12b40358126005c6298be30b8e02cc1af836306b2094c1a18c5104fa012403984b1006a038497e87670bc617ac93b8b272352485c10b8653094a108c02687630c6d038600b809318a600d45f180b31dfe10d42f58eed251a46a459981e303b6135c329849124e613fa039c7bd18a62f8c2f982530e7e0a3402792210bc634c497e84b9039a2b345608a1d14a62b2c549828b0e461df497f87c48093024c00b8c5306c6318c30a873f096200d413e8be30166094c024830f08e6120c32983870396133c8d486ad25960f7421a851a8093024c151801718a60d8c63186150e7e12c401a827d18a22f8c2e3935101660d7c18d857d00e601245ed4073a066195426285eb09a9012616481a30c2d00d637a915c802f005c01a8b2f0136030c11183a707460a3c189807306ce000c345882500920fca039c03501362cbc00b828f0186088c1418c51047900d600b8035002e030c11183a507520a0c62882f480930ea41d18344806b030c1118b9700e6161a00bc017009200d422784490c1618240bb807911da09f402b805b096217ac4984035802e00d40bb8d2b0092024c224850d2352460c2f584b08167173c04940358092005c69586710126112430586090b8e17340bb9183248a12c401a82fd167900d603c827d030a0c3401a915d070e27ac02d842e812b1cec18d4049802e34ac338806908620d0c04985cf0c16182421f90d902ee012404d82a1230614a4840818511da2fa40f9805b037206245ab847f2352079418d86830cce18ec549809501c2245c51880b320f103861008478812b02546078917146245b4059c72315c1025604a891705ae282c1c78a3e812b0ec41d78693113a1ddc04a80f703a6443a04ac3b1075e40ec4874049802e34ac049817721b210fc2e7867100d20d0c8c1852300f2314412992fd009218ec189850d148e11cc25485db0d5a199c38384cf012a3c0c0598ce50942080423c850a8167126473f9271221e1c743948aaa812b25f42088a9305ee0b5c04a4049802e34ac049843f18a24bf4304860b0b9e012204ac8e9168a245a024cc51030a148c29490d90ce20a8c0248295231643e403c852302ee19c4129897d152633949a682f705ae11b2024c47f05ea10cc18d4017802e0c4c187809505424ac404985cf0a1a18242e391a9009211248b3869d090611cc059835906be0a0c12b84b1044615e407084a71dfa254c49440b3a562024c2af91a90b8e02ca070c98909f20e0a024c017012a4ac4049850d2352182430582a10abe0c4c18790d9087e2c6c23984a901c2094c1418239116e2f6c02482431ea2168416c40e1812646a42e382a1032e272416783450605025600b855f061e025422784490c16143430485c723520a8c34e847301c20d64141823909622fe434d814481c3112422780b388e61a7425885a307ba129c4238306812b005c1898487012600fc2e7860b0a1a18242e3843f0546436413d8a470a52148c04a8253057902562e7855f08e643648d485c7061e065c3408095043627dc3c786ac812b1a044e490dd052a4dfc1c080e0802f02cc04a82a1165e0c6c04985cf0c1618242e385cd16ae151c00b825306b20d8c1af82830472017c446837f032a11242589297028a10bc237927703b6071c5ed817c832b0254059801706b22cbc049843f0a462c6c3ab40178166025459780930c16) (q (ReplayFast.packedGroup 6 0x148c0018539048901ee038812b032601c416081970542329462180cf02ba0a5c90685d101a60ea410a85a90eaa095c280807b14820c7472489fe80f7024c2448a7308e212ac03d86ee8257033c03882150255033e0cb80710542425c2d48ef50126033c0388295086208cc1458164832f01c46958197058208320cbc07101a60b3416c80cf000505760ae8070832749140e4415d875208541bf412b81a616a42e882a1052e425c5b3819720222f9c12b81930b5e12c498c81d31621033e0388297042a0c7418b812b20220a22038c5a9019e01c477a8093197d01c610a82a1048601c411385b51e0a08240cb843124920572113c0cf00e216a414f82a1000632940ee82c504260a2c1198243032e10c40b2c20902c901c61218071042a0c5c113937b0511089e2d4829f08c200541448317048a0f0419a825e80e3094c1219249019e0a841198215021e470c0378317063a4dec23a84890256089c03892cb1cee3392121c0cf0b521b842e940cf854208542d482f10ba2483414d80cf0486024c24483d100220a7c35a89f30659033e150829b021e10c410a920d0b6a0c5c06782fb04120a240ae40cf842a0a8414d82f1241a17442d492c9053e0054067810f086232946d68dbf0b6a1d5421782f904fe0cfc51d815c85f32abc3dd825e8537174410a85a9000634ac0378093041a0c7418b89ff05361e5412f42f1890a1204049881a84af168c20242338466034c1d4820b05424d7414b80032022048493c42338b522294150929e844f4a8c96492d2842b198c503420d81260912103c2a9120a447a0e7c4870125042e08581cf0b9e47f43a08acd042a081c21890bd0869081e8fe8215158e1c844a28343158e1d0463992f514a618ac3dc41cf8216241c2da8ac9039e436c5639009089e081c3958233041a026c1508779077a2872106c4d921b62b1c113825712da41a410682e5959a136c562425789b2436c56384e124d62b345628737077e1acc0eb921b0dd908ce86d8ac70e56081c8df885110aa223c440924f143a477487a91c514f625b47808acc844f072c1f6896c839f024c3709085165e042c86c82a32012113c2d485d304ae25b424083ec8217035c10890cf0e86492404986e102fa452c08541c381a62f9a091c34723b6294a078c023005a341a074c0e90e5a1c8c57d40e9954e1c7c55540a9a2ba070a020d33d050d007e00f843b1c95007e0208b9d1ce2007c68680371c2a15440548da5165e39cc07481052296113c225853d090211c42948e6d1cce061462888ed17d207cc4f5805700b209d480692451c8e0a7c72a86d71c3a12d44e540e99cbe39c40548da5165e39cc2fb8041159102a600f8d0d1c2a00dc73880a904a6096c5f08e188153048c72f80a91caa39c470a85510ebe38c2054c01f1a1a34ac739845d1ce2385421b8e710246397c2fb801f1a1a385401480371ab22edc11387a10f521e9472685970b26164480f882d0ed620ac43a805b1c3a170404c86cf0036045c29b853308e2399c203845708b2102424984df09b612dc21e8375015203a40788e19000e0e7c1194123803e343470a80291ce215446958e73024635643d087a90f4a20443b588750866393470a8d590f461d2c2a88e310bf2313a091c01f1a1a03d61298002814b020c6ac81cf0b2a08f426f84cc803f38c400f8da5014a03d472f8e71165e39cc2fc81231c290296738801f1b4a2cbc73985f904f201a40208b9d014a0dfc4eb40a58082242a00fce71003e03b41728e55010602943b587a924aa3852172ce7101da026c17283b31c9a2d3470a42e580d2010472f810f0bfe242a020ce1505e2392c2298e5505ca010468685f305f1114e0208d0d1c6209ac1728829004608743d288751ce617cc82f42f99ce2184417e83b31c990bc671880410d9a3432172ce3105ca010468682791ce10b961728da51c2a01046868b2f1c960be43d4880d116a39c2172c04105ca0a0c17842e585ca0bc60208d0d1c6203b465b42e58082343471880d70be639c470a82fd24aa39343d287cd01da0b92020ce151ce2117c02c8e1900b6393422980410be634ac739825b0aa20bc4434887110da1d243d5887510d62e6482f85bf0812369496d8e5488bf117c7268453006e035c03a445f9ce238542a88e3108be10ec6d28e4b005203ac3d087a90f4a20443b5887508da34ac2198e7288db34ac308445f9c62007422f8e151ce234c421d8e4b165e39cc30892b9084a0ecc0e48e55081224bc233c87310f220443d5902f043d117e73884371c2911762408e6c88a738547258e710be638c4018855104da437c10f4449802e0a22091c2fd189a048c72685951c960ecc72a444781de241a21dce151ce223fc21bc26d1c6110ce1d990531ca9109639f914088471204030c0d7002e018401a441191da2fa402a805716c90186382841080bb088c0618be500ba01845b244118e2e1852202d17709610ffe33f8466845b46841164337a0aa0cdc61143f39a2a234c4654123804a048a1f3c489010b07041ec809b01090f66129800311710f261228218878306ac73c824484cf099c3d68b76875b06c461043a791da0164122438d81a606521c3c73f228d0e169a489e28707037c93043819fce35fc76989931f850dfe0b48288853b04bc321829d066a0f6a1bec35106aa29da1bdd2151161) (ReplayFast.packedGroup 6 0x5fc1da87f70fce0ddc3518b9e80db029c04291e90006034c9ae920d1cee30ec071800d05be0d6c809806c814f000c90689c1154e02148be91e901a64d749068e77001a096c003917d00e2307c05386b306d612ac37781c884b701c47894175810a17940ba81d995f2279c16f82e11552483448b4175810a17a42f285ed0e122d4432581750836024a0bac709173d029e29190a2810b029c1b68084814f05d4053808501ae246451682d313d1029e0c98085014e3c1c04280d70326436448989e305a6289a053c193010a035c289872102ea47fc63987c12052076412d8261014e214c84a88c705a624ea130c08501ae23a416989fa84b71c8449589a925f642520ecc08501ae245c4f382d3145505d60c98f07010b064c0ba8085122a11144f281d915f640a497a90d906be41b457c871b0dfe1bf43e08af31302425442991af0c822a0c9478a6083b302140ba8915088a27946c78192810b05d40c9808511ba0b844ce81d91b1e28b20ecc08502ea2374170899d032640a497a90d906be41b451586ff144e0eec49d90950872076442781410fce27ec1e1833d26b62812042c17505b60b54468825b118e064c86c83651226245c97a8d8f06be1bfc48c83bb010a42540ec88e9109e0cf41e187e705de2dd447a425ba0da064a0bac193251205d400182610db2096a0bac267032648340ba90292492433c1a183570e3609ac1c68afa84d709ac16a8a27145627ec2708585108909ae0fb8af914c2322c579417584ce064c0ba920d133a27a44f289e3205249244f38357010a26a2133d0d9032505d69448192810b18d442988990bb2215c42784e10a061c941a787e50cde055461391572582408404281750ade160435387dc84c302dc12dcc07125505f600382fb01fa040c0be42498b6a1d6a118c5cf1d6d077697491d881574b24055413184a6000c41241238262241a004ce431c0e048c71b800901e639141188cff04e20924720825b1c7a09846cb8d59014a1e8471d87490766077416b8e3884c3096c71e82491c82381c1188cff004609c40798e450aae048c71b821f0f421e943a4887522964ac429e801f0da240d471d83b321422ee471c425b9c0e08c467f9255046209c40798e4519fe381c2fb87a30e962e94299912c8493048c2408e3683bb08c467f8e07024638dc1d981dc846303cc155800701e639140918e3704624b3c2b1801f049238e42b684811c8211c471f83fb1c7614f41964249824638dc0048b2c8463048c71b80f31c8a38f42fb84870902007c72086d10491048e7218e0716423882004ce211c0e002471b8123064a33fa091c0091c6e1b3470340099c86001c0048cff024602bc07e800302064ac40bec8e32021048e07982aa8013048c71e8e2101e6391413c8e070012008c29982f68247038c0798e451c0e34e467f8b4d24aa38e43d283b310ea38ec4978e2081e703cc6958e371c42096c06b817d0216048c71a40f39c4233fc721827901e608c471b412392ae064c0918a9284b7042c12d40f3965e365c71082611c7a03cc363890684c32cbc6958cff1c42381c1358d9701da065c22488d084b738844838a9305ba08c211ec105032d08c647f8e0683bb0bf471c418d852a0b2c16382370e123c0c0c683888383173c15e40c38f061db43d58cf100d62172042c3a1136101f62b7826680e701cc227401da3c21e9c43d86910da214c2003c3a30752064c003801d1869001e03e8c2b08e2001a03ec0c3175630cc12d807d16fe00b410f87a90f021e8441680070c3a1e2c821904909be1204617407d8912001a00ec487000f001c0e08bdf1755001e042828705e6233c1d483a5003a4b24145823d0382030c071807103ba17e40038b5905d22d7a003c23d0bf20ea41d292c9018609840e0854f00562b445e087d725ce2fb43d080070016163c03e41dd96e62f544428cac803b00741a18286803b00741b08c04803b08f4061826104460abc1b0828103ba2d845d9801d0462014462a4361910e0bce38b8705051f035c0b242878186088c12281dd8186088c1d483a3050e08640ee8588847b0a3c608808516de0ea41d292c9195231b41d183d917a20bcc1b0823c851f0f9c14588e5051d0f9e14583e7054510162a7923087ff1cb499743ed9db23fbc6c18fed1f9617e417e4249959a092456443c5860202ea1e0c3c1036206bc6f043c19aa23ec21dfc1b1035a37f21dec915156623421cfc6d51cd50e3616a82df05c228b455587eb123107be2a981ef0c8d0dbe0788e0d004234821a6c87d21561f7c1a642bb8bb20aea19fc7250c0d0c8e1918e2c866b026c034843125e50cb684d8471006e0414917900d163e415c03a8b95089d0c8e1298273000633ea18bc55706dd0016002822083e3035c0f842fb87ce22ba17cc38d228902962ab80a485e3153c62741c78402071a0dcc73f037103de1e280f6859b036488a429b8b9a1b82038c0d700e109fe281865e84bf0c8c144425d841641720f8c07103e1090e1a78bf08467150c1ff422784ba213210ad28b051108361b18bbc832f035c0cb41d381ae02dc0cbc2ab00e20a8a0c9c8df17b5059630a80170c1d057695c8363161904ae0e48610819f178c03dc0d7086901c6038821500f6084c06782a1052a246c0be89bb0006486445940cf80f61cd41098071042a0a8486a891b02fa))))) (q (q (q (ReplayFast.packedGroup 6 0x63404e80d7013e02d405380e701da04440fb80e900d602143d882351876175409087e70fd21fdc09e8aa9076a0d0c441826a827b0e7409e8aab153e2a8435585090cda219209ec3531965048604e808500d608d461d870f18ce0a2c076818d01ae027c05a80a701ce04440bf837105de0d6419d411181d201ac042898112be26144a6898312f608043d883531966141c336897925061fda076c0e7016a02740c6806b010a03b411a8c6718760a545378a8514fe40dc0348359212503b6053809d00d602140908a4281cf029c04e806b010a039c090806b010a04f452140e782ea063407380a7016a027406b809f01d201ac04280ed12be08041da894d0fee08d461887e706e6319a076c175031a039c053809d01da04420bac0a7013e01ac042813d14c90446053818d00d6021409e8a4881db01ac04290a50ffe1fdc42b87e723b20a2c633823514c642542548a5e81cf01ac04283430be21a12053c18d014e2a4a064c18d1525029e04280c9053201ac04e834701ae063404f80e9040202d41da87fb0fc21e1c053815506c6039c61d822304724dcc32d82ef063204ec44540e781ae17bc2d6828081930d1c04e80d7031a027c0748201016a0ed43fd87e1010a319c111937305de01ac8be85e90bda029c32d930c816b02740c6806b010a048473b40a7868e080404e80d7031a027c0748085076a1fdc3f380a7248a319c61d828b052a175405a866f159a03244aa932312f103268ec8a7a816b260c57e91d91509029e1a3809d02aa035c0c6809f01d208041da87fb0fc21fe444787ff0f221fdc1118cc326e60ca44c18afd05de1be4003831f010a034c06b806b055a0dec542827f15ea084c0e180b504fa032204fc09d031a01ac04281211cee027c8889203051601c4111820d014e257c6618982814f0c7c34280d703ee05545498cc301ce2a140bf80a681cf4d6460d40a78ff61fdc3f087e712020ca204fc18d010a01ac04e81211cee4444901819700e208d404d820d0d0a290c4a68a4914c607ec65987ff0f221c4426c8c8e813b02740c68110813b01ac04291db013a1cfc04285e502ca001c0358271013a027c0ee8085050e109414082890b8e08dc11c81850a8e4574389850d0631027e2e68424813b0634138809d050e39dc042911902e902760c682871cee39fc1388085013a029c0739119013e2a4c4b68cb30fee1f9c042806b046a42041458b8703c613b40768a7a827b0d642f840ed82fe468c1bb91d915e21a8c20a40e7831a2a4c0c682710d0a029c04e873f010a01ac1438e771cfe1ca465987f9111e039c5a28a43129a299489a85b51e01039e88c8084814f09c4565409f831a01ac042834324321a1204ec1dd08620a1c13885f3010a027488c80a6813b06342f9828703ba10c404e8e7700d6021404f8b4514be1ec40e4409f83ba10c40c682871cee4b4204ece771cfe01ac1298085055a257c53788fb154a0b9c1ce817f131a140c393914f0f9e445c04e80ed01ce027c09e875302a607e20eec18d050e39dc13880850bca17cc0358615211e1c6c37f873f055e0af4163868502ea0a3c0ee8aa4858f0d648e841dd9cee39fc8a782c703ba2b32163c95f06a632820eec85b100207748af8a6e83bb21443c6884f0fce07745b642bd950a2bf44c18a5915e90abe03580850bca185439f908f031a0a1c73b82710b6a476c3428175051e257c5378aab1d4e2a92147cca1158d05d6035894f02ea2d145294287810a17948d281e3050e2f8c4a1428780d60214464860b024f171c2e685e5052a469484081e30472151c0938631071509c6035808506c60986003867925221ce42f286a107aa46a411c828084b7001c60f41eb83d623a20f8c06b010a0d7411a867d110647441358260831b02143f5808500d60d7c4a2825a8243034c0c640b5800e099c042826101a601ac3f580b505320a5473b81f1024204bc14082230472319449441c38ca619940e141f1852e404448d9093069102d6003806b04c2021406982c7046e02d40f8831d024246d40cb41f1810a098406982c7044645f42f491110fd6099c9bc88c91cee24a205ac00701a60b1c11b917d0bd217b465e865b03e20a9c47b80b5236a4e4461e426b81a648d411a8339052e30ec808909284cf074c130c11100d6021412dd06d1b1e4bd48078bc7046e08e414483bb03b64ea415589bb142e0b2212ac8ed054507ae25d8a4882570a2403540a7922e029c57a4123884a04aa036c1eb248d01ae001800d024601ac0428c8101a6000c9ae806d0d160d9c4e781d906560dec73b80030885076609889ce80d7273c09180850fd60d5c0ec800321b201ac11192452012113412a406b824601b403582e10b0a2dec489406b922a2bcc0358cc883b3298417088e88247048c4a281230e82076404242078006003600689ce8247273c06b812283cb43641b341d98bca0a3a0bac7db1549029e4c18a8523c62bf2036c08500da029c4f38afd02ea245c17082dd15f22aa42f291d303ca43648ee91ff086216d457a8a85059e260a0bac0a713ce021406b8af905be1fac55440a7814e273c06b808515920b7c3f58a92814f273c0538003010a1ce42f28165001901b60ba823102ea076403680a7a0523202036c08522fa01c4145800301a647a4906935d040e39dc053806d13ca24ac4db872d03ee) (ReplayFast.packedGroup 6 0x7d62188241077a3dda0b0c32b0902122421885b5090e00ec8a5853b067218440b084a914f219cc1ba8b1303ea0e0c141830117ca16240cc8e9d1ef638ac1f9866a82c310c42da86110672452c29d853d007612042448471090e01dc804816102fe0d04589832d0b2a12ac2f781511d3a3ddc715802d0605058680484310006273c91385fd04de01945579013149a42dc0b092388683402403b8d2902fe016c589832d01ce490425585ef02a23d920dcc1b90ce50cf638087b48673452c2a4832b0912121c020833906773a7c7168f7f05ba0474368861d0fda04c44448375105a31fa196cd2908620cb219cc5f70b6a1d6c564432d80b62c4c60b84a92012039c920931a865711c402084310b6a18446468f72865301046e643259dba37cc7318ff104623fda16dc7a30e96162c2998bec844f121c7f78fe908e212247f182dd1cb9060e6c38d0b1b220b746c5405185b61c9486b82bb0b3e01442b88227030616048ab431f807602ec5978c5a862f498421342438aa614c432286d10c3a3f7a0decebd05ba3eb203ac0090da60e7a02cc059090e0c7a02cc4810c760066695824308e20c949678549006e0c7c18a82450412016403a80e3003206f47c582dd1d5906f610483291f123aa46eb8f35005a047407583170f4e21ec0de432985ba1da46d5432580823cca0dec5191122187423b8175915a115a00cc037048a016403a8109000611c4967853d0a76090c695844102ea00642018041163905d6122805900ea035c80882a70b5a0a9c0de89df02e90c7e0208f3a862b010470f423f847e103a185c343061644cc820430b86160d0c29f85450a862f5a185c73906860c7c29d85411796120c18a830b019e072a18fd1a906290c2e1a1830b01ae09aa18ac34323e10c2e1a1830b23e20d0c4de830b868644cc15441fb8b9e07ea17ec04112b500162ad861d24da12d44448893105a1eac0028458851f2004147415d819e057417e8309819e47c217ec0cf25223aac4c381d885af019402d82d682cb035c9a783670e820592165ca1f059624220a7c04f0d6e053a17bce830d290bce0208e2285d3008c50042e39f463ea47d08eb505bb00b416e422b84561d9424640219c5e3dd401082e285cf36ec6d18e0320060b746fa42e39c5e3e0416e8ea085c33b3c72982dd90ba1ea43c087a1105a1e2c66984df2091057e0af88ec81c30104070425f84be119216bca210391085e2948216849b223412642d391fe3a82165c0bf03f10b2674d8f751ec6008c5f542c785020a2402c8792858b1aec1a242bd8d7643ba157c6bb10c10a7635d875c83ab1aec0ea42998d761dba147c6bb10cd0a1e35d886284ff1aec42f427184e243247494271806200b4711426b8502312c14442679d32389c2148f7084c31ef4475425f958e0736543896c819f197439c85c70b9a45dc350826105422cbc39c83431e16010465391470bc2042c0e683e5182e467c12f84ad0262033c8fa41cd9636261c0e6426181ae17342e38739002e2f2a12ec1af1c51092e7eb8fcf25be394204ecf651c4a3d8c7b3809d1d2d090e08283a68473155c1104235a5c216f2118ca0d10b108368be817f04950516667814483f73c3483841f9840a4242055cecd015507ce39f860e83e3024c15541eb98c618520f3c01b08d227720eec6610ca22f9a0e9c21f0c01070e5348e2683573b6c0d78e0e831b0a0c5958288800f001c14e417f800e0dfa0bcc007082105d600382c482d3001c0b44035800e00d20a2c0070289059e003816682ab001c1a0414f800e16aa097c007025d04f6003825c8257001c0d54123800e2d5a090c0071b7104460038dca8003001c00040ed800e143a073c00723d5032600383ee817b001c1ed40b5800e0f52054c0071141029e00381f2813f001c857404f800e013a04ec5250e1501ee00382c5053d01de03d8076810b0bec001406b81aa0652020c0c9010a029c2f28231010a029c04f809d00d6010411a9081170e076c0f185e524ae1ec406b8123054202a477c4041810a027402086fd11de403c05385e5016a04ac5c880d7200e0c7418a862d030a0c2a020c007010a029c2f280b502562e4406b806b0c2a44d48ae8041047246a4286831c816b001c05380b5010a027430b8baf22ca2e3c03580d708220a0a05ac08500d6088c11b827d016a0d0c04280a70bca035c04f809d031a0594638871b0e7e403c10283b5200e1fec3f080bd040a0ed43ff88570bca035c2908ca108620c2426c85c30c2102f657a928714bd02d61d783b100d6021411b80a70bca035c04f809d031a059439f900f23be18fc80380bd016a2a141c78afc816b4bec05a40bd94ca0e3c52140b59a06448c21884d90c22072c5c782a122d1029e04f809d031a01ac04282670686074c10082e30e52029c1ac81eb250e055466182430c8217143f187df0276214c3c4889702f2240c034863b0506079c18d82ab11920a9405c814f041e06fc37886870c7e17fc8d540a78446027c035818d013a099c0e982e304020d0c1ac8283029607ac034815502f21e143c487df113a2d0c94e8902813f01ac1b1809d00d602141308266813b029c04e81f114a5027605380b5013a035c0c6809f01d2021407380ed073a04440fb817f024229245328a6324e22974355915f0a0e19b43ff87f703aa4b043f380bc8243)) (q (ReplayFast.packedGroup 6 0x12240028487008a00a40fa847106ea2ab40c180410041014e4e780ef0372241a014c489008a11c40028487092600a404c80531bfe33cc13982e680a7121c0028471008a122424980290132400c254808700a6029425a809d00f6248c562409d896a020c30e809d08aa20bc40e83f7081201dc0e48e5c814b3f647ee827305c1014e2438005008a122424980290132014c043cd0b010e3642029c3b3014a01ec7f78053088d02960208e2f013b187408e80c3179102666dd8e131dd6021e08e861d08ae20d43c186288053124c2448045000a121c01b805b00062cb4142807b005236ec3f78e1280f7380c3f7801e8053094c16e861d1cde368c014807b0f4220b422b8455022e12d400d82e101320a9a03dc0eb1c5d01162388005090e37ec7718ffd1fe618742448e6b1ff20474022849308ae20d43d5925510ba03d46c54045823a3b8c014837503ea3c3c2fe8d8b008e21743d0882d008a1d1c6698f23010612cc8d08fd4803300142438ffd1dc6122423881f51cd63fcc2498c14800b010400292cf00062cb40fa84a5010e11c4240805b006e0ecc9698489090e16d4086853d0a760fa425484ab00960a144b68d0f00320d7c0718c5f259608a404e4019800a4b3c0018b2d03ea1294043812b0322042424385b5021a1224240853d0a76016c1f484a90956012c153807b248a1ec416c86850031021e002848909022cb402d92cf090e16d408681f50a7a14ec1f484a5095212ac025800304a601042da81c280970354001805b006e0ac4073813d2482063c215931b0ec205444534005890e001402580411d45012e0868481000a012c0ba85951dc211c4043861d1d3a17e475c86d303dd012e238804b000a021c8a585490912043406283b301490316238804b000a021c8a58549091204341e980a5067210240d58d1f1c162cfc75940a586de383440c8eb4810f010474d4005890e122400e800506350076243848906390016243810d08e21224240804b2296007419c841d0766152401d80a5010e0314066800924da00144498d050f56432a066c02d10320b7412990b70ced03161d9914b0a92007c08e80c51fb635ec7cf82731d15031602080a31e99021e1a182ef07a6031400f8d8d1fae332c7fd8fb5023a00b42ca82730a3208840b7816d033206743d0901f019a1884021829d0fc20c9c5bb8f1100ca42dc591816917f648e2021c043010e2ffa066c82d0f3a115c2b7849306ea3c42062c61d018a00246af8f9d1f6231a408e92550b2a0c443d087a70f3a1b2c362882d10f615a42b58457055e20ec9528476818b22f444987ab2196216468440a58b6a1bc403f8ff11cc23fd46c28fcf1f5609cc01685950da6091c2fc82c880ff01fc00f8fd11f5e028e0168c3880ff1b44566401d80fe395c7f28cb11afa3f7c7f086d124aa09cc00e87a70f4a21ec3f88875135e090c29b86690c361a3c17181b123760e5c2fa85f9051e292a03fd14b0a92026c1e9807f0146007c7f68d83023a09cc28c81b11f51028e1e9809b2296152403f80f10da2028c68383071cb5028e53582dc80ff03c47f38d7f1fd63964139821d0622187408e85190f421e9c36981f7105a21ec669845708ee0604952891f036d012e240848908e204342da848707a6400c05180a503fa3f9c7698d7f1fd637ac72c8cb5102a495413983110c3a04743d085190aee1b2c362882d033606940b6868d08ae126c249883f10760dd414c82af1e12039403f804b018a0ad406641fd83fa37b46d98ceb1bde367413982dc83fb01047b88e990da2010449f8e26814b028c2449003090211c4086848707660ce420480a503fa08c400f811d035e08ac0208f66846301041e985530da206ac74b893f1c4907f62da83d315a607f46d881ab1b7907f60208dd30b6a2b4c1e981ab1bd2092413741ab8da218742ca84b507ea207c408887b1062212c439849508b2115427184e70b7619b408f81fd2381029680185b507a602945698cef1bf2367c6fe8b6b1b6e379c92a8311023a18742ca87a10f561b2c362879b105a05b42b4856b08ae126c41e8286814b16d405288491dc238446918ee51d96047430e85950106409440f883108ae124c1ba90fd1d0102960528d8d1fae3fec812905124a902968a6861d07a61e843d48811105a1e04812824b1fa635dc728831120864124616919110864a92051c481091211c40868487014637c47308ff51fbe3b6c42c83b306721e847e7840907e1028e243847109121204192810d0606028c05283b31d9235d47278a0d24a9029672b8ed104623f92051c487021a11c42448481064a0c0c0518ed11afa09cc05240a3890e11c42448481064a0c0c04185950b6a2054801832b1dbe06ac368833908120fe4411881f10221db44258873014613a4071851304690ce633981c88657010405282731a910c0e6da8df719da09cc3198dde8493092416e426f9b3a0ecc6cd4249962e09cc8cf8ceb082e33a20baced307663b2a0b0c175233904360868161049240220b0c10d00ee0584240848904de0f7c9118037050a25b4020874c850b082c992426f82c210c40fa810e837305a4142410d82c210c425486730372035408681f5a59e14ec58941b989520dd45968283090210c459684a90b6a06e4257867314f205841958489090e10c42da83830b12203c0fa83790675) (q (ReplayFast.packedGroup 6 0x3da47b88e9905ba389a021c0411ed900f6010831e803f189484d8003020a007c037818e8043001c01080d7074e00840038d2b02ba035c953914b0a7a11c424084890076460c0c2815f16d212c415288a5049d008605b8007229614f423884811a56122401d91c9000a31446b9818500aa015c1528021041e13bc0538275213622940559251218100860cc9009089e0104023401b808244ba003c00700330a240064007800e008410984af003600ec2408bef0032044a010c481003600ec8e480070042452c0e4853b08e200f400380ff03c2001401d914b0036063c033853d239205a400c86990d3e0d6c04b840e807b4a8c01d919302d204842688cf909da0a92010c01b000e00149138471003f134c26887090122498c200401b8076472400381690686001400d8481003e452c8c981070032072429e835b15d2426c11f901d02621d8405b9252803f001c002803b239205a400d84811466007c01080b72595008606b80e311860024642401f965e1bc200dc03b2392001c0b484af00324c5c53c83670426065401d8481229609dc29d86ff05f23b1a00cc00700764724244919302cd00260208a28800f002400d80071af1002600d8481000e00140048019274e0d74980401981160244047808d002a0a0c01d91c908e212242688b2f229614ec12882ad22d22cd422790090ec200f413440098926006c1418481000e094c01d91c9000a02ec80c8199057e2cbc23884890956129c8a592a70af2152429e844f201200640b1836f07da0024021801f05ba01fc01040198c2202ec15f84930506426c2019261008a017c0a883f30032058a022c23b199e131c0f3400789020c7c107801b00764724244914b05063bf45c7853f04ea001c18d401b80764724002848909022cbc8a5853d008a12bc18f90d91dfa2e3c1078a73240e09d400d4045a29614f42a48471165e1204244803b2392001418f8efd008a4a9c696873912c501160cc86f1089e40240228a6b0095006e05e801b054a019c06d930a80970e14021404787e6099a022cb1f12461c2413d40439da639649618fde803f3b647068ed71d6a20cc76840099cba007c7068009030e395a00cc91915f610e457b400b958a25b426f8acc800b010c022800b229614ec694853d165e120401d84870c22001402d81f5165a040c60b80fd027a12ac054804b031e0cb400c876125950016021804500162cbc0028487008e014c94d826d1a65014e243800500162cbc0228043008e18442408227201205fc4e740478c223b9c6938ed71d42402466a827902fe275a021c0450086002c8a58549165e120401d848908e2001424383b3056202040238ffd003e3eec0d88052808f011c03d808300ea384c0d88ee28107342c0d88d8a80eb187437880230106074c3c587a100ea20b408e816081072ab413980651ff24b4c96540818332014c03d80479d7a3edc6b18273008d01ee03d8e6f1c26342c03a8023060d01ee03d8ee3167e349a03dc11d005a146440c8ff904e6362a029cd911dd63ffc00f827325850116005914b0a7634a429e8b2f095219cc1f580dd008a11042948be504ea0a9406f930a808f3ecc0de8008808b19cc005914b0a7612a41f580dd002a07d429e8481007612241e2820f09de14ac84d833c808711c4002800b165e01047ba403d81624b2a010d009089e3f8a005c481008a00842b083d100221224695900308e20014243800b007a010c023855b24da1b5440c88930f161eac8238cdb04e63682023c01f077e047409f877f0f4e4acc02386bf164a12cc3b390b4808f33d41398e008087121c24480211a5601140028471001600f4079811d0086378c7dc8d65035e1544139851880870b7412986772652404a01ec1cb007a23c44b6403d80a6364c0d9896c8017072c2b083d1002200f40058db71d7238440d6896c8017400c1e9800b01e64ab47da8fb1023a21743c5861d0ab61e843d3882d10f6334c22b84770d524a9434791591071002e005801f1ff637f408e819e8017400c1e9855b0016047402184e50efe37e43d392548017156c30e81cb2006367c7348b93208e09cc61690010f421e9c3d2878b0d1e1a3418a87b70fe21f3436186c90016011c1c7807b1c36020414990f10142166c147930680f70eac361807101a24ccc45f82950319011e1ca8369054616a4954829f0be638ac06882ad05d5002e3c586c90d86367c82387a50f9a1e8441687b71726156c0d481a107220e4c3d78e33008e002c08f807b1c360a4c878859b055a0af459182b3149d01ee95485f30e9a034417640479b3e156c30e845908ae12cc249876706ea394452780472285010e30e811d20922e3408c83c1034e2dac3cb816d24aa1e84416919d19a6115c25992a50ece20fc6f3804305310116010856107a234ac2448471090e01147fa8edb1fe200f4730854d1f5637c4272800b02e2077c7c380e301de005c7ef4053836225b2022c04508e20ca2022c47100823dcc022847109120104029825d12d9014e0298041091211c40cc8e2912ee4952029c04108e23a6a022c041004215841e88d2b08e2121c4e84021891211c40028045004237d473281af0053072c4b64021808a11c40028487091200a41ba81f5155a400c17380211c26349c7758e850c3a011c03d8ecf0766014c76b407b823a020c3a785988043) (ReplayFast.packedGroup 6 0x614258825507be13d200fc05d0026003c00f81470846072a00fc05d0026464c030400f80ba004c0078d2b00c1003e007801300ba035c00b8be306b20a0c00f873f070e1e4a007c05d0536004c00783d100c1007e009805d003e0014030401f80a6017406b801700262cbc1af83630b9e094c211807b259649dc00f407b870213ec03b92610325014e02e80d7002e173c0098061084611c4029801f259601ea049c1c900ee07ac02240818ade101203dc2411185004e0098081039d004e040807b015a0a6c049813507a2421439b801306ae096404a40ad8586020600a801700f7035c02ec029012500564e782030006017403d86150e7e273c00a8a6b24c201da03dc5e5002a273a02ec1d90c221734557901306660dd4815829712ce2ff417f86530159005609880150fa21ce40b24015800629ac0988aaf0c22035c1ad80150e021cfc03d92bb065d005600a813106ae000c55786150102064c092401586b60d5c0988aaf000618442e685cf17c6035c06d873f21ee093400a8d3b12f9005600a80d705ea254c02e922c81b729ac03d92bb0459024639f809081ab26946a640d1a1564ba415c4049816e0122066c0410ae90316699827904da349a061c807234102f620f844a806300940188d128087010c001408781ee021a05dc03105d102c639681c6815b14fc11940a9a2fa0a42052c0d70bcd0266020846480eb01044544037808242c201ac08b0006122401a400180ea026405286b3241a2a4c000834720820f1c52940018132035c28984d900ea0294000896d241a2a4c564804100ee10c41ff87fb1076056c331926307a602a409d803708a2116c24b8ac2806f00dc24840a980ea144c03b84310132029426c800101ae25b49068a9302b64c6c1fe92630cc6010456483ff0ff61e1c8bf8ac308b60f7c01b89ff092102960e680018132144c03b80d500ea1364218818b041602a41fe800124c61c2423180a50346044a000c43109b2144c03b80750132035400080a98f6a1c248cc40018416062c000807707fa401c05b81c4814b02b410580ed1f8d028605a921c813301d428984d90862402404c86b30142193c2e540a18e66173c37440998a2601dc80485e300ea145428b84d90862241c56684e112da026456180a1014a0f4c058889b0686010405440b187a60d0c020810b01532a4c1dc87fb0f0e20ec8d88a53068601040f6919b15960d7431540a5886201dc80485e3085a0b3406e9007171d02862188077201202642f1801d014a02a405080b0815310c403b90090132007405285e3015202c65c7842c815314ec04c801d014a0dd41f08219030a062c84c80a90066072a054cccd081502962f18143029227ac27a928d01420f841fe900681432c4c1ba82188133062c2f18b6308b62c9c26887070dfa0ff490b900707ba1adc94980051cf501d61728ac509ba01d2008c0410022011201bc431006e01da014c4810912001c020874d005101be001806f013202bc17d406f820601bc07e812f236902661cc80488087040c0214049800e000c04c82530082012204ccbe9000e000c12980990082189c06b800304a605ec04ec8ff1eb5026608280d7191a011a04bcea31eba14b447f409180ee0112047c44f0089023620c814e811709ac0014087918236bc0138e08810715b420240818bca17842f19065266d01fe0208d3e80f710c48048eed086900f601e879c80eb0afc4b6406b80be436a033d24900bf017c1af89ce80bf017c218821104a6065406a90d900ed017e033806b0e3e017c81490d915b20d7c1ab87eb13aa295450f834d166101ae02f920d21b22b6a033c05f01ae436456b405fa41a035c81484f30a2608441af83570fd62b2c02f843100d601da02fcd03028221544d38a5713f22204598405388620042028c0071a560aaa025c0411e91011e0208045808e01142388d10808f01140238f71090e3442023c04500963a645178489008e389a025c7a9101a01146a38e990046156c02583cf1ea5012e2ad80451a8e008c3d3887b0f521e043d0882d1ed2187424484811c4e30fc7b5404794d62172022c0f51dfe11c407a8047090e01142408f6a808f12243714043a02203f4097403d8cd21a9431e871d04fe300201dc03102710086017802d1975004624384710902010401080d7006e01dc2548a79245a475c39f81d7002207ec560896d158a2a4c4838ac3159a030428240118f32134c008870907a215843064037804212042388005003e00840028eed0bc60cbc3084021806e008480440378042001c03b80d5165200840038481000a01dc93187010e1201042448487007624841a1810f1a5600dc00186e900de0a1412f403b8e1e001c002931512c500862408007095212bc53c8021007609dc080871b20822b0c549897d02ae4054034810e8077001402692610812008453c8e7f095e12a40208ac9120e41045658ac31526287426087250cda40141cd8a45017e17643fd87f710762264855827f254a186c02840218912120400381ca803f18445f184cf09a6078c8688bba800f001404d803b2392001c2448d2b0902452c238853d0042007c01e80d7000604149b5806f04a64b4c021807704ee29e408087010016011c0c98b3502f9011e35e81371eed010e02180471fbe3f247e68fe91da63fac72c861d0ada3172023c041008b)))) (q (q (ReplayFast.packedGroup 6 0xae154895a804300145338acd000a4a9c82b807d01ae1c8c042804f0e7e07cc14685d5054a0aac62d936500424c4c0c48c91041e00ac1869243022205e41414021800a1844218807700fa0eac82080d7008223140108938809f01f439180050c2210c403b83ab2082035c020804f0136018c464895b00820b2a031c07d00c60e3c53d4063800a094c2f980411e96012c748854b05b6018a042c07d000a18442188077075641049a38ac700fa00143088431254e415c06b828d010a026c155408587261c8c4838b9b143901f67838a9280ef0d8c794406fa012023a033c013089d012600285b5143a03a456487c3120d00f62db803c8087065c057804300ce012404283188093001c02083430092003c001827d04a602bc00d8077010a09c2033c01b0082065c00192b104a6019c1a1800f04fa012403b831304e1019e0cb8067008201bc747865d208101de74f8e751d423a4c2fb8c7a80eb09e4884407181ae0e9c027c005055500d603b81c9008d00ae002913520ae0b1a014cbdd159500563088005805200d421880050be6003c00a80770812178c02791d300fa022478592bb0d09005601a8431002a01c400790db000a00a402085cf0be6094c03a897d061600aa03ac00f01ae0852038c00f21b601f48a9803508620e1c02085cf01ae0a041118acd120e2a4c50e8ac10e464c0c1db402b9b8a3cac0158070809f00d421880050bc60cbc77640358b9e01d42f18005006a10bc0f48047087e182c00785cd0b8e095c027814d13d62d6c2458bca809f01d42f180470c1610fc2e385cd04ae013c043800f000a00d421780d91d9a296a043c075008e00a4305800f0bc6001401a842f01ba07a421f80d7019e23b425882190192051424f9277009e1694144925b081d00d603e800f0512003c03a80470b9a00a403e82530b4e10fc30580d70be600d4628821504ae021c046856700821ef4210858b10de21c440687ab079a087c749408984a601047958f371e5a0bc443488710e921eac813821f1d1d01f6001800f001901d603a800f003101d60208047001e000c14082230392436c30580690b9e235c5608acd1526030410280fb0ee21dd485587fd24be365450e812714f500160078075233e00141e4407580ea01f42bd80d700b645740078b49235101f603a8003001e0a0203ac093001e01d45578029043101d62f1800f01be49141ee9013002a182c2e6833680e33cb479b8b471e55006e0098046802f004c204877d00ee2d2c50e401380e2198c00b8071001e1bc411e8013090a059a00bc01300e2317c03a8017003501d611e817f00e208f40cb8093054a03fc00b81c902b60774144830f031a1a6c80e407180e2065c06b8017039208f407f928902fe45bc14483130e8a02942f78123016501c6009807100ea005c033908680e301f400b87eb00ea01c203ec07d00ea10c404480130152019c05682df21c619ec00b894e815b1cac00b843112c21f6c28f885310aa226444080410862005c554858505ee1be419f40a980fa01d41a1924906a21f6c218807500fa0224009834324920d4400b8961188e0d542ae8abf05aa02a41be85d906d21cac218851f0df6213c13290ab10820aec83982b703a20a2c41084bf231e2a8a054cb7110a2223c3c684e107220b3c355908d2236439c2dc90e08113004c03380d704a601f403a8431064202a40449347131e193433d40a9957a2c2451e82d10cf501f6033801300fa005c54b407d80ea02b403e801701520b7c4ea40a9802e08bc4b0843101ae02a43e386dc8153005c4b0822f127a1bdc2ea85d9015228dc8d3917d15160a2c4a4898a8153005c11789d508622aea03ec0b10152029400b825300fa331c07040a584a601f411e80e3001e05a41878197054a063434d80a502a20982052c017014902a600b80d70e8a08f406980a9001e05a41528283058202d4059c66517cd02c611e916e815b035c00b8ad680eb08f49b14013802608f49b1889f002e01c621880748027056c03892030026003c12d82a518b625a2038c73102b6196411e8905015a003c0389129041902b625583750e6202cc0ad801701ae2e7c15590c70d62426a044c0d7153101f600e805f0686005c218803680d7031494d401b8862082400d4017816e02b400b806b088208f421880d7032628745608a931592032c10080d1139e02fc4ab80b10b0a160c1bc87fb0ffe1fdc256801d0f0e209c8558ac3082641cc3be822502ae088c03e808917023554131817303360562068c0b7015102fe0c980d7139e28745498ac90bb2337205bc00f002e0aaa056c017042608f448d40178082035c564806b1526110456080ad002e10c406b85d719ba12bc1bc40ad939e005e054823d02d20c4c05b82532562148c00b40a9847a0a2204ac54b0252091a037c0b700dd024e0078288812315444cc85350c8901ee89a846080c302ec110405d801e0aaa029c34b0c91008605f930703f203443fb401f8042382200bc04112da1ecc27d81b12699004e1988bbc801f017406b801700a601742f2800f0026007c0a58423054202e4054405380a6017400791ff00c218540c9809080c30184029805d001e004c3809389012501861b1801280a7007c02e80d7002e0a848b3800f0172017406780d70026454c2f18c5300a60a0c2588b6322c61dec5958b5a80a7) (ReplayFast.packedGroup 6 0x2601287510da214dc5e94007800e00640078026800f010400a801f001a004400182ab0636001c099800b064605ac08d80870906002200fc9cf003300a400780190006094c0088013003e27f43d4880d10ee00840088013005a00ac0118d6a8057004c129801100423404015800d1aa6155c0d8896e805b008402e82530022004c00f89fd0f4a21d41af8047005a35b42fb8b831ace198c008802b001a1c5403880431ad606ec66b402d801a0c6a010c02d04a60044009801f13fa1ea4406800f00820082016c013005a003418d8483001e004c1298011003e27f43d1874b050600c4152804b18b60d7c006831b006617e4063866300763ef40c680650af6013c01b83eb005e00fc107809e807717e436b803a806710c4006831b0c7600cc02e809b04a60044009801f13fa1e8c3a587a10e92155c1a18f5701463d445bc80531e9d012e79e80c71f1a467c5bc840900b23e3a018c011008200c2019c01305e500b60208f58801b00b40038033002201740064049804600c2019c02d000e004402e8288805b00b41298032805b273c0088289001e00b44648011005a0a24187800f0aca0a0c11b835f009a0a9495583050ef60332016c02d006700445ef816b139d00b6016825300220c34007830f0ab201843d1874b0f4e21ec141818d044628745ef803300822f7c0088015084204b43df8f4f012222f434788170d1a186c3e44033802200ac0258b071f2e031c7c6402d804e00a60088288804f00440064021a19a0052008c0030021004e0078020802301d400880f5139e09f4338800f005200bc0098529248a01241558033004e0a944f5805702aa0c6a014c00f00820004022802900ba009c152805500da016c016831680a30aac17a808d20e9004602890db095e2a4c07a806911fe40fc008401980820052001c041000601e400c80038626003c00a8485000644fc033c6f1159900de14a8036806b17fc01a4053969a07fc8c3918925ae313c060866d20421dcc07c405180820002018c00f00a2005402280050bee3d6474f80311a4a4332028c00f002a011400280070bee035419a8dd0800b0014564404f800a01f2026c00503e1010e0028686807300141bc4037800a2562009c005002500d62fb8014805f0014033402d841e490a000c005000100a6002804c8007003c0018005005201440f84029801e00e2001c0030916122404b4023800a013a001c489090a11d40018bdf002a154c6a18f571eaa008c368861d0c8e224c3d58238800711d42428489002a154c001825311fe3d5c7aa86d10c3a2f1432340159d4200a46a780150006094c244809c80530054034806b091201ba00acf7d00423d6c7508015018a23fa00ac00304a638bc7be8ea1005a327c00a8021800e0aaa00acf5b1c5e00bc7be90e9079500160298041000a00840218d4f002a35142ca80350be6344c10d8c28802b01cc2f18089002a1d0439c807322a610c40148685006d01ce01a800507c5014e0108002806b0084001801502ba01fc0108053012601cc045836700f606fc01a8005000e4554042814b03b6075c25882a5234210bc16b849d24221dea049d1fd002a0574029802106ce10c40144085896249dc95d841707ba265a03fc01500a60574218802100520792038ca9312da0e4c2e040538612010400a8431000e0864010805300e200a49a740538962005421880070432008424980530052404a029c01508620084002802900a601fc7958f391e6e3cb42aa9103217100e60a580390109004600880411e5501662ca826d08ce4b72008c01100fe122402c405f895e19640e0804100be321c000403f817200fa047c10b0555023600792188117001495f4089800a183a043c5550759017e002805e807709cc92a91f70129007e01d80bb003d017e02f8067008d01be1698f5a80030004037408580024df203ec001017901ee000821680e70004039404d8002013203ac0010309017e0009008808700043154027800223b200dc00118a1005e000890680270004225400b805601d402540018002035c56440018002010403e83430036021c396800b0bee12bc5258acb0ff622642548b5d1585002e000804306020004043800b0402010403e83431582175c30184af0426010c00980d706f2470c08984eb17dd002e0428acd010a01ec043804100fa0d0c02180131582292c3ff87f721561c0c3fa8791158a1aa4100839b008201f402f83430036010c071800b12da25f444a8a0903022bfc0da840d0136009c08e81d5002e054c38c407b80f60002043c07d00be2a4a042c01302020006563807d00be0d0c00d8001013101f61038043051101ee021830080f3010c045407780860e9a036c04302f101560218be88093012415584730092148c021818500f200cc02a846b00da030c1524055809214a45a080a700aa015c158852700862fa413a82a50156112c0f985df00f50126239800f048a001429185270086012490f844b26f21b7c982888d08320282024c00f048a010c002844b0446003c86d843109521bbc56e804880e300140f9406386ea0a02027c0130c4500ae0208d40805331cc549802b158e013c1ad8021009e0d0c023843f00c6010400d862b00522b02031c01b120d013e00d890700e200844e7804106a244c2015c3ab0042010401587390cfa0bf41a1865d0d41)) (q (ReplayFast.packedGroup 3 0x44016800f000a00d40228015002600a4005800d00460b640128009003d002e2b78011001e001401a8045002a17d42a58343004e00ac0148271209a02044028023007a019a003c2890032000403b80750036023c342917500a1000600080070d3a081a003c05f00822b34005800f02ee00540248006801700048148a930082273c1a88018800300041b1801c8003000c0208271005200b4129868b0002020c005400186c6010403184ad0001001e003913e805b001c74f402b800e2ea2014c0071d25009e0038e04804b001c74e4021800e3a3200fc0071a2500660038e8e8023001c751400d800e39d2005c0071d29) (q (ReplayFast.packedGroup 1 0xb40138001000e003c1ac835f002a152c00285f500120c3c02e80212562046c014904b100a04543318acb002e294c5668a9307ae0b12004c00704a6) (ReplayFast.packedGroup 0 0x1040168003000200e2001c0030082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32158 : (runProg 6 (evenMask 217) (s32158,get4 s32158 0) p32158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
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
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h76 h82 h86 h88 h90 h94 h100 h102 h106 h108 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u12 := (R (R (R (R (R Z5012 u36 36) u38 38) u76 76) u100 100) u102 102)
  have good : Claims4 f s32158 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 (R u12 Z764 12) 15),Z5442,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6292,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2880,(R Z7035 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5676 u38 38) u102 102),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6556,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3057 127),(R Z7184 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z386,Z4855,Z386,Z386⟩,⟨(R u90 Z1267 90),Z5828,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2401,Z6738,Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z7349 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5162 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1493,(R Z6116 u88 88),Z1493,Z1493⟩,⟨Z2658,(R Z6866 u116 116),Z2658,Z2658⟩,⟨Z3418,(R Z7566 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z5470 u36 36) u100 100),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨Z2015,(R Z6364 u88 88),Z2015,Z2015⟩,⟨(R u49 Z2926 49),(R (R Z7084 u88 88) u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3866,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1112 86),(R (R Z5719 u38 38) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2219 108),Z6600,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3119 u116 116),(R (R Z7213 u82 82) u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z423 1),Z4901,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1343,(R Z5942 u116 116),Z1343,Z1343⟩,⟨(R Z2479 u44 44),(R Z6757 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3267 63),Z7470,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z679,Z5219,Z679,Z679⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6898 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,(R Z7712 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z960,Z5587,Z960,Z960⟩,⟨Z2065,Z6416,Z2065,Z2065⟩,⟨(R Z2987 u26 26),(R Z7124 u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),Z4756,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1168,(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),Z1168,Z1168⟩,⟨Z2326,Z6670,Z2326,Z2326⟩,⟨Z3175,(R (R Z7254 u82 82) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u90 Z491 90),Z5099,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1393,Z5994,Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R (R Z7514 u88 88) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z715,(R (R Z5259 u38 38) u102 102),Z715,Z715⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6202 u82 82),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6928,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3525,Z7748,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z977,(R (R Z5622 u38 38) u102 102),Z977,Z977⟩,⟨(R u106 Z2115 106),Z6492,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u90 Z3009 90),Z7159,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z349,Z4810,Z349,Z349⟩,⟨Z1201,(R (R Z5788 u36 36) u100 100),Z1201,Z1201⟩,⟨Z2364,(R Z6717 u88 88),Z2364,Z2364⟩,⟨Z3211,(R (R Z7287 u82 82) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z550 79),Z5140,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1433 90),Z6054,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2573 113),(R (R Z6836 u94 94) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,(R (R Z7536 u88 88) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5280 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1810,Z6242,Z1810,Z1810⟩,⟨(R u127 Z2837 127),(R (R Z6989 u94 94) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3575,(R Z7820 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z768 15),Z5451,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,Z6310,Z1977,Z1977⟩,⟨Z2888,(R Z7043 u82 82),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z213 1),Z3842,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5702,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6566,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3068,(R (R Z7191 u82 82) u94 94),Z3068,Z3068⟩⟩,⟨⟨Z397,(R (R Z4864 u36 36) u100 100),Z397,Z397⟩,⟨Z1280,Z5872,Z1280,Z1280⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6744,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),Z7379,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5187,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1497 u94 94),Z6132,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2669,(R Z6878 u116 116),Z2669,Z2669⟩,⟨Z3437,(R Z7682 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R (R Z5478 u38 38) u102 102),Z935,Z935⟩,⟨Z2025,(R Z6374 u88 88),Z2025,Z2025⟩,⟨(R u113 Z2940 113),(R Z7089 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3875,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z5723 u38 38) u102 102),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6618 u116 116),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3127 63),(R Z7234 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5063 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,Z5960,Z1366,Z1366⟩,⟨(R u108 Z2498 108),(R Z6763 u82 82),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3271 63),(R (R Z7501 u88 88) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z685,(R (R Z5238 u38 38) u102 102),Z685,Z685⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6177 u82 82) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2733 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3495,(R Z7717 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z964 u81 81),(R (R Z5599 u38 38) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6440 u116 116),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7130,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z318 15),Z4764,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1177 u88 88),(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2339,Z6696,Z2339,Z2339⟩,⟨Z3184,(R Z7266 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u106 Z503 106),Z5116,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1401,Z6008,Z1401,Z1401⟩,⟨Z2541,(R Z6800 u88 88),Z2541,Z2541⟩,⟨Z3318,(R (R (R Z7519 u88 88) u94 94) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z721 u94 94),Z5265,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R Z6210 u82 82),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42)⟩,⟨(R u86 Z2788 86),(R Z6949 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3543,Z7778,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨Z981,Z5649,Z981,Z981⟩,⟨Z2122,(R Z6517 u94 94),Z2122,Z2122⟩,⟨(R u63 Z3019 63),(R Z7167 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z357,(R (R Z4829 u38 38) u102 102),Z357,Z357⟩,⟨(R Z1205 u22 22),(R (R Z5795 u38 38) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6723,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3224,(R (R Z7291 u82 82) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z557 79),Z5146,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z6070,Z1447,Z1447⟩,⟨(R u49 Z2595 49),Z6841,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3376,(R Z7546 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5284 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6250 u94 94),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u127 Z2847 127),(R Z7013 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3591,Z7828,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),(R (R Z5455 u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1990,(R Z6338 u116 116),Z1990,Z1990⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z7049 u82 82),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5707,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2187 106),Z6576,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3086,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4871 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1324 90),Z5890,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6749 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),Z7394,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5191,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,Z6148,Z1510,Z1510⟩,⟨(R u49 Z2701 49),Z6883,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3456,(R Z7690 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z940 u17 17),Z5486,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2030,(R Z6388 u88 88),Z2030,Z2030⟩,⟨(R u113 Z2953 113),(R Z7094 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3880,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1132,Z5742,Z1132,Z1132⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6629,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3152 127),(R (R Z7239 u82 82) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),Z5072,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,(R Z5964 u82 82),Z1375,Z1375⟩,⟨(R u49 Z2511 49),Z6772,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),(R Z7505 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z690,Z5246,Z690,Z690⟩,⟨Z1621,(R Z6184 u82 82),Z1621,Z1621⟩,⟨(R u113 Z2744 113),(R Z6909 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3501,(R (R Z7727 u94 94) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z969 u81 81),Z5607,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2083,Z6448,Z2083,Z2083⟩,⟨(R u90 Z2998 90),Z7148,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4775 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1187,(R (R Z5774 u36 36) u100 100),Z1187,Z1187⟩,⟨Z2343,(R Z6704 u116 116),Z2343,Z2343⟩,⟨Z3194,(R Z7272 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z5127,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u12 Z1411 12),Z6022,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u49 Z2545 49),(R Z6805 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z7523 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5269 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R Z6222 u82 82) u116 116),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u86 Z2797 86),(R (R Z6956 u88 88) u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3551,Z7807,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z179,Z3800,Z179,Z179⟩,⟨Z985,Z5655,Z985,Z985⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6536,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3031 63),(R Z7171 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z368,Z4838,Z368,Z368⟩,⟨Z1247,(R (R Z5810 u38 38) u102 102),Z1247,Z1247⟩,⟨(R u106 Z2380 106),(R Z6728 u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3228 u94 94),(R Z7310 u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5153 u36 36) u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1468,(R Z6092 u116 116),Z1468,Z1468⟩,⟨(R u49 Z2610 49),Z6852,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R Z7551 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z755 79),Z5309,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,Z6262,Z1885,Z1885⟩,⟨Z2855,Z7023,Z2855,Z2855⟩,⟨Z3602,(R Z7837 u116 116),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z885 u17 17) u22 22) u26 26),Z5462,(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨Z2006,(R Z6350 u88 88),Z2006,Z2006⟩,⟨Z2912,Z7067,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1053 86),(R (R Z5714 u36 36) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2212 u44 44),(R Z6590 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3107 108),(R (R Z7208 u82 82) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4875 u38 38) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5914,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2470,(R (R Z6753 u82 82) u94 94),Z2470,Z2470⟩,⟨(R u127 Z3263 127),(R Z7423 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,Z5211,Z671,Z671⟩,⟨Z1553,(R Z6160 u116 116),Z1553,Z1553⟩,⟨(R u49 Z2712 49),Z6891,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3463,(R Z7698 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,Z5505,Z950,Z950⟩,⟨Z2050,Z6402,Z2050,Z2050⟩,⟨Z2961,(R Z7119 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u86 Z290 86),Z3884,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1153,Z5749,Z1153,Z1153⟩,⟨Z2303,Z6660,Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z455,(R (R Z5092 u36 36) u100 100),Z455,Z455⟩,⟨Z1388,(R Z5974 u88 88),Z1388,Z1388⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6789,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3295 127),(R Z7510 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z702,Z5254,Z702,Z702⟩,⟨Z1631,(R Z6194 u82 82),Z1631,Z1631⟩,⟨Z2764,(R (R Z6914 u82 82) u116 116),Z2764,Z2764⟩,⟨Z3519,(R (R Z7731 u94 94) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z973,(R (R Z5615 u36 36) u100 100),Z973,Z973⟩,⟨(R (R Z2108 u33 33) u42 42),Z6472,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u90 Z3004 90),Z7154,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z341 79),Z4800,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1191,(R (R Z5784 u36 36) u100 100),Z1191,Z1191⟩,⟨Z2348,Z6712,Z2348,Z2348⟩,⟨Z3198,(R Z7277 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z524 15),Z5135,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1422 90),(R Z6034 u82 82),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2549 49),(R Z6826 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R (R Z7528 u88 88) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5275 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6230 u82 82),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u63 Z2815 63),(R Z6979 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3559,(R Z7815 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3817,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z989,Z5662,Z989,Z989⟩,⟨(R u106 Z2168 106),Z6544,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3045 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z377,(R (R Z4849 u36 36) u100 100),Z377,Z377⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5814 u38 38) u102 102),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u106 Z2387 106),Z6733,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3241 63),(R Z7332 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),(R (R Z5157 u38 38) u102 102),(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1473,Z6106,Z1473,Z1473⟩,⟨(R u113 Z2635 113),(R Z6860 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,(R Z7562 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5433 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6278,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2872,(R Z7031 u116 116),Z2872,Z2872⟩,⟨Z3615,(R Z7849 u116 116),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 (R u12 Z765 12) 15),Z5443,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6294 u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2881,Z7036,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5677 u38 38) u102 102),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6558 u116 116),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3061 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z390,Z4856,Z390,Z390⟩,⟨(R u90 Z1268 90),Z5853,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6739,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7350 u94 94) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5163 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1494 u94 94),Z6120,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2660,Z6868,Z2660,Z2660⟩,⟨Z3420,Z7590,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R (R Z5471 u36 36) u100 100),Z917,Z917⟩,⟨Z2016,(R Z6368 u88 88),Z2016,Z2016⟩,⟨(R u49 Z2927 49),(R Z7085 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3868,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z5720 u38 38) u102 102),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u108 Z2223 108),Z6604,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3124,(R (R Z7214 u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z424 1),Z5058,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1362,Z5956,Z1362,Z1362⟩,⟨(R u108 Z2491 108),(R Z6760 u82 82),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3268 63),Z7484,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z680,Z5220,Z680,Z680⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2727 113),Z6899,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3489,(R Z7714 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z961,(R (R Z5589 u38 38) u102 102),Z961,Z961⟩,⟨Z2066,Z6426,Z2066,Z2066⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7125 u94 94) u116 116),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z314 15),Z4757,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1171,(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),Z1171,Z1171⟩,⟨Z2329,Z6672,Z2329,Z2329⟩,⟨Z3177,(R Z7255 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u106 Z492 106),Z5100,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1394,Z5996,Z1394,Z1394⟩,⟨(R u113 Z2531 113),(R Z6796 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),(R (R Z7515 u88 88) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z718 u94 94),Z5262,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1657 u88 88),(R Z6204 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6929 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3536,Z7750,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3771,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z978,(R (R Z5623 u38 38) u102 102),Z978,Z978⟩,⟨(R u106 Z2116 106),(R Z6494 u94 94),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7160 u116 116),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z353,Z4811,Z353,Z353⟩,⟨Z1202,(R (R Z5791 u38 38) u102 102),Z1202,Z1202⟩,⟨(R (R Z2369 u38 38) u42 42),Z6719,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3214,(R Z7288 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z551 79),Z5142,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1435 90),Z6062,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2575 113),(R Z6837 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,(R Z7540 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5281 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1811,Z6244,Z1811,Z1811⟩,⟨(R u127 Z2840 127),(R Z6991 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3578,Z7821,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),Z5452,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,Z6316,Z1978,Z1978⟩,⟨Z2899,(R Z7045 u82 82),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,Z5703,Z1023,Z1023⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6568,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3071,(R Z7195 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4865 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1287 u81 81),Z5882,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6746,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7380 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5188,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,Z6136,Z1499,Z1499⟩,⟨(R Z2670 u36 36),Z6879,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3439,Z7683,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R (R Z5479 u38 38) u102 102),Z936,Z936⟩,⟨Z2027,(R Z6378 u88 88),Z2027,Z2027⟩,⟨(R u113 Z2943 113),(R Z7091 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3876,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R Z5724 u38 38) u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6620 u116 116),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3128 63),(R (R Z7235 u82 82) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5064 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R Z5961 u82 82),Z1369,Z1369⟩,⟨Z2504,(R Z6765 u88 88),Z2504,Z2504⟩,⟨(R u63 Z3272 63),(R Z7502 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z686,Z5241,Z686,Z686⟩,⟨Z1606,(R (R Z6178 u82 82) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2738 113),(R Z6905 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3496,(R Z7719 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3746,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z965 u81 81),Z5604,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6442,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2992,Z7136,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z320 15),Z4769,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2340,Z6697,Z2340,Z2340⟩,⟨Z3188,(R Z7268 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R (R Z5117 u36 36) u100 100),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u12 Z1402 12),Z6013,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u49 Z2542 49),(R Z6802 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R (R Z7520 u88 88) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z722 u94 94),Z5266,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6212 u82 82),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2790,(R Z6952 u88 88),Z2790,Z2790⟩,⟨Z3545,Z7781,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3794,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z982,Z5651,Z982,Z982⟩,⟨Z2125,(R Z6520 u94 94),Z2125,Z2125⟩,⟨(R u63 Z3023 63),Z7168,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z364,Z4834,Z364,Z364⟩,⟨(R Z1206 u22 22),(R (R Z5807 u38 38) u102 102),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u106 Z2375 106),Z6724,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3225 u94 94),(R Z7292 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z562 u76 76),Z5147,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1452,Z6085,Z1452,Z1452⟩,⟨(R u49 Z2596 49),Z6844,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,(R Z7548 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),Z5299,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6254,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u127 Z2849 127),Z7018,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3593,Z7829,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z5456,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2001,Z6342,Z2001,Z2001⟩,⟨(R Z2909 u88 88),(R Z7051 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z232 65),Z3849,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R (R (R Z5708 u36 36) u38 38) u100 100) u102 102),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2189,Z6580,Z2189,Z2189⟩,⟨(R Z3094 u44 44),(R (R Z7205 u82 82) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4872 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1330 90),Z5891,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2454,(R (R Z6750 u82 82) u88 88),Z2454,Z2454⟩,⟨(R u127 Z3259 127),(R Z7395 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5192,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,Z6153,Z1516,Z1516⟩,⟨(R u49 Z2705 49),(R Z6884 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3458,(R Z7693 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z941 u17 17),Z5487,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2038,(R (R Z6390 u88 88) u116 116),Z2038,Z2038⟩,⟨(R u113 Z2955 113),Z7103,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z284,Z3881,Z284,Z284⟩,⟨Z1141,Z5743,Z1141,Z1141⟩,⟨Z2295,Z6632,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R Z7240 u82 82) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),Z5089,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,Z5966,Z1376,Z1376⟩,⟨(R u49 Z2514 49),Z6775,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z7506 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z691,Z5247,Z691,Z691⟩,⟨Z1624,(R Z6186 u82 82),Z1624,Z1624⟩,⟨(R u113 Z2745 113),(R Z6910 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3505,(R Z7728 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z113,Z3760,Z113,Z113⟩,⟨Z970,(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),Z970,Z970⟩,⟨Z2102,Z6454,Z2102,Z2102⟩,⟨(R u106 (R u90 Z3001 90) 106),Z7150,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4780,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1188,(R (R Z5775 u36 36) u100 100),Z1188,Z1188⟩,⟨Z2344,(R Z6706 u116 116),Z2344,Z2344⟩,⟨Z3195,(R Z7274 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5128 u36 36) u100 100),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u12 Z1413 12),Z6026,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 Z2546 49),Z6808,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z7524 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5272 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R (R Z6224 u82 82) u116 116),Z1765,Z1765⟩,⟨(R Z2800 u102 102),(R Z6958 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3553,(R Z7812 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3810,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z986,Z5659,Z986,Z986⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6538,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3035 63),Z7172,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z369,(R (R Z4839 u36 36) u100 100),Z369,Z369⟩,⟨Z1251,(R (R Z5811 u38 38) u102 102),Z1251,Z1251⟩,⟨(R u106 Z2381 106),Z6729,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3229 u94 94),(R Z7311 u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u12 Z586 12),(R (R Z5154 u36 36) u100 100),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1469,Z6094,Z1469,Z1469⟩,⟨(R u113 Z2632 113),Z6854,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3394,(R (R Z7554 u88 88) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z757 79),Z5310,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1891,Z6264,Z1891,Z1891⟩,⟨Z2859,(R Z7024 u116 116),Z2859,Z2859⟩,⟨Z3604,Z7838,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3663,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R (R Z886 u17 17) u22 22) u26 26),Z5463,(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨Z2007,(R Z6352 u88 88),Z2007,Z2007⟩,⟨(R u49 Z2917 49),Z7078,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u86 Z1057 86),(R (R Z5715 u36 36) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2214 u44 44),Z6594,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3110,(R (R Z7209 u82 82) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z414 1),Z4879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5915,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R Z2476 u44 44),(R Z6754 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3264,(R Z7434 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z676,(R (R Z5212 u36 36) u100 100),Z676,Z676⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6164,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2713 49),Z6893,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3464,(R Z7705 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z951,Z5506,Z951,Z951⟩,⟨(R (R Z2051 u36 36) u38 38),Z6410,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2965,(R Z7120 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z295 u102 102),Z3885,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1154,Z5750,Z1154,Z1154⟩,⟨Z2304,(R Z6662 u116 116),Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,(R (R Z5093 u38 38) u102 102),Z459,Z459⟩,⟨Z1389,Z5978,Z1389,Z1389⟩,⟨(R u113 Z2525 113),Z6791,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R Z7511 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z706,Z5255,Z706,Z706⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6196 u82 82),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2774 u38 38),(R Z6915 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3521,(R Z7732 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z974,(R (R Z5616 u36 36) u100 100),Z974,Z974⟩,⟨(R u106 Z2110 106),(R Z6482 u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u90 Z3006 90),(R Z7155 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4802,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1192,(R (R Z5785 u36 36) u100 100),Z1192,Z1192⟩,⟨Z2351,Z6713,Z2351,Z2351⟩,⟨Z3200,(R Z7279 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z525 15),Z5136,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1424 90),Z6038,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2550 49),(R Z6829 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3342,(R Z7529 u88 88),Z3342,Z3342⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5276 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6232 u82 82),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u63 Z2824 63),(R Z6982 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3560,(R Z7816 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3823,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z990,(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),Z990,Z990⟩,⟨(R u106 Z2169 106),Z6546,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3049 127),(R Z7178 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z378,(R (R Z4850 u38 38) u102 102),Z378,Z378⟩,⟨(R u90 Z1262 90),(R (R Z5815 u38 38) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2390,(R Z6734 u88 88),Z2390,Z2390⟩,⟨(R u63 Z3247 63),Z7333,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u12 Z591 12) u44 44),(R (R Z5159 u38 38) u102 102),(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨Z1490,Z6108,Z1490,Z1490⟩,⟨(R u113 Z2636 113),Z6862,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3412,(R Z7563 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5434 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6282 u116 116),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2875,Z7032,Z2875,Z2875⟩,⟨Z3616,(R Z7850 u116 116),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R (R Z5445 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6302,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2883,(R (R Z7039 u82 82) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z206 1),Z3831,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z5678 u38 38) u102 102),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6560 u116 116),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3062 127),(R Z7186 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z392,Z4857,Z392,Z392⟩,⟨(R u90 Z1271 90),Z5869,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6740,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7359 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5164 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1495 u94 94),(R Z6128 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2665,Z6870,Z2665,Z2665⟩,⟨Z3432,(R Z7634 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R (R Z5473 u38 38) u102 102),Z922,Z922⟩,⟨Z2022,(R Z6370 u88 88),Z2022,Z2022⟩,⟨(R u49 Z2930 49),(R Z7087 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3873,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R Z5721 u38 38) u102 102),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨(R u108 Z2224 108),Z6608,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3125 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z426 1),Z5061,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,Z5957,Z1363,Z1363⟩,⟨(R u108 Z2493 108),(R (R Z6761 u82 82) u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3269 63),(R Z7491 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z682,Z5236,Z682,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2731 113),Z6900,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3491,(R (R Z7715 u94 94) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z962,Z5596,Z962,Z962⟩,⟨Z2076,Z6436,Z2076,Z2076⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7126 u94 94),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4758 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1174,(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),Z1174,Z1174⟩,⟨Z2330,(R Z6690 u116 116),Z2330,Z2330⟩,⟨Z3182,(R Z7256 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z5101,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1399,Z5998,Z1399,Z1399⟩,⟨(R u113 Z2534 113),(R Z6798 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3316,(R (R Z7516 u88 88) u94 94),Z3316,Z3316⟩⟩,⟨⟨Z719,Z5263,Z719,Z719⟩,⟨Z1712,(R Z6206 u82 82),Z1712,Z1712⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6947 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3539,(R Z7767 u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,(R (R Z5624 u38 38) u102 102),Z979,Z979⟩,⟨(R u106 Z2119 106),(R Z6496 u94 94),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z7161,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨Z354,Z4827,Z354,Z354⟩,⟨(R Z1203 u22 22),(R (R Z5792 u38 38) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6720 u94 94),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3217,(R Z7289 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z555 79),Z5144,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1438,Z6064,Z1438,Z1438⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6838 u94 94),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3372,(R Z7542 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5282 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6246,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u127 Z2841 127),Z6994,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3579,Z7822,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3639,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z787 79),Z5453,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1981,Z6328,Z1981,Z1981⟩,⟨(R Z2906 u116 116),(R Z7046 u82 82),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3845,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1044 u17 17) u22 22),Z5704,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u106 Z2179 106),Z6570,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3073,(R (R Z7202 u82 82) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z401,(R (R Z4866 u36 36) u100 100),Z401,Z401⟩,⟨(R u90 Z1317 90),(R Z5886 u82 82),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6747,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7392 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5189,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,Z6140,Z1503,Z1503⟩,⟨(R Z2671 u36 36),Z6880,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3452,(R Z7688 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u17 17),(R (R Z5480 u38 38) u102 102),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2028,(R Z6380 u88 88),Z2028,Z2028⟩,⟨(R u113 Z2947 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z275,Z3878,Z275,Z275⟩,⟨Z1129,Z5728,Z1129,Z1129⟩,⟨(R u108 Z2274 108),Z6622,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3140 63),(R Z7236 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),Z5069,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R Z5962 u82 82),Z1370,Z1370⟩,⟨(R u49 Z2509 49),Z6767,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),(R Z7503 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,Z5243,Z688,Z688⟩,⟨Z1617,(R (R Z6180 u82 82) u88 88),Z1617,Z1617⟩,⟨(R u113 Z2739 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3498,(R Z7721 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z966 u81 81),Z5605,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2080 u102 102),Z6444,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u90 Z2995 90),Z7144,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z323,Z4773,Z323,Z323⟩,⟨(R Z1180 u88 88),(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2341,Z6700,Z2341,Z2341⟩,⟨Z3189,(R (R Z7269 u82 82) u116 116),Z3189,Z3189⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R (R Z5118 u38 38) u102 102),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1403,Z6016,Z1403,Z1403⟩,⟨(R u49 Z2543 49),(R (R Z6803 u88 88) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R (R Z7521 u88 88) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R Z723 u94 94),Z5267,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),(R Z6218 u82 82),(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,⟨(R u86 Z2792 86),(R Z6953 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3547,Z7799,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3795,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z983,(R (R Z5653 u36 36) u100 100),Z983,Z983⟩,⟨(R Z2135 u97 97),(R (R Z6522 u94 94) u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3024 63),Z7169,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z365,Z4835,Z365,Z365⟩,⟨(R Z1208 u22 22),(R (R Z5808 u38 38) u102 102),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2377,Z6725,Z2377,Z2377⟩,⟨(R Z3226 u94 94),(R Z7308 u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1454,Z6088,Z1454,Z1454⟩,⟨(R u49 Z2597 49),(R Z6845 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R (R Z7549 u88 88) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z753 79),Z5307,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1817 u97 97),Z6256,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2850 127),(R Z7019 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3595,(R Z7831 u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z794 79),Z5460,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2002,Z6346,Z2002,Z2002⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7052 u82 82),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1051 86),(R (R Z5711 u36 36) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2210 u44 44),Z6586,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3096 u44 44),(R (R Z7206 u82 82) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4873 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5898 u88 88),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2468,(R Z6751 u82 82),Z2468,Z2468⟩,⟨(R u127 Z3260 127),(R Z7399 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5209,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z6156,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2706 49),(R Z6887 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,(R (R Z7694 u94 94) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z948,Z5503,Z948,Z948⟩,⟨Z2039,(R Z6398 u88 88),Z2039,Z2039⟩,⟨(R u113 Z2956 113),(R Z7107 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3882,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1148,Z5747,Z1148,Z1148⟩,⟨Z2300,Z6637,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R (R Z7241 u82 82) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),Z5090,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,Z5968,Z1381,Z1381⟩,⟨(R u49 Z2515 49),(R Z6776 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R Z7508 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z694,(R (R Z5248 u36 36) u100 100),Z694,Z694⟩,⟨Z1629,(R (R Z6190 u82 82) u94 94),Z1629,Z1629⟩,⟨Z2753,(R Z6911 u82 82),Z2753,Z2753⟩,⟨Z3506,(R Z7729 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z971,(R (R Z5613 u36 36) u100 100),Z971,Z971⟩,⟨(R (R Z2104 u33 33) u42 42),Z6458,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨Z3002,Z7151,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z335 79),Z4781,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1189,(R (R Z5780 u36 36) u100 100),Z1189,Z1189⟩,⟨Z2345,(R Z6708 u116 116),Z2345,Z2345⟩,⟨Z3196,(R (R Z7275 u82 82) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5129 u38 38) u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1414 12),Z6028,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2547 49),Z6819,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R Z7525 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5273 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1783,(R Z6226 u82 82),Z1783,Z1783⟩,⟨Z2806,Z6976,Z2806,Z2806⟩,⟨Z3555,Z7813,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3813,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z987,Z5660,Z987,Z987⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6540,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3036 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z372,(R (R Z4840 u38 38) u102 102),Z372,Z372⟩,⟨Z1254,(R (R Z5812 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2384,Z6730,Z2384,Z2384⟩,⟨(R u63 Z3237 63),(R Z7313 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R (R Z5155 u36 36) u100 100),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1470,(R Z6102 u82 82),Z1470,Z1470⟩,⟨(R u113 Z2633 113),Z6857,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R Z7555 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z758,Z5431,Z758,Z758⟩,⟨(R (R Z1892 u33 33) u38 38),Z6270,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2860,Z7025,Z2860,Z2860⟩,⟨Z3613,Z7839,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨(R (R Z887 u17 17) u22 22),(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z2009,(R Z6354 u88 88),Z2009,Z2009⟩,⟨(R u49 Z2920 49),Z7081,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z249,Z3863,Z249,Z249⟩,⟨(R u86 Z1058 86),(R (R Z5716 u36 36) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2217 108),Z6596,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3113 108),(R (R Z7211 u82 82) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4898,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5918,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R Z2477 u44 44),(R Z6755 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3265 63),(R Z7437 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z677,(R (R Z5213 u38 38) u102 102),Z677,Z677⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6166,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2717 49),Z6894,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3465,(R Z7708 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z952,Z5507,Z952,Z952⟩,⟨(R Z2054 u38 38),Z6412,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2966,(R Z7121 u94 94),Z2966,Z2966⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨Z1155,Z5751,Z1155,Z1155⟩,⟨Z2318,(R Z6664 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u12 Z460 12),Z5094,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1390,Z5990,Z1390,Z1390⟩,⟨(R u113 Z2526 113),(R Z6793 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),(R (R Z7512 u88 88) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z708,Z5257,Z708,Z708⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6198 u82 82),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R Z2775 u22 22),(R Z6916 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3522,Z7737,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z975,(R (R Z5619 u38 38) u102 102),Z975,Z975⟩,⟨(R u106 Z2112 106),Z6486,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z7156,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4804 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1199,(R (R Z5786 u36 36) u100 100),Z1199,Z1199⟩,⟨Z2352,(R Z6714 u82 82),Z2352,Z2352⟩,⟨Z3201,(R (R Z7280 u82 82) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z5138 u36 36) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1429,Z6040,Z1429,Z1429⟩,⟨(R u49 Z2551 49),(R Z6832 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3345,(R Z7530 u88 88),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5277 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,Z6234,Z1808,Z1808⟩,⟨(R u63 Z2826 63),(R Z6985 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3561,Z7817,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z194,Z3826,Z194,Z194⟩,⟨Z1004,(R (R Z5668 u36 36) u100 100),Z1004,Z1004⟩,⟨(R u106 Z2171 106),Z6548,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3051 127),(R Z7180 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z380,Z4851,Z380,Z380⟩,⟨(R u90 Z1264 90),(R (R Z5816 u38 38) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u106 Z2393 106),Z6735,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3248 127),(R Z7340 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,(R (R Z5160 u38 38) u102 102),Z618,Z618⟩,⟨Z1491,Z6112,Z1491,Z1491⟩,⟨(R Z2645 u116 116),Z6863,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3415,(R (R Z7564 u88 88) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z762 15),Z5439,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1912,Z6286,Z1912,Z1912⟩,⟨Z2877,Z7033,Z2877,Z2877⟩,⟨Z3617,Z7851,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z5450,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1923 u97 97),(R Z6306 u94 94),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2884,(R (R Z7042 u82 82) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z207 1),Z3832,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5679 u38 38) u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6562,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3063 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z394,(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),Z394,Z394⟩,⟨Z1277,Z5870,Z1277,Z1277⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6741,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7374 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5166,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1496 u94 94),Z6130,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2668 u36 36),Z6872,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3434,Z7674,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,(R (R Z5477 u38 38) u102 102),Z934,Z934⟩,⟨Z2024,(R Z6372 u88 88),Z2024,Z2024⟩,⟨(R u49 Z2932 49),(R Z7088 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3874,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5722 u38 38) u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2241,Z6616,Z2241,Z2241⟩,⟨(R u63 Z3126 63),(R Z7220 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z434 65),Z5062,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,Z5959,Z1364,Z1364⟩,⟨(R u108 Z2497 108),(R Z6762 u82 82),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3270 63),(R (R Z7498 u88 88) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z683,(R (R Z5237 u36 36) u100 100),Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6176 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2732 113),(R Z6901 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3493,(R Z7716 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z963,(R (R Z5598 u36 36) u100 100),Z963,Z963⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6438 u116 116),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7127 u94 94),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4759 u38 38) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1176 u88 88),(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2338,(R Z6692 u116 116),Z2338,Z2338⟩,⟨Z3183,(R Z7265 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u90 Z502 90),Z5115,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u12 Z1400 12),Z6000,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6799 u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3317,(R (R Z7518 u88 88) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z720 u94 94),Z5264,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R Z6208 u82 82),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42)⟩,⟨(R u86 Z2783 86),(R (R Z6948 u88 88) u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3542,Z7768,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3774,Z139,Z139⟩,⟨Z980,Z5647,Z980,Z980⟩,⟨Z2121,(R Z6500 u94 94),Z2121,Z2121⟩,⟨Z3018,Z7162,Z3018,Z3018⟩⟩,⟨⟨Z356,(R (R Z4828 u36 36) u100 100),Z356,Z356⟩,⟨(R Z1204 u22 22),(R (R Z5794 u38 38) u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6721,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3220,(R (R Z7290 u82 82) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z556 79),Z5145,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1445 u76 76),Z6068,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2594,Z6840,Z2594,Z2594⟩,⟨Z3375,(R Z7545 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5283 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6248,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u127 Z2846 127),Z7012,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3589,(R Z7827 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),(R (R Z5454 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1989,Z6334,Z1989,Z1989⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7047 u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5706,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u106 Z2180 106),Z6572,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3082,(R (R Z7203 u82 82) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4870 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1318 90),(R Z5887 u82 82),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6748 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z7393,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5190,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,Z6144,Z1504,Z1504⟩,⟨Z2700,(R Z6881 u116 116),Z2700,Z2700⟩,⟨Z3454,(R Z7689 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z939 u17 17),Z5484,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2029,(R Z6386 u88 88),Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z7093 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3879,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1130,Z5731,Z1130,Z1130⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6628,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3151 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),Z5070,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R Z5963 u82 82),Z1371,Z1371⟩,⟨(R u49 Z2510 49),(R Z6768 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),(R Z7504 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,Z5245,Z689,Z689⟩,⟨Z1620,(R Z6182 u82 82),Z1620,Z1620⟩,⟨(R u113 Z2743 113),(R Z6907 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3500,(R Z7722 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z967 u81 81),Z5606,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6446,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u106 Z2997 106),Z7146,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4774 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1181,(R (R Z5766 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2342,(R Z6702 u116 116),Z2342,Z2342⟩,⟨Z3191,(R Z7270 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z512,Z5124,Z512,Z512⟩,⟨(R u12 Z1404 12),(R Z6018 u116 116),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2544 49),(R Z6804 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R Z7522 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z5268 u36 36) u38 38) u100 100) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),(R Z6220 u82 82),(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,⟨(R u86 Z2794 86),(R Z6955 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3550,Z7804,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z173,Z3799,Z173,Z173⟩,⟨Z984,(R (R Z5654 u38 38) u102 102),Z984,Z984⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6534,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3025 63),(R Z7170 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z366,Z4836,Z366,Z366⟩,⟨Z1235,(R (R Z5809 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2378,Z6727,Z2378,Z2378⟩,⟨(R Z3227 u94 94),(R (R Z7309 u88 88) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z5149 u36 36) u100 100),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1464,(R Z6090 u116 116),Z1464,Z1464⟩,⟨(R u49 Z2598 49),Z6848,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3382,(R Z7550 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z754 79),Z5308,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,⟨(R u127 Z2852 127),Z7021,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3596,Z7832,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z810 u76 76),Z5461,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2004,Z6348,Z2004,Z2004⟩,⟨(R (R Z2911 u88 88) u116 116),Z7064,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3858,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1052 86),(R (R Z5713 u36 36) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2211 u44 44),Z6588,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3101,(R (R Z7207 u82 82) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z406,(R (R Z4874 u38 38) u102 102),Z406,Z406⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5899 u88 88),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2469,(R Z6752 u82 82),Z2469,Z2469⟩,⟨(R u127 Z3261 127),(R Z7401 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,Z5210,Z669,Z669⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6158 u116 116),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2707 49),(R Z6890 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3462,(R Z7695 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z949,Z5504,Z949,Z949⟩,⟨Z2040,(R Z6400 u88 88),Z2040,Z2040⟩,⟨(R u113 Z2958 113),(R Z7118 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3883,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1151,Z5748,Z1151,Z1151⟩,⟨Z2302,Z6640,Z2302,Z2302⟩,⟨(R u127 Z3162 127),(R (R Z7242 u82 82) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),Z5091,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,Z5970,Z1382,Z1382⟩,⟨(R u49 Z2518 49),Z6777,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z695,(R (R Z5249 u38 38) u102 102),Z695,Z695⟩,⟨Z1630,(R (R Z6192 u82 82) u94 94),Z1630,Z1630⟩,⟨Z2755,(R Z6913 u82 82),Z2755,Z2755⟩,⟨Z3517,(R (R Z7730 u94 94) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z972,(R (R Z5614 u36 36) u100 100),Z972,Z972⟩,⟨(R (R Z2107 u33 33) u42 42),Z6460,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u106 Z3003 106),Z7152,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4783,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1190,(R (R Z5783 u36 36) u100 100),Z1190,Z1190⟩,⟨Z2347,Z6710,Z2347,Z2347⟩,⟨Z3197,(R Z7276 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5134,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u90 Z1421 90),Z6032,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2548 49),Z6825,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R Z7527 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5274 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1785,(R Z6228 u82 82),Z1785,Z1785⟩,⟨(R u63 Z2814 63),Z6978,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3557,Z7814,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3814,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z988,Z5661,Z988,Z988⟩,⟨(R u106 Z2167 106),Z6542,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3037 63),(R Z7176 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z375,Z4845,Z375,Z375⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5813 u38 38) u102 102),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u106 Z2386 106),(R Z6731 u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3238 63),(R (R Z7317 u88 88) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z5156 u36 36) u100 100),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1471,(R Z6104 u82 82),Z1471,Z1471⟩,⟨(R u113 Z2634 113),Z6859,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R (R Z7561 u88 88) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5432,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6272,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2871,Z7026,Z2871,Z2871⟩,⟨Z3614,(R Z7841 u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z888 u17 17) u26 26),(R (R Z5469 u36 36) u100 100),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2010,(R Z6362 u88 88),Z2010,Z2010⟩,⟨(R u49 Z2921 49),(R Z7083 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z258,Z3864,Z258,Z258⟩,⟨(R Z1075 u81 81),(R (R Z5717 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2218 108),Z6598,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3116 108),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z421 1),Z4900,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1341,Z5930,Z1341,Z1341⟩,⟨Z2478,(R Z6756 u82 82),Z2478,Z2478⟩,⟨(R u63 Z3266 63),Z7446,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z678,Z5218,Z678,Z678⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6168,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2718 49),Z6897,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3467,(R Z7711 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3724,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z953,Z5508,Z953,Z953⟩,⟨Z2064,Z6414,Z2064,Z2064⟩,⟨(R Z2986 u42 42),(R Z7122 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),Z4751,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1167,Z5752,Z1167,Z1167⟩,⟨Z2319,Z6668,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R Z7250 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5098,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1392,Z5992,Z1392,Z1392⟩,⟨(R u113 Z2527 113),(R Z6794 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),(R (R Z7513 u88 88) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z712,(R (R Z5258 u36 36) u100 100),Z712,Z712⟩,⟨(R Z1655 u94 94),(R Z6200 u82 82),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6920,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3524,Z7741,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z976,(R (R Z5621 u38 38) u102 102),Z976,Z976⟩,⟨(R u106 Z2113 106),Z6490,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3008 106),Z7157,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4809,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1200,(R (R Z5787 u36 36) u100 100),Z1200,Z1200⟩,⟨Z2358,Z6715,Z2358,Z2358⟩,⟨Z3208,(R Z7282 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5139 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1431 90),Z6042,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2572 113),(R Z6835 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,(R Z7532 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5279 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,(R Z6238 u88 88),Z1809,Z1809⟩,⟨(R u127 Z2834 127),(R Z6986 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3572,Z7819,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3828,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5674 u38 38) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u106 Z2172 106),Z6554,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3056 127),(R Z7181 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z383,Z4854,Z383,Z383⟩,⟨(R u90 Z1265 90),Z5824,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2398 u102 102),(R Z6737 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3249 127),(R Z7343 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5161 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,(R Z6114 u88 88),Z1492,Z1492⟩,⟨Z2656,Z6865,Z2656,Z2656⟩,⟨Z3417,(R (R Z7565 u88 88) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5440,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6290,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2878,(R Z7034 u116 116),Z2878,Z2878⟩,⟨Z3618,(R Z7852 u116 116),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32158 ok32158)
