import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s24953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301993364799516) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 1080956277062533160) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222141603906) (lf 127550597431391) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 113643749955258445145505848) (lf 972880879511175228) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1417355) (lf 13087719478) (lf 1417355) (lf 1417355)) (node (lf 102816619585683) (lf 11677925422) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398212635) (lf 9932996628) (lf 51133398212635) (lf 51133398212635)) (lf 8658067569)) (node (node (lf 1761431) (lf 1135020366734786638) (lf 1761431) (lf 1761431)) (node (lf 12953526455) (lf 16912449656) (lf 12953526455) (lf 12953526455)) (node (lf 7315693637) (lf 115454224400420) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 221199) (lf 1008885489422041104) (lf 221199) (lf 221199)) (node (lf 516143) (lf 891817740988891178) (lf 516143) (lf 516143)) (node (lf 16040911023) (lf 127555966140476) (lf 16040911023) (lf 16040911023)) (lf 3309929))) (node (node (node (lf 1204363) (lf 1134996726765027356) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468488) (lf 9297942734051098345516) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995625029) (lf 6789149491433807593480) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846250203) (lf 1098993765584617546) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745239183) (lf 963872585778118714) (lf 11745239183) (lf 11745239183)) (node (lf 3422855189) (lf 138550679928886) (lf 3422855189) (lf 3422855189)) (node (lf 68725987057693) (lf 81370035027988) (lf 68725987057693) (lf 68725987057693)) (lf 3187075)) (node (node (lf 14563844233) (lf 1008926176385433690) (lf 14563844233) (lf 14563844233)) (node (lf 138001394393259) (lf 9127321608) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040911015) (lf 11140628518) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 1826959) (lf 783712105122873372) (lf 1826959) (lf 1826959)) (node (lf 1153027620231119008) (lf 16376127604) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577896691) (lf 14093615186) (lf 16577896691) (lf 16577896691)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 878301994438541356) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695816810658) (lf 117659287601196) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1761367) (lf 801715505026449416) (lf 1761367) (lf 1761367)) (lf 139105067245757)) (node (node (lf 1187977) (lf 1080969474624847936) (lf 1187977) (lf 1187977)) (node (lf 1499191) (lf 138551351017536) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 11408850980) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227925)) (node (node (lf 6107389979) (lf 92368640737296) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 747678908379611156) (lf 8389107771) (lf 8389107771)) (node (lf 1080992019110461608) (lf 103365502009386) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490127)) (node (node (lf 12953329809) (lf 6715389554328785485864) (lf 12953329809) (lf 12953329809)) (node (lf 12027736546106338197510) (lf 101162318291000) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389566565) (lf 7969822200036403380274) (lf 8389566565) (lf 8389566565)) (lf 3408255))) (node (node (node (lf 22541129293829) (lf 1080971124496269356) (lf 22541129293829) (lf 22541129293829)) (node (lf 11142112669538808283150) (lf 8855256906177794457646) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798001593970114710) (lf 1044916484390027284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 115457138689183988937637950)) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 16107044948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925351) (lf 828760191729549348) (lf 1925351) (lf 1925351)) (lf 3309863)) (node (node (lf 10478164998020239958042) (lf 105562780467216) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139101174472891) (lf 1564708) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429788193594314408036) (lf 11945934898) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244381)) (node (node (lf 88859811120682653817520134) (lf 102265856147496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 1044943972181205062) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880279) (lf 8560136028093227171896) (lf 16577880279) (lf 16577880279)) (lf 13087408144)))) (node (node (node (node (lf 155655) (lf 878307490923020316) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 8855446054063609479208) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020456222074355730) (lf 666607516205088776) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615723) (lf 972880880853516348) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286289) (lf 1008906383028650038) (lf 1286289) (lf 1286289)) (node (lf 837769598262853778) (lf 9298167915131978907694) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 137453853434066) (lf 7969795161945964691476) (lf 137453853434066) (lf 137453853434066)) (lf 8658034785)) (node (node (lf 14429642887) (lf 119859854393428) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 8265123242996786741326) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 115454895603748) (lf 6778560549) (lf 6778560549)) (lf 3350935)) (node (node (lf 86441664369572614215221262) (lf 756690504942682140) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 12819333180) (lf 1564847) (lf 1564847)) (node (lf 62129856946281) (lf 14093533252) (lf 62129856946281) (lf 62129856946281)) (lf 3309933))) (node (node (node (lf 1597587) (lf 878304193193394216) (lf 1597587) (lf 1597587)) (node (lf 32438747488267) (lf 7084387488397454164012) (lf 32438747488267) (lf 32438747488267)) (node (lf 46734814781461) (lf 93467615510536) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 972892974407680082) (lf 2072701) (lf 2072701))) (node (node (lf 13892706439) (lf 1135009371618508858) (lf 13892706439) (lf 13892706439)) (node (lf 4094107669) (lf 9298023806540972556346) (lf 4094107669) (lf 4094107669)) (node (lf 794719) (lf 945837291782946836) (lf 794719) (lf 794719)) (lf 3285391)) (node (node (lf 14564139169) (lf 1080987068958376032) (lf 14564139169) (lf 14564139169)) (node (lf 7010609527555859234970) (lf 828737104602660872) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1908841) (lf 11140956198) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 4362346525) (lf 105563585773596) (lf 4362346525) (lf 4362346525)) (node (lf 614467) (lf 97862910771250) (lf 614467) (lf 614467)) (node (lf 16577880275) (lf 14496268376) (lf 16577880275) (lf 16577880275)) (lf 3473785))) (node (node (node (lf 4765048839) (lf 11544059948) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 138550008840236) (lf 1417261) (lf 1417261)) (node (lf 65426780905495) (lf 8560117987306438590472) (lf 65426780905495) (lf 65426780905495)) (lf 140754468946108)) (node (node (lf 3422724115) (lf 13825761358) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 105561170018368) (lf 65424633159703) (lf 65424633159703)) (node (lf 1153045214564909216) (lf 11945787428) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3391773)) (node (node (lf 14698127515) (lf 7084324422609508073488) (lf 14698127515) (lf 14698127515)) (node (lf 4362575917) (lf 801722103908155412) (lf 4362575917) (lf 4362575917)) (node (lf 1925227) (lf 118758665027626) (lf 1925227) (lf 1925227)) (lf 3227987)) (node (node (lf 319523) (lf 774711500521963560) (lf 319523) (lf 319523)) (node (lf 1035945575865442498) (lf 105015977803836) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 138554908754148) (lf 7969840214434912895026) (lf 138554908754148) (lf 138554908754148)) (lf 89619861889040))) (node (node (node (lf 11342520453) (lf 1135014320024813612) (lf 11342520453) (lf 11342520453)) (node (lf 131403384971431) (lf 8855274920576303972398) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526963769431) (lf 93468420816916) (lf 66526963769431) (lf 66526963769431)) (lf 2105567)) (node (node (lf 1946329093) (lf 983107) (lf 1946329093) (lf 1946329093)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (node (lf 1990891) (lf 1044932977064558628) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 103914386186389) (lf 117657408552976) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557073053) (lf 6375948324) (lf 106115557073053) (lf 106115557073053)) (node (lf 13429788193594314358828) (lf 134152364916786) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408225)) (node (node (lf 100616656707719) (lf 8265006128515753967656) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893165199) (lf 6376095818) (lf 13893165199) (lf 13893165199)) (node (lf 16577650871) (lf 101161244327992) (lf 16577650871) (lf 16577650871)) (lf 963859940119330832)))) (node (node (node (node (lf 1138821) (lf 107212853379100) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 1134999473396580392) (lf 101716168335497) (lf 101716168335497)) (node (lf 981902380672499858) (lf 801715503818375176) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255266875) (lf 115454895603780) (lf 8255266875) (lf 8255266875))) (node (node (lf 1417373) (lf 864793393975787578) (lf 1417373) (lf 1417373)) (node (lf 8929061901273685835922) (lf 105565330604086) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 828743699860488212) (lf 53332555817045) (lf 53332555817045)) (lf 8657838145)) (node (node (lf 14563860629) (lf 13087211604) (lf 14563860629) (lf 14563860629)) (node (lf 94902964506261946789871642) (lf 131949449314388) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047274535) (lf 1098997064119549988) (lf 7047274535) (lf 7047274535)) (lf 3473729)) (node (node (lf 1564833) (lf 94568469331996) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 13288333382) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1657395039200706664) (lf 884804) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3441009))) (node (node (node (lf 4630585349) (lf 92369916166184) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 105564659515436) (lf 102816082665643) (lf 102816082665643)) (node (lf 51133264076821) (lf 9127362568) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329235005) (lf 1098997064119582808) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1224996691971784712) (lf 927847087293972544) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7852204053) (lf 8265069188806141919290) (lf 7852204053) (lf 7852204053)) (node (lf 1843423) (lf 9003056024455457079316) (lf 1843423) (lf 1843423)) (lf 3211529)) (node (node (lf 972878685320429716) (lf 131952335061104) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9224227823600260169882) (lf 74773166637064) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642341) (lf 8560118003799113007142) (lf 66528037642341) (lf 66528037642341)) (lf 3195211)) (node (node (lf 6510092321) (lf 123155772080156) (lf 6510092321) (lf 6510092321)) (node (lf 1459221260487139394) (lf 105015709040696) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16309182643) (lf 15570108508) (lf 16309182643) (lf 16309182643)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 107213927120940) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723173) (lf 8265123224305089069100) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804250415315) (lf 9003056017858387312648) (lf 135804250415315) (lf 135804250415315)) (lf 1056887)) (node (node (lf 10403094675) (lf 688195) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 117661569302606) (lf 101717107957927) (lf 101717107957927)) (node (lf 942183) (lf 13288128548) (lf 942183) (lf 942183)) (lf 3473695)) (node (node (lf 14698111115) (lf 774698308798349328) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311917) (lf 891794096455729172) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040943787) (lf 134151828045866) (lf 16040943787) (lf 16040943787)) (lf 3490135)) (node (node (lf 1400995) (lf 774711502937882664) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 115455096930372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16913440996) (lf 7969939293626715226162) (lf 16913440996) (lf 16913440996)) (lf 123156241842243))) (node (node (node (lf 1171595) (lf 13087653934) (lf 1171595) (lf 1171595)) (node (lf 1071961176664260774) (lf 8265006131814288850990) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1549304248486510676) (lf 101165002326036) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 2056383)) (node (node (lf 10537312389) (lf 113260637093966) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 123159932829786) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990819) (lf 101159633616932) (lf 1990819) (lf 1990819)) (lf 3277107)) (node (node (lf 12684894365) (lf 9664659472) (lf 12684894365) (lf 12684894365)) (node (lf 864795044787617948) (lf 127550328922148) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7449731119) (lf 118759604551736) (lf 7449731119) (lf 7449731119)) (lf 3514795)) (node (node (lf 6715398561535624495238) (lf 117659019165736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1974479) (lf 1044950569250971730) (lf 1974479) (lf 1974479)) (node (lf 66528306077785) (lf 945857082992246840) (lf 66528306077785) (lf 66528306077785)) (lf 1080953530431176720)))) (node (node (node (node (lf 1138823) (lf 1008895937198424092) (lf 1138823) (lf 1138823)) (node (lf 101166412513416) (lf 95669054717996) (lf 101166412513416) (lf 101166412513416)) (node (lf 51133264076883) (lf 972852292208590856) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980599003) (lf 134148203970628) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 927843788759089210) (lf 3154255887) (lf 3154255887)) (node (lf 7852204083) (lf 12214501430) (lf 7852204083) (lf 7852204083)) (node (lf 51133398294557) (lf 7969840197942238478356) (lf 51133398294557) (lf 51133398294557)) (lf 17248952545)) (node (node (lf 10805747849) (lf 1080981569252753494) (lf 10805747849) (lf 10805747849)) (node (lf 103916399648939) (lf 105012487553032) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577798375) (lf 93469628776486) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 1826971) (lf 9297933718055750565916) (lf 1826971) (lf 1826971)) (node (lf 869299194305118368) (lf 14967046232) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852679251) (lf 13288439878) (lf 7852679251) (lf 7852679251)) (lf 3539313))) (node (node (node (lf 1122437) (lf 1134999476013858856) (lf 1122437) (lf 1122437)) (node (lf 129205167038635) (lf 864785694508711980) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045637) (lf 9127559176) (lf 64327672045637) (lf 64327672045637)) (lf 114852675792889672658288700)) (node (node (lf 1224996691971784712) (lf 981890282822516800) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7852040213) (lf 119859653066816) (lf 7852040213) (lf 7852040213)) (node (lf 1843297) (lf 828753594659684388) (lf 1843297) (lf 1843297)) (lf 3408145)) (node (node (lf 1269787) (lf 138551552344184) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 1044909887320743944) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506789404841) (lf 1098969576328691750) (lf 132506789404841) (lf 132506789404841)) (lf 3342667)) (node (node (lf 15100813469) (lf 8265069172313467502620) (lf 15100813469) (lf 15100813469)) (node (lf 11953940565910645915652) (lf 945857083193573432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389566579) (lf 134155988795496) (lf 8389566579) (lf 8389566579)) (lf 3441021))) (node (node (node (lf 13355901063) (lf 981891932693938220) (lf 13355901063) (lf 13355901063)) (node (lf 12617883818) (lf 9298167914032467279916) (lf 12617883818) (lf 12617883818)) (node (lf 9076798002144061571270) (lf 846758097832935444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007727)) (node (node (lf 14161207443) (lf 14631329882) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 138552290541646) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 753700) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 51131384569877) (lf 8264925050528321617936) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 1044916484390510612) (lf 8389107741) (lf 8389107741)) (node (lf 68726792478765) (lf 9002983978956046925866) (lf 68726792478765) (lf 68726792478765)) (lf 3359067)) (node (node (lf 1368103) (lf 100066832859176) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 7248535620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147447) (lf 9003056040948131495986) (lf 8121147447) (lf 8121147447)) (lf 819744752043212816))) (node (node (node (lf 11476885643) (lf 981891932828155950) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 113261375242286) (lf 3959873587) (lf 3959873587)) (node (lf 15034163414) (lf 115458653700116) (lf 15034163414) (lf 15034163414)) (lf 1958079)) (node (node (lf 5838921751) (lf 981897981551394894) (lf 5838921751) (lf 5838921751)) (node (lf 8120705081) (lf 15033368672) (lf 8120705081) (lf 8120705081)) (node (lf 7852597349) (lf 1098979471933243428) (lf 7852597349) (lf 7852597349)) (lf 3408183)) (node (node (lf 270359) (lf 79172890951696) (lf 270359) (lf 270359)) (node (lf 1135012671898615964) (lf 91265841053734) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16175194287) (lf 12617023548) (lf 16175194287) (lf 16175194287)) (lf 3260771)) (node (node (lf 8486322024707295297670) (lf 138549740404776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974417) (lf 118754504335448) (lf 1974417) (lf 1974417)) (node (lf 113643749955258445950943320) (lf 9002983986652628320312) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 878294296783290396))))) (node (node (node (node (node (lf 90117) (lf 837759151358033948) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 92367030485032) (lf 31338833174537) (lf 31338833174537)) (node (lf 102157552558725185994768402) (lf 666607514057605128) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 113643749955257345633878072) (lf 1098981670956597308) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11611021445) (lf 927848737836482614) (lf 11611021445) (lf 11611021445)) (node (lf 133603213631667) (lf 138550143057966) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 134150351650836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067553)) (node (node (lf 12282159251) (lf 1135020368882270286) (lf 12282159251) (lf 12282159251)) (node (lf 12416639145) (lf 963883575726997582) (lf 12416639145) (lf 12416639145)) (node (lf 7315693605) (lf 127550328700964) (lf 7315693605) (lf 7315693605)) (lf 3440955)) (node (node (lf 778267) (lf 6346436651858344083484) (lf 778267) (lf 778267)) (node (lf 1581247) (lf 93465736896554) (lf 1581247) (lf 1581247)) (node (lf 16040714415) (lf 12617351228) (lf 16040714415) (lf 16040714415)) (lf 3342697))) (node (node (node (lf 1335435) (lf 1135014318951071772) (lf 1335435) (lf 1335435)) (node (lf 127555698237576) (lf 100067101294636) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327672045651) (lf 6936723444023752441864) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846250171) (lf 118753430536266) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222795) (lf 981891933633462330) (lf 11745222795) (lf 11745222795)) (node (lf 7852154917) (lf 100063611879478) (lf 7852154917) (lf 7852154917)) (node (lf 68725718556701) (lf 1098959680724041748) (lf 68725718556701) (lf 68725718556701)) (lf 3219847)) (node (node (lf 14564139157) (lf 1080983770423492698) (lf 14564139157) (lf 14564139157)) (node (lf 102816351084699) (lf 12818907144) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 118758396592166) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 8191210140627507527822) (lf 9297942725255005323292) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1597507) (lf 16375513183) (lf 1597507) (lf 1597507)) (node (lf 16846332147) (lf 127557442535506) (lf 16846332147) (lf 16846332147)) (lf 3375481))) (node (node (node (lf 4764803079) (lf 837764099630121004) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 123156845821996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106587207) (lf 9002812823478508863496) (lf 48934106587207) (lf 48934106587207)) (lf 141304224719037)) (node (node (lf 1319057) (lf 105564055994432) (lf 1319057) (lf 1319057)) (node (lf 31339772796967) (lf 981890277923520576) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450662432) (lf 801734195516096548) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3277077)) (node (node (lf 10537361555) (lf 756683907872915472) (lf 10537361555) (lf 10537361555)) (node (lf 33539064438813) (lf 12819005460) (lf 33539064438813) (lf 33539064438813)) (node (lf 128108541542568) (lf 11409063978) (lf 128108541542568) (lf 128108541542568)) (lf 3539279)) (node (node (lf 15101075617) (lf 6862963506918730334248) (lf 15101075617) (lf 15101075617)) (node (lf 12027736550504384708614) (lf 103360468910140) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389566549) (lf 828760195219259442) (lf 8389566549) (lf 8389566549)) (lf 3473791))) (node (node (node (lf 1188959098322862084) (lf 94568939716652) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11142328850567594852366) (lf 819750797746552878) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1777753) (lf 81371108507668) (lf 1777753) (lf 1777753)) (lf 2105595)) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 983124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990887) (lf 846774590507466788) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 10478164998020038606868) (lf 8855301925681393827856) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 103916399599773) (lf 101161445556260) (lf 103916399599773) (lf 103916399599773)) (node (lf 13429734148749317144620) (lf 118759201898546) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3277149)) (node (node (lf 100617059377319) (lf 837761895305265192) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322920488879339945998) (lf 108858899685446) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880247) (lf 9002857885863061717048) (lf 16577880247) (lf 16577880247)) (lf 927831143100301328)))) (node (node (node (node (lf 155659) (lf 10940022812) (lf 155659) (lf 155659)) (node (lf 57728185999397) (lf 1008898683561574440) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953375891) (lf 9002677715489687502856) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615707) (lf 9002983988851651575868) (lf 8389615707) (lf 8389615707))) (node (node (lf 1417361) (lf 1008913531129298998) (lf 1417361) (lf 1417361)) (node (lf 1089973376620322978) (lf 1080959576134516782) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 122060489244826) (lf 8560090972305744085012) (lf 122060489244826) (lf 122060489244826)) (lf 8658034753)) (node (node (lf 14429905047) (lf 123158389325908) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 1080981565829988436) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443580645) (lf 1098993765584617508) (lf 16443580645) (lf 16443580645)) (lf 3375425)) (node (node (lf 1319067) (lf 8043537106642709839900) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 12617244732) (lf 1581121) (lf 1581121)) (node (lf 1657386792662171752) (lf 14496235588) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 11275624488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267570048622626) (lf 102266124582956) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327135158293) (lf 97865662087176) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732019293) (lf 9002984000946279481426) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 13892968591) (lf 1135014320964337722) (lf 13892968591) (lf 13892968591)) (node (lf 7852236857) (lf 12482936890) (lf 7852236857) (lf 7852236857)) (node (lf 778331) (lf 972858889547218964) (lf 778331) (lf 778331)) (lf 3293443)) (node (node (lf 14564139145) (lf 123158389522528) (lf 14564139145) (lf 14564139145)) (node (lf 9224227824150620029098) (lf 846751503112175624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642343) (lf 134151559610406) (lf 66528037642343) (lf 66528037642343)) (lf 3260743)) (node (node (lf 6509830173) (lf 864776895999770652) (lf 6509830173) (lf 6509830173)) (node (lf 680003) (lf 972875382422962226) (lf 680003) (lf 680003)) (node (lf 16577880243) (lf 127557845188696) (lf 16577880243) (lf 16577880243)) (lf 3506553))) (node (node (node (lf 9597689991) (lf 13087637548) (lf 9597689991) (lf 9597689991)) (node (lf 33538124898341) (lf 1008900880974118956) (lf 33538124898341) (lf 33538124898341)) (node (lf 103367511432038939215151126) (lf 8560136001704948105224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139105000128700)) (node (node (lf 5570207763) (lf 13826023502) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 1135012667535818816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843877) (lf 12348489764) (lf 843877) (lf 843877)) (lf 3490077)) (node (node (lf 12550627475) (lf 94567664025616) (lf 12550627475) (lf 12550627475)) (node (lf 4362575901) (lf 860288693830090772) (lf 4362575901) (lf 4362575901)) (node (lf 7315742795) (lf 11409260586) (lf 7315742795) (lf 7315742795)) (lf 3277139)) (node (node (lf 352291) (lf 7895981175048344272936) (lf 352291) (lf 352291)) (node (lf 963883583311200390) (lf 103361341546556) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16913441010) (lf 9002857882564526833714) (lf 16913441010) (lf 16913441010)) (lf 105564055560256))) (node (node (node (lf 11342585993) (lf 878301994572759086) (lf 11342585993) (lf 11342585993)) (node (lf 131403384971407) (lf 837765196256067630) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526963769429) (lf 6567806583544469602324) (lf 66526963769429) (lf 66526963769429)) (lf 2105535)) (node (node (lf 5704491029) (lf 1597560) (lf 5704491029) (lf 5704491029)) (node (lf 4362543159) (lf 131955757547606) (lf 4362543159) (lf 4362543159)) (node (lf 1925315) (lf 97863783039012) (lf 1925315) (lf 1925315)) (lf 3408175)) (node (node (lf 12684861595) (lf 119856431841296) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472877) (lf 115455096930340) (lf 139101174472877) (lf 139101174472877)) (node (lf 1957999) (lf 103366441533496) (lf 1957999) (lf 1957999)) (lf 3440993)) (node (node (lf 127005875314855) (lf 864783495485456424) (lf 127005875314855) (lf 127005875314855)) (node (lf 16040714383) (lf 7248535626) (lf 16040714383) (lf 16040714383)) (node (lf 1112522164304265398) (lf 1098979471933341752) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 981874338628845584)))) (node (node (node (node (lf 1204357) (lf 963859940924637212) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 6715398563727063498796) (lf 128105521160359) (lf 128105521160359)) (node (lf 1089988771729391762) (lf 828737101985251336) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255135803) (lf 1098993765584617540) (lf 8255135803) (lf 8255135803))) (node (node (lf 774704907479498884) (lf 878307492936286266) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 4094107699) (lf 864791189650931766) (lf 4094107699) (lf 4094107699)) (node (lf 68725987057755) (lf 828743701471100948) (lf 68725987057755) (lf 68725987057755)) (lf 17249050865)) (node (node (lf 12416376969) (lf 138551552344148) (lf 12416376969) (lf 12416376969)) (node (lf 94905178124558541550665770) (lf 8265123247394833252438) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7986798663) (lf 127550597431332) (lf 7986798663) (lf 7986798663)) (lf 3506497)) (node (node (lf 1269911) (lf 774704903452196892) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705601568) (lf 14093639762) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194345) (lf 16375513156) (lf 16175194345) (lf 16175194345)) (lf 3457393))) (node (node (node (lf 2483200005) (lf 107213658685480) (lf 2483200005) (lf 2483200005)) (node (lf 96218878664843) (lf 864785692092792876) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327403610181) (lf 9127411720) (lf 64327403610181) (lf 64327403610181)) (lf 68726792364093)) (node (node (lf 1224996691971784712) (lf 105564055699520) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 4093943829) (lf 113262583201856) (lf 4093943829) (lf 4093943829)) (node (lf 1827035) (lf 1098959680724369428) (lf 1827035) (lf 1827035)) (lf 3293449)) (node (node (lf 972878684649324680) (lf 131954482544752) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1548349) (lf 945830694914506760) (lf 1548349) (lf 1548349)) (node (lf 66528037642281) (lf 846767993974652966) (lf 66528037642281) (lf 66528037642281)) (lf 3244363)) (node (node (lf 1319069) (lf 131951865233436) (lf 1319069) (lf 1319069)) (node (lf 1459212463387459588) (lf 101161445654584) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9224480056519836713138) (lf 884828) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 963864889196724268) (lf 11208351879) (lf 11208351879)) (node (lf 1351112876580225060) (lf 9298140892434703007788) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 119311441748119) (lf 765693303332306964) (lf 119311441748119) (lf 119311441748119)) (lf 1056879)) (node (node (lf 12013707411) (lf 1597524) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 123159127523406) (lf 101717107957911) (lf 101717107957911)) (node (lf 942187) (lf 606244) (lf 942187) (lf 942187)) (lf 3490079)) (node (node (lf 14698373275) (lf 9297933711458680799248) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 945837291984273428) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250155) (lf 9002812842170206535722) (lf 16846250155) (lf 16846250155)) (lf 3178841)) (node (node (lf 1466531) (lf 9297933724652820332584) (lf 1466531) (lf 1466531)) (node (lf 50033081278475) (lf 118753631862852) (lf 50033081278475) (lf 50033081278475)) (node (lf 2023543) (lf 972875382221635634) (lf 2023543) (lf 2023543)) (lf 138549404860483))) (node (node (node (lf 1269899) (lf 927848737299611694) (lf 1269899) (lf 1269899)) (node (lf 1071961176664260750) (lf 8855301942174068244526) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549304248956297302) (lf 103364025614356) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 2023663)) (node (node (lf 85771907383428) (lf 113262784577614) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023607) (lf 131956025983066) (lf 66524816023607) (lf 66524816023607)) (node (lf 1597603) (lf 972878680487821348) (lf 1597603) (lf 1597603)) (lf 3375413)) (node (node (lf 12684861589) (lf 138548129792016) (lf 12684861589) (lf 12684861589)) (node (lf 1135012671898730668) (lf 7248535588) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16175194347) (lf 127555697705016) (lf 16175194347) (lf 16175194347)) (lf 3539297)) (node (node (lf 8486322024707362447522) (lf 123156577386536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695889) (lf 115455969452114) (lf 1695889) (lf 1695889)) (node (lf 66528306077753) (lf 9002956965054864048184) (lf 66528306077753) (lf 66528306077753)) (lf 89619862323216)))) (node (node (node (node (lf 1204359) (lf 1008913529384468508) (lf 1204359) (lf 1204359)) (node (lf 127555698237606) (lf 7895990184446622285868) (lf 127555698237606) (lf 127555698237606)) (node (lf 48933972369477) (lf 1044909887320260616) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980598971) (lf 127550597431364) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 927848738104918074) (lf 5301739535) (lf 5301739535)) (node (lf 4094058533) (lf 123157516910646) (lf 4094058533) (lf 4094058533)) (node (lf 68725718605853) (lf 9002857866071852417044) (lf 68725718605853) (lf 68725718605853)) (lf 17248952513)) (node (node (lf 12416458901) (lf 1135024764781297750) (lf 12416458901) (lf 12416458901)) (node (lf 103916399648923) (lf 74773166325768) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638257863) (lf 97867675353126) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 1237135) (lf 7084333436405832597532) (lf 1237135) (lf 1237135)) (node (lf 1153027620231151800) (lf 1564764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986896979) (lf 14496235594) (lf 7986896979) (lf 7986896979)) (lf 3539315))) (node (node (node (lf 10000343173) (lf 1135014319756378152) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649227) (lf 9298023798844391161900) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 127552476479496) (lf 51132995510293) (lf 51132995510293)) (lf 114852675792889672121417788)) (node (node (lf 149535729000456) (lf 981891934036115520) (lf 149535729000456) (lf 149535729000456)) (node (lf 11363716799950966112292) (lf 123158187999296) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12987084341976450695256) (lf 846767993437601828) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3457297)) (node (node (lf 3959660571) (lf 6420169578360718196752) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 105012488142856) (lf 68723839311931) (lf 68723839311931)) (node (lf 132506789388457) (lf 9003056034351061729318) (lf 132506789388457) (lf 132506789388457)) (lf 3359055)) (node (node (lf 1319057) (lf 963856087936303132) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 972878680957845560) (lf 1630279) (lf 1630279)) (node (lf 68727597867093) (lf 16375513196) (lf 68727597867093) (lf 68727597867093)) (lf 3539325))) (node (node (node (lf 13356032135) (lf 1008900885470511148) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 1080958476622889004) (lf 1433647) (lf 1433647)) (node (lf 8191327264458147414166) (lf 81368424153108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007711)) (node (node (lf 12013756563) (lf 15033172003) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 14362001492) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 15570108452) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 10478020867438799962132) (lf 9297942718657935556624) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570745373) (lf 105013293449236) (lf 68723570745373) (lf 68723570745373)) (node (lf 68727060930661) (lf 1098971775352143914) (lf 68727060930661) (lf 68727060930661)) (lf 3391835)) (node (node (lf 30239724216359) (lf 819747496795750440) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519691862294538) (lf 108858027098182) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896983) (lf 1098976173398786098) (lf 7986896983) (lf 7986896983)) (lf 837759150552727568))) (node (node (node (lf 11611021451) (lf 1008913530592428078) (lf 11611021451) (lf 11611021451)) (node (lf 3959840787) (lf 11677630510) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 118757188632596) (lf 1794139) (lf 1794139)) (lf 9445859000902036996286)) (node (node (lf 1237139) (lf 1008919577168183374) (lf 1237139) (lf 1237139)) (node (lf 8120639529) (lf 138553498501216) (lf 8120639529) (lf 8120639529)) (node (lf 7047258181) (lf 972880879511109668) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 270351) (lf 1134986279256752144) (lf 270351) (lf 270351)) (node (lf 532543) (lf 972868785353195558) (lf 532543) (lf 532543)) (node (lf 16040943823) (lf 115461338054716) (lf 16040943823) (lf 16040943823)) (lf 3309923)) (node (node (lf 1384489) (lf 927833887852838952) (lf 1384489) (lf 1384489)) (node (lf 131956429406352) (lf 127550328922204) (lf 131956429406352) (lf 131956429406352)) (node (lf 113643749955258445950943288) (lf 1098979471933538360) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 774708756574732316))))) (node (node (node (node (node (lf 155653) (lf 878304192388087836) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 1134999473396285480) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438002440724053245970) (lf 81372987424776) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2056315) (lf 972880879511224380) (lf 2056315) (lf 2056315))) (node (node (lf 1187973) (lf 107214598209590) (lf 1187973) (lf 1187973)) (node (lf 133602945163411) (lf 8855446057362144362542) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357895706) (lf 6936777493816350752788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658067521)) (node (node (lf 14429642899) (lf 117658683621460) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 1008919572671791182) (lf 12953526441) (lf 12953526441)) (node (lf 7852564549) (lf 7248314404) (lf 7852564549) (lf 7852564549)) (lf 3506491)) (node (node (lf 188431) (lf 7084306414808068325404) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 12819251250) (lf 1564859) (lf 1564859)) (node (lf 8855513644349823500462) (lf 134153036005436) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178861))) (node (node (node (lf 1597579) (lf 774711505823563816) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 819749695819005996) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 8560036922513145774088) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846119099) (lf 1098997064119550026) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706443) (lf 1008908582051905594) (lf 13892706443) (lf 13892706443)) (node (lf 7852154901) (lf 105565599039546) (lf 7852154901) (lf 7852154901)) (node (lf 12839492374438441861204) (lf 972858889278668820) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3227907)) (node (node (lf 12416458889) (lf 1135026963804553306) (lf 12416458889) (lf 12416458889)) (node (lf 138001260109995) (lf 9127583752) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 11140825126) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 1318945) (lf 102265050841116) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 860288695843356722) (lf 565315) (lf 565315)) (node (lf 16443662547) (lf 14093746258) (lf 16443662547) (lf 16443662547)) (lf 3424633))) (node (node (node (lf 2617434119) (lf 878304193461829676) (lf 2617434119) (lf 2617434119)) (node (lf 8633913990596238000266) (lf 131952938975276) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 65426915254343) (lf 6936804508817045258248) (lf 65426915254343) (lf 65426915254343)) (lf 140754468946164)) (node (node (lf 1204243) (lf 1135012670153392192) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 1008911876090396736) (lf 30239992635415) (lf 30239992635415)) (node (lf 17248821465) (lf 93463454760996) (lf 17248821465) (lf 17248821465)) (lf 3326229)) (node (node (lf 10537361547) (lf 756683910288834576) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860077) (lf 9932890132) (lf 68723570860077) (lf 68723570860077)) (node (lf 131957033582760) (lf 108863060230186) (lf 131957033582760) (lf 131957033582760)) (lf 3162451)) (node (node (lf 1335331) (lf 7084324435803647606824) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 891816086688284732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 112434676557187077582389332) (lf 9002839868166017318962) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3506559))) (node (node (node (lf 1188972292462395396) (lf 107213927415852) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11142328850567594819598) (lf 102266258800686) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332287348821) (lf 1098959680723779604) (lf 53332287348821) (lf 53332287348821)) (lf 2105591)) (node (node (lf 1946329107) (lf 16107724912) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651826838) (lf 16912449620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892547) (lf 97861098684452) (lf 1892547) (lf 1892547)) (lf 3326251)) (node (node (lf 10478164998020239958036) (lf 113259361976336) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 139100906021037) (lf 6375899172) (lf 139100906021037) (lf 139100906021037)) (node (lf 13429788193594314407980) (lf 127555295051826) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3318163)) (node (node (lf 96218610196615) (lf 105564391079976) (lf 96218610196615) (lf 96218610196615)) (node (lf 12322920488879339913230) (lf 115455096930378) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577781975) (lf 945857082321043512) (lf 16577781975) (lf 16577781975)) (lf 89619862028304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087506460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 9298167911833444024360) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605092909203) (lf 747672307484622856) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615675) (lf 1098981670956793916) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286277) (lf 107214598504502) (lf 1286277) (lf 1286277)) (node (lf 1089971177395601554) (lf 9298239972726016966702) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1126021967331868826) (lf 801722104780570644) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 8657969249)) (node (node (lf 10134659209) (lf 131952334995540) (lf 10134659209) (lf 10134659209)) (node (lf 32439015923739) (lf 1008926169741606996) (lf 32439015923739) (lf 32439015923739)) (node (lf 16376463589) (lf 118753430536228) (lf 16376463589) (lf 16376463589)) (lf 3408193)) (node (node (lf 1319063) (lf 8264898035527627112476) (lf 1319063) (lf 1319063)) (node (lf 11806208975238779568160) (lf 1564740) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1657395039200723052) (lf 753732) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3375473))) (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 837764094328520748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133264076869) (lf 101164197019656) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329366109) (lf 1098993765584699474) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7600842263877932630150) (lf 12886237248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825508373) (lf 131953878499386) (lf 3825508373) (lf 3825508373)) (node (lf 778327) (lf 9002983966861419020308) (lf 778327) (lf 778327)) (lf 3318163)) (node (node (lf 828750302433935496) (lf 1135030262339436640) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227824150620029082) (lf 105012487815176) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 62129454243881) (lf 6936777503711955402790) (lf 62129454243881) (lf 62129454243881)) (lf 3293511)) (node (node (lf 4362346513) (lf 10469670940) (lf 4362346513) (lf 4362346513)) (node (lf 1630403) (lf 97862910967858) (lf 1630403) (lf 1630403)) (node (lf 16846315731) (lf 14496399448) (lf 16846315731) (lf 16846315731)) (lf 3539321))) (node (node (node (lf 10134560903) (lf 927836092177694764) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 1080958476085788716) (lf 59926403964965) (lf 59926403964965)) (node (lf 103367511432038939215052822) (lf 1098953083654275080) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 140754468896956)) (node (node (lf 5570453523) (lf 688163) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 8855446067257749012544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 12616957988) (lf 876645) (lf 876645)) (lf 3522845)) (node (node (lf 14698111123) (lf 774698306382430224) (lf 14698111123) (lf 14698111123)) (node (lf 8389140541) (lf 828743701672427540) (lf 8389140541) (lf 8389140541)) (node (lf 7315742763) (lf 127554758180906) (lf 7315742763) (lf 7315742763)) (lf 3408215)) (node (node (lf 417827) (lf 8264916056523206393896) (lf 417827) (lf 417827)) (node (lf 1035941177349128326) (lf 108858027065412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443654372) (lf 1098976173398458418) (lf 16443654372) (lf 16443654372)) (lf 117658683621443))) (node (node (node (lf 756683911430455428) (lf 878304193596047406) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 9297996778346138517550) (lf 131403384938639) (lf 131403384938639)) (node (lf 12691900407449987498068) (lf 9002776801278559600660) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 2056439)) (node (node (lf 10182981046450943836164) (lf 16912769148) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3825655849) (lf 14362280022) (lf 3825655849) (lf 3825655849)) (node (lf 1925283) (lf 1098976173398310948) (lf 1925283) (lf 1925283)) (lf 3457327)) (node (node (lf 10805813397) (lf 123154966773776) (lf 10805813397) (lf 10805813397)) (node (lf 139101174472861) (lf 118753631862820) (lf 139101174472861) (lf 139101174472861)) (node (lf 7584211023) (lf 12348588088) (lf 7584211023) (lf 7584211023)) (lf 3473761)) (node (node (lf 100617059360903) (lf 113260972589096) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998018190) (lf 972892974609006674) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528440295513) (lf 972878680487968824) (lf 66528440295513) (lf 66528440295513)) (lf 981891930814890000)))) (node (node (node (node (lf 1335429) (lf 981874339434151964) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 6862972516317008347180) (lf 128104447402121) (lf 128104447402121)) (node (lf 1089990970752647314) (lf 846751500763168776) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599027) (lf 118753430536260) (lf 16980599027) (lf 16980599027))) (node (node (lf 1171471) (lf 12483584058) (lf 1171471) (lf 1171471)) (node (lf 3825623077) (lf 864791192066850870) (lf 3825623077) (lf 3825623077)) (node (lf 53332555816989) (lf 828743702544842772) (lf 53332555816989) (lf 53332555816989)) (lf 17249050849)) (node (node (lf 14563860617) (lf 981902379597906006) (lf 14563860617) (lf 14563860617)) (node (lf 94905178124558541550665754) (lf 1080987063925211232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 1099005860212703268) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 1269903) (lf 8043555121041219354652) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705568800) (lf 14497079384) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 17248952553) (lf 118760544075846) (lf 17248952553) (lf 17248952553)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 981891932425502760) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 8265006130714777223212) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972254741) (lf 115457848393736) (lf 48933972254741) (lf 48933972254741)) (lf 114852675792889672658419804)) (node (node (lf 149534722342920) (lf 107215269298240) (lf 149534722342920) (lf 149534722342920)) (node (lf 7852236837) (lf 12885590080) (lf 7852236837) (lf 7852236837)) (node (lf 1827031) (lf 11140382756) (lf 1827031) (lf 1827031)) (lf 3326217)) (node (node (lf 972878685320429704) (lf 1135039058432458864) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4362575931) (lf 972852292678778888) (lf 4362575931) (lf 4362575931)) (node (lf 13282160193960349040680) (lf 8560136018197622521894) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260747)) (node (node (lf 10805813393) (lf 10469965852) (lf 10805813393) (lf 10805813393)) (node (lf 1459221259480481796) (lf 891813887665029176) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2007157) (lf 16375513180) (lf 2007157) (lf 2007157)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 963877534184423468) (lf 13355835527) (lf 13355835527)) (node (lf 1351139265865949226) (lf 8855446056262632734764) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 135804250415303) (lf 9932406804) (lf 135804250415303) (lf 135804250415303)) (lf 1056863)) (node (node (lf 14161191059) (lf 14362894422) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 131955220676686) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 14093533220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847)) (node (node (lf 8043618171440365453450) (lf 7084333429808762830864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094009373) (lf 972858889748545556) (lf 4094009373) (lf 4094009373)) (node (lf 137454927306922) (lf 7969822195638356869162) (lf 137454927306922) (lf 137454927306922)) (lf 3211609)) (node (node (lf 3020234789) (lf 95668786282536) (lf 3020234789) (lf 3020234789)) (node (lf 12175328519692063694914) (lf 6376095812) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121147507) (lf 9002983983354093436978) (lf 8121147507) (lf 8121147507)) (lf 734172510832263184))) (node (node (node (lf 1400971) (lf 107214061338670) (lf 1400971) (lf 1400971)) (node (lf 1071961176664227982) (lf 864786794020339758) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248956297300) (lf 9932668948) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 2023615)) (node (node (lf 1237015) (lf 963883580894396494) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 14630715482) (lf 66524279136297) (lf 66524279136297)) (node (lf 8929278100447367282850) (lf 1044936275599491108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424565)) (node (node (lf 846764701413228692) (lf 963849490866536464) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1135012671898730652) (lf 12819152934) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16175194343) (lf 12348915768) (lf 16175194343) (lf 16175194343)) (lf 3162467)) (node (node (lf 8486285992611741450374) (lf 131952670539816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1974497) (lf 118753631895640) (lf 1974497) (lf 1974497)) (node (lf 66528305946681) (lf 972878680756518968) (lf 66528305946681) (lf 66528305946681)) (lf 1134996725959720976)))) (node (node (node (node (lf 1335431) (lf 1080953531236483100) (lf 1335431) (lf 1335431)) (node (lf 127554691580040) (lf 8264925065921484406828) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327403610195) (lf 1098953083654012936) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315739) (lf 9002956972751445442630) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301985295) (lf 102265520816186) (lf 5301985295) (lf 5301985295)) (node (lf 4094058517) (lf 131953610063926) (lf 4094058517) (lf 4094058517)) (node (lf 68725987057749) (lf 945837291111743508) (lf 68725987057749) (lf 68725987057749)) (lf 17248821441)) (node (node (lf 14563942549) (lf 1135024766928781398) (lf 14563942549) (lf 14563942549)) (node (lf 138001394393267) (lf 747672311309844488) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638257831) (lf 101166210285606) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 1564823) (lf 95667980976156) (lf 1564823) (lf 1564823)) (node (lf 9445602264933595545760) (lf 15570821224) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7718199347) (lf 16375513162) (lf 7718199347) (lf 7718199347)) (lf 3277173))) (node (node (node (lf 1220741) (lf 878297596391964716) (lf 1220741) (lf 1220741)) (node (lf 129205167055019) (lf 113261241024556) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 9127690248) (lf 64327672045589) (lf 64327672045589)) (lf 114852565098911132447113276)) (node (node (lf 1187983) (lf 1008911880586788928) (lf 1187983) (lf 1187983)) (node (lf 11363716799950966112276) (lf 131954281152576) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12986944728738600517664) (lf 1044926379994693668) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490065)) (node (node (lf 6107144219) (lf 85771570872336) (lf 6107144219) (lf 6107144219)) (node (lf 4094124077) (lf 74774039224328) (lf 4094124077) (lf 4094124077)) (node (lf 131957033582820) (lf 97867943788586) (lf 131957033582820) (lf 131957033582820)) (lf 3408207)) (node (node (lf 1581217) (lf 1008892084881096732) (lf 1581217) (lf 1581217)) (node (lf 12027736550504854511682) (lf 101161445851192) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389599349) (lf 6936804531906789441586) (lf 8389599349) (lf 8389599349)) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 1008913530458210348) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 7084369475098456277038) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571222) (lf 945837291111481364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007679)) (node (node (lf 14161240211) (lf 15033720928) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 14630469716) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 884772) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 10478164982626875818004) (lf 100065222246416) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115557187757) (lf 81371108990996) (lf 106115557187757) (lf 106115557187757)) (node (lf 68727060930605) (lf 101167015591986) (lf 68727060930605) (lf 68727060930605)) (lf 3490139)) (node (node (lf 56628003282983) (lf 7896026211044618059816) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385788735498) (lf 972886377539240006) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896951) (lf 846777889579302968) (lf 7986896951) (lf 7986896951)) (lf 864780748316999696))) (node (node (node (lf 1187979) (lf 878304194132918326) (lf 1187979) (lf 1187979)) (node (lf 7718002739) (lf 117659421818926) (lf 7718002739) (lf 7718002739)) (node (lf 51133398278219) (lf 9932865556) (lf 51133398278219) (lf 51133398278219)) (lf 2105473)) (node (node (lf 1237127) (lf 1008919579315667022) (lf 1237127) (lf 1237127)) (node (lf 66524816023593) (lf 16107110512) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047258149) (lf 1044938474622779428) (lf 7047258149) (lf 7047258149)) (lf 3522871)) (node (node (lf 778273) (lf 8265105194513416765456) (lf 778273) (lf 778273)) (node (lf 516155) (lf 91266713640998) (lf 516155) (lf 516155)) (node (lf 16040943791) (lf 118759872987196) (lf 16040943791) (lf 16040943791)) (lf 3342691)) (node (node (lf 31338833174565) (lf 981877083783987240) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728595) (lf 7248535644) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 1044936275868319800) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878296495806578716))))) (node (node (node (node (node (lf 90119) (lf 864780749122306076) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 8265123222106065813544) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020455122562727954) (lf 6567707497755597504520) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615731) (lf 9002956967253887303740) (lf 8389615731) (lf 8389615731))) (node (node (lf 11611119761) (lf 981891933365026870) (lf 11611119761) (lf 11611119761)) (node (lf 133603213598867) (lf 1008901982096457774) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855771) (lf 801722102096216084) (lf 138003407855771) (lf 138003407855771)) (lf 8658034801)) (node (node (lf 12282159239) (lf 117660831105108) (lf 12282159239) (lf 12282159239)) (node (lf 105565532897448) (lf 8043744299713359953998) (lf 105565532897448) (lf 105565532897448)) (node (lf 7852564517) (lf 134148203773988) (lf 7852564517) (lf 7852564517)) (lf 3522875)) (node (node (lf 778263) (lf 92369446043676) (lf 778263) (lf 778263)) (node (lf 1564855) (lf 12819300408) (lf 1564855) (lf 1564855)) (node (lf 1974385) (lf 13288128580) (lf 1974385) (lf 1974385)) (lf 3244397))) (node (node (node (lf 1335443) (lf 837761900606865448) (lf 1335443) (lf 1335443)) (node (lf 32438747504683) (lf 8264961094718503436332) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158341) (lf 9002758780282980319240) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298289549712696230074) (lf 134148203970634) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222791) (lf 1008913531397734458) (lf 11745222791) (lf 11745222791)) (node (lf 4094107685) (lf 864793388674187322) (lf 4094107685) (lf 4094107685)) (node (lf 12839492372788973043740) (lf 7969939277134040809492) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3252619)) (node (node (lf 14563942537) (lf 1135026965952036954) (lf 14563942537) (lf 14563942537)) (node (lf 138001260109979) (lf 801715506838388744) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 127554489745446) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 2214830097) (lf 9297996768450533867548) (lf 2214830097) (lf 2214830097)) (node (lf 581699) (lf 828760194346844210) (lf 581699) (lf 581699)) (node (lf 16443662515) (lf 134154512400466) (lf 16443662515) (lf 16443662515)) (lf 3449251))) (node (node (node (lf 4764917767) (lf 864785697394393132) (lf 4764917767) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 11543707692) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106488855) (lf 7969822176946659196936) (lf 48934106488855) (lf 48934106488855)) (lf 1153060609606975676)) (node (node (lf 1812111379) (lf 1135014321366990912) (lf 1812111379) (lf 1812111379)) (node (lf 65424633258023) (lf 1080969471202066496) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101272225) (lf 1098971775351734308) (lf 15101272225) (lf 15101272225)) (lf 3375389)) (node (node (lf 12550643867) (lf 6715389541134645952528) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 860285395295158292) (lf 68723570860061) (lf 68723570860061)) (node (lf 131957033566376) (lf 115460130095146) (lf 131957033566376) (lf 131957033566376)) (lf 3195219)) (node (node (lf 303139) (lf 94569274638376) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 972880879981101116) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554908754148) (lf 846774591044419634) (lf 138554908754148) (lf 138554908754148)) (lf 3539327))) (node (node (node (lf 11342520455) (lf 1135001675037114412) (lf 11342520455) (lf 11342520455)) (node (lf 96218744414351) (lf 8264979110216524578862) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426882133) (lf 91269397528596) (lf 66526426882133) (lf 66526426882133)) (lf 2105583)) (node (node (lf 5704425491) (lf 983075) (lf 5704425491) (lf 5704425491)) (node (lf 9076653868811560468630) (lf 119861129461846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892515) (lf 972875381952888868) (lf 1892515) (lf 1892515)) (lf 3391789)) (node (node (lf 10537361557) (lf 9664364560) (lf 10537361557) (lf 10537361557)) (node (lf 139100906021021) (lf 108858027065380) (lf 139100906021021) (lf 139100906021021)) (node (lf 13429788191944845590572) (lf 11946262578) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375457)) (node (node (lf 127005338443943) (lf 864783493069537320) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040714439) (lf 118753631862858) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 972878680487919672) (lf 16577781943) (lf 16577781943)) (lf 107212048072720)))) (node (node (node (node (lf 1106053) (lf 927831143905607708) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 1080956277599633448) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970954113218) (lf 9127100424) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332411) (lf 972892974139195460) (lf 8255332411) (lf 8255332411))) (node (node (lf 1417349) (lf 1135014320695902262) (lf 1417349) (lf 1417349)) (node (lf 1089973376418857106) (lf 1135002771931463726) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 137453853434010) (lf 9002812830075578630164) (lf 137453853434010) (lf 137453853434010)) (lf 8657969217)) (node (node (lf 12416376981) (lf 131954482479188) (lf 12416376981) (lf 12416376981)) (node (lf 67623924949035) (lf 1135030259721961556) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274567) (lf 1044953867785797668) (lf 7047274567) (lf 7047274567)) (lf 3440961)) (node (node (lf 1319055) (lf 756690507358601244) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705601592) (lf 778308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1657395039200723048) (lf 15570108484) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3408241))) (node (node (node (lf 2483101701) (lf 927848736896958504) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 9297996777246626889772) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672078421) (lf 103363220307976) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329366077) (lf 118754504310872) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (node (lf 7852204069) (lf 12483231802) (lf 7852204069) (lf 7852204069)) (node (lf 778319) (lf 1098959680724238356) (lf 778319) (lf 778319)) (lf 3178761)) (node (node (lf 972865490509791368) (lf 1135030264486920288) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9224227824150619963546) (lf 74773166587912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66527500754985) (lf 9002812839971183280166) (lf 66527500754985) (lf 66527500754985)) (lf 3162443)) (node (node (lf 6509830161) (lf 117658213859356) (lf 6509830161) (lf 6509830161)) (node (lf 1728707) (lf 105015306715186) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 134154915053656) (lf 16846315699) (lf 16846315699)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 94568939421740) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723179) (lf 94566053740588) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311441748167) (lf 8560262102494514708488) (lf 119311441748167) (lf 119311441748167)) (lf 1056891)) (node (node (lf 10134659219) (lf 1335380) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 13825114190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942181) (lf 557092) (lf 942181) (lf 942181)) (lf 3359007)) (node (node (lf 12550627467) (lf 8264916043329066860560) (lf 12550627467) (lf 12550627467)) (node (lf 35738221912093) (lf 81370236354580) (lf 35738221912093) (lf 35738221912093)) (node (lf 7181262891) (lf 11409391658) (lf 7181262891) (lf 7181262891)) (lf 3424599)) (node (node (lf 1368227) (lf 8855211866882985787432) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 6375948356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138554908754148) (lf 972875381953085490) (lf 138554908754148) (lf 138554908754148)) (lf 119859854393379))) (node (node (node (lf 5033517067) (lf 11678277678) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 105564793733166) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1549291054346977364) (lf 97866467393556) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2056431)) (node (node (lf 10537312403) (lf 16913031292) (lf 10537312403) (lf 10537312403)) (node (lf 8120639543) (lf 138552827412566) (lf 8120639543) (lf 8120639543)) (node (lf 1990851) (lf 846777889042399268) (lf 1990851) (lf 1990851)) (lf 3506479)) (node (node (lf 103914654638229) (lf 131951059927056) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905906333) (lf 6376095780) (lf 139100905906333) (lf 139100905906333)) (node (lf 7584210991) (lf 108863999754296) (lf 7584210991) (lf 7584210991)) (lf 3490145)) (node (node (lf 127005875364007) (lf 11274977320) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843407) (lf 115455097012306) (lf 1843407) (lf 1843407)) (node (lf 66528440295481) (lf 7969939296925250109496) (lf 66528440295481) (lf 66528440295481)) (lf 1008895936393117712)))) (node (node (node (node (lf 1597573) (lf 981891931620196380) (lf 1597573) (lf 1597573)) (node (lf 128105521160329) (lf 7084333445201925619756) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929206034056095482002) (lf 74771354386440) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 1098997064119550020) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140973575) (lf 13087752250) (lf 1140973575) (lf 1140973575)) (node (lf 3825623061) (lf 113261912113206) (lf 3825623061) (lf 3825623061)) (node (lf 68725718605909) (lf 9002839851673342902292) (lf 68725718605909) (lf 68725718605909)) (lf 17249050817)) (node (node (lf 14564139159) (lf 1008923977362178134) (lf 14564139159) (lf 14564139159)) (node (lf 94905178124558541550600218) (lf 666607518017028104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040927463) (lf 134148204101668) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 1564827) (lf 8264916049926136627228) (lf 1564827) (lf 1564827)) (node (lf 141300197728441) (lf 14496292952) (lf 141300197728441) (lf 141300197728441)) (node (lf 140753663541480) (lf 127556637229126) (lf 140753663541480) (lf 140753663541480)) (lf 3506545))) (node (node (node (lf 4630814725) (lf 1080971124227833896) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431499) (lf 8855301941074556616748) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327403610133) (lf 118756383326216) (lf 64327403610133) (lf 64327403610133)) (lf 114852675792889672658419772)) (node (node (lf 149535729000462) (lf 963875884313002048) (lf 149535729000462) (lf 149535729000462)) (node (lf 7852236821) (lf 117660629778496) (lf 7852236821) (lf 7852236821)) (node (lf 1827023) (lf 801731996492808228) (lf 1827023) (lf 1827023)) (lf 3375377)) (node (node (lf 972878685320413320) (lf 138549404860536) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738222026797) (lf 74773166784520) (lf 35738222026797) (lf 35738222026797)) (node (lf 13282196222757368004648) (lf 9002857875967457067046) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3293515)) (node (node (lf 12953329821) (lf 138548935098396) (lf 12953329821) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 101161445703736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727329415253) (lf 15570141288) (lf 68727329415253) (lf 68727329415253)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 981879287706239020) (lf 11208417415) (lf 11208417415)) (node (lf 12684992683) (lf 1008900882584829996) (lf 12684992683) (lf 12684992683)) (node (lf 135804116164759) (lf 801722100888141844) (lf 135804116164759) (lf 135804116164759)) (lf 1007735)) (node (node (lf 12013723795) (lf 14631067738) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 13825409102) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 14496235556) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 1286173) (lf 95667175669776) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 81370236551188) (lf 8389107757) (lf 8389107757)) (node (lf 68727060930667) (lf 972870984175124522) (lf 68727060930667) (lf 68727060930667)) (lf 3277145)) (node (node (lf 88255274378863047984037892) (lf 7084369471799921393704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175256455500754599946) (lf 127550328922180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147479) (lf 1098976173398655026) (lf 8121147479) (lf 8121147479)) (lf 774708755769425936))) (node (node (node (lf 11476787339) (lf 963877534318641198) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 9298023799943902789678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101272279) (lf 108861583835156) (lf 15101272279) (lf 15101272279)) (lf 1958111)) (node (node (lf 3691175955) (lf 963883583041880142) (lf 3691175955) (lf 3691175955)) (node (lf 4362543145) (lf 131956428636256) (lf 4362543145) (lf 4362543145)) (node (lf 7315726437) (lf 101162317971492) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 270363) (lf 1008885487811330064) (lf 270363) (lf 270363)) (node (lf 1135011022429847708) (lf 91265841004582) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16175194319) (lf 134152767569976) (lf 16175194319) (lf 16175194319)) (lf 3228003)) (node (node (lf 8486322021408760414342) (lf 11275272232) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1843345) (lf 1044953867785855064) (lf 1843345) (lf 1843345)) (node (lf 66527500640313) (lf 8560262128882793775160) (lf 66527500640313) (lf 66527500640313)) (lf 756694358065217564)))) (node (node (node (node (lf 1597575) (lf 107212853674012) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468488) (lf 783720901215895596) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933972369429) (lf 91268592222216) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315707) (lf 1098987168514932806) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956871) (lf 107214866645050) (lf 9731956871) (lf 9731956871)) (node (lf 7852236851) (lf 12214796342) (lf 7852236851) (lf 7852236851)) (node (lf 53332555767837) (lf 972858889278619668) (lf 53332555767837) (lf 53332555767837)) (lf 1157563658807279808)) (node (node (lf 12416360585) (lf 1008926174237950042) (lf 12416360585) (lf 12416360585)) (node (lf 103916399583387) (lf 860280996443275272) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911047) (lf 103365233573926) (lf 16040911047) (lf 16040911047)) (lf 3260741)) (node (node (lf 1564815) (lf 8264925057125391384604) (lf 1564815) (lf 1564815)) (node (lf 1153027620231151776) (lf 1564780) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 111830139851395719213236274) (lf 118761349382226) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3309941))) (node (node (node (lf 1105927) (lf 819749701120606252) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 11543412780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135043605) (lf 134149546344456) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792886373586534460)) (node (node (lf 10805715081) (lf 1008913531800387648) (lf 10805715081) (lf 10805715081)) (node (lf 11363716799950965997588) (lf 12885884992) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 106390194929471084095537184) (lf 1098969576328445988) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3522833)) (node (node (lf 3959644179) (lf 6346436645261274316816) (lf 3959644179) (lf 3959644179)) (node (lf 4094124061) (lf 81370236092436) (lf 4094124061) (lf 4094124061)) (node (lf 1080992019110461608) (lf 101166478721066) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457359)) (node (node (lf 1843361) (lf 85769960718364) (lf 1843361) (lf 1843361)) (node (lf 12027664488512300269574) (lf 1044936275599810616) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121131093) (lf 828760192534904882) (lf 8121131093) (lf 8121131093)) (lf 3383707))) (node (node (node (lf 1122313) (lf 1080958479508570156) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 8264961095818015064110) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061472918) (lf 972858889278357524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 974959)) (node (node (lf 14161436819) (lf 15033172035) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 15033172052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876131) (lf 16375513124) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 85837127663781805736280084) (lf 819734305072136208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 91265840758820) (lf 106115557187741) (lf 106115557187741)) (node (lf 68726792429613) (lf 103366038880306) (lf 68726792429613) (lf 68726792429613)) (lf 3178845)) (node (node (lf 56628540203047) (lf 819747499211669544) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 108858027245638) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 7969840217733447778360) (lf 7986667575) (lf 7986667575)) (lf 10939924496))) (node (node (node (lf 1286283) (lf 12215148598) (lf 1286283) (lf 1286283)) (node (lf 92487031319406406267060242) (lf 123156980039726) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 67626206978123) (lf 127553281785876) (lf 67626206978123) (lf 67626206978123)) (lf 8658067577)) (node (node (lf 1499287) (lf 1080977173353726030) (lf 1499287) (lf 1499287)) (node (lf 106115288719529) (lf 138554572243056) (lf 106115288719529) (lf 106115288719529)) (node (lf 7852630117) (lf 1098981670956531748) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 221207) (lf 963849493148254224) (lf 221207) (lf 221207)) (node (lf 516151) (lf 12819185706) (lf 516151) (lf 516151)) (node (lf 16040911055) (lf 12617220156) (lf 16040911055) (lf 16040911055)) (lf 3211625)) (node (node (lf 22542605918217) (lf 1008898681950863400) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033618231379) (lf 134148203970623) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643491687329514818043960) (lf 945859281344299068) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 819744752848519196))))))
set_option maxRecDepth 524288 in
private def p24953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x105e1d7841688230ebc20841f1839e07c21e7c3ad079d118625a846088bf12d422f445d896a117216fc38705bd0b8e1c382e292f30e144bc429183a60a42145c1d305150a3e0e9828e848f074412343cd875a0f321e4c3ad07910f2e1d683ca882b0ebc20a4459896a116222dc4b508b50e6e1c1839a873b0e0c1ce439987060e62264c4b109911236259848c891712cc245448f8966123a1e8c3ad07a13c0e1d78f0289e713cc7884ec3836e3b0a733c4b51ccd3a260e98e889cdf0e1c7374569839e15a27aac50b1e8d3d4e28585c89ea3069c058818102b509ce0f881f70a4209ca7a7c16903453d3601a83b69e97138c2e447518ee21d4237dc7a70df53d2602981a29e8f15e42cb479f8e421e7a7a2c1b7073d3d0e0de839e9e83014c79e81f49e7f19ec13681a287a3016c29383d09e7b029c051802a876f0e941db4f3b89521a4425f4f399e72107421b843319393cde19c8f369e733ce42158427193d3ce6653843f1c1d104e1d784129e6f127c7894f358d1212b479783ff0eb21d6c3df87b70ece1d34769817908953cce344846b093e3c74798c1ab0ee61b340af415d8d1211ac78e81ab02b91b3638b86cc9e2706c47894f2f8282184c1ff84829e5b06ec0964f2b8c360caa261c4a909853ca625a84b108f13c9e28e85429e4b15d42b984f49e470e1c07f82de9e43050c0154f1f8ed61e963d387a49e3b12a40d5849f097d3c6e28e853e9e3332bc70c84291c593c5e332866d0c89104e2d884129c0f1a4c3234e039936381c2148e029e2b364c64184291b4d104e06f84129e2712a434884bf1d320e4a788c4e5003e07da196c38506593c3e0c5819302591b9638486e49e1b3bfc785c1b3032605d2784c0d508293c1e7808f05809e07da781c4b3096a103a780c5250a4219ea77fc1b302593bf61d780d508253bee30d832c9a1310ec2148d089d1b1a4c7464ef98d2e0e7277bc3af08251ace03287810eca1aca77ac1bb02693bce07f82e49de30eb428d83cc9ddf073c28e81f29ddb0264132432f870a0cba775c3850c360cba774c67f0b7a18e213ac38904e93b9e1c181b707313b9627d85369dc709c4770c5810afa13d21d9c3a507650e8634e83a09dbf13ec1db4edd8202117276dc18b032604ba76cc1cb00de08ba1dcc50107711c863b287209daf062c0c981348d8b1c2436249d78a4e275a76ac0eb02bd3b4e23584be9da30e0c34e81c307393b3e34b86489d9b06bc765c0991d931db435dc7950d7602da763c69d03860e7a762c56f07020264131478f8f6a1edc3c74ec386da3b0634b839e9d7f15bc2ae858c9d7b1a141c84ebb89521a34260422d83820e7a09bc06f045904ce099818d026d0b361bf82cc80c700c41da80630d631ac438d4e9786f63a5a75cc03107693ade16889d69d6b00ac553828505c53ace25a8de30056050c0d146e98f7e1ba2758cc5503fe319a757c4a9098205760ae8ead8ed23aae3db86c89d5306f4753c1010269394e729873a9d4b185c30a84f483eb073c0fa49d7839e275a751c38307413a86285853e9d3f18643244e9d827a121274dc4a903623a5c2608e998e261dbe3b8876e9d2f06c41ca4e95807a033c0154e9381fe06f418081349d23184c0a083149d1f0e143118e8d8ae619ea745c4b3070a189433d4e898b62037c1464e7d89aa39f42b34e878a2a01241e146d78dae1ac63d886b08d471c6c02186a30d620192742c61b0cf53a0e34986449d0339c436c4787841a071a353c6a70f0e158a73fc6a10e3139f63c287af0ee939ee0de81308d8706cc09846a98e3e1aa436180ec9cf3024c0b3816d034539de18f81a29ceb0ed42b38e738e3a39c63d08786817f05c405f80929cdf17a408582e29cdb01cc736472f8e5e1ebc38c4e6d80e239ae08c810d034539a62828035087e0ee2733c5e902161172732c78b0d85398e0c7818d04ea19cc1724e618af209d272fc075012515a628e821305ae015c0fb45658ad213342b24e5d8236396e08781a29cb3152c2b34e5789ea16142d1867a819f034406781a29cab0e24139464d896e160c1f6464b8c96198c3264cf983a633e2396c7650e59394e3df878c8e4b1ebc39746a18d421c92662c54d0a963312371c7af0dc539262a68e489ca304040d1474b8d521d2a727c5370eff1a8c3bf4e4d8a6e13442e246f18d521bc2393c6a30e4d392e018802f199d39263c285669c8f1cbc3d787848e6f1a042c7426f871209ba356c6ad0e6d1b7e3d786de9c8b03540794e43817639063b68e3f8f2a1aea6f1c105021200aa553c107020600aa54ac0fd01f600aa1cfc383073d277e04c80b893af016c0fb497986be06dc1cf439386f60e4a2e8c0d30519172e2e884db0b950bb617682f905d60bdc4ef42ed92f22a5417689ea92f30bbc17d89d692ef28cc19e8aa692eb25e44bb846912e933e606985a7051933860d980ff0269075e21c84211be5071e0e381d68507073c271828303f10a4e1498cf91bc633fc14a8dca852733841558293054e33b271dce3b05560a9c66f4e3d8cd6198c0a3832c9bc70a641578ce29b8b33341518d5e99f3378c670ccf9053e0ad46704cf999f20a6c6e24e3b99960ad46bb4de399de36f41518de28cd319ac3348e3980a6015c0d14e37860603fc0994e35807a03ca654c41b085a32a2127c24f04a23302719c1b10721) (q (ReplayFast.packedGroup 6 0xf8c28786ad07b53ffe0f182751ffb066c1724ffb8a4e016c1e74fc386ba3f0a79fc0ab1e7d3fe63bf871a9fef00ec026802a9feb142c2e64ff383623db27f3c4d909d217327c9cf93047d08de11b8fe69fe31d6c3b44fef86023b427f6c6cb0e253fae04d80b69fd31a6c7a14fe7850200aa7f2c2311dd53efe09d8fbe9fc7050c0a2802a9f7f0d1c7df4ec183823b027f0c2db05191b4671f86d08e7b1d6c39e4fdf828e3baa3a1c0990d7f1d0c35f80b69fbb199433686489fb71a5430d86489fb3089c6a04fd78bc219ea7eac57107c516ae2d5867a9fa706dc7e8c69b073d098e2b882629f9f1c4c3b784c28d5b1ab43694fcd813215bc75f4fcb86a61a141c94fc9813202da7e3c4a10d060ef27e2c6971e853f0e7a182310cc6199c19781951f2d3e8e1a98fa29f8319bc1974fbf8c1a0c5a728c4b51ca118ee1c9863b1f7b1e743864fbb81e203bc0154fb9844e0c5a7dbc4771d4d3ed630c8f849ebf3d7c2c64fb384de09d42be82449f631b743914e419c82130a7d7c099044e02dc7628fad8dd21ada7d5c19b02593ea60df84c89f4f08d42aa4fa5813a0f92041c4a101053e8e0d484a11ed93e4634d86ba9ebb189424646bb837a3e42041c1ab1d2e3d743b681810d7501ee041807b005511362ef80f908993e860d58f6e9f3f03fc1714f658ada3d927cec69d03863e427cdc0991f330e4c7bb80b6850f187c0a5828706613e5e1188e549f2b1e642c64f9382a6123a7c8c3051d451eee31d86cd8d9a1eea7c7c1410c260c5a7b4c1331ed204ba7c6c18f033604ba7c5c04f03e93e261268d189e0f3c1c1de4f878a3a07d27c2c149091d3e0e2b683e29ee33a042b34f5d83563dc23c6c60d0f6215bc113878d0dd21bfc7ae82629f031e5c2c74f7f82563a8a329c1530c4a123a2c8c67308bd162e2c886530b153df60d583bc9ef706a47bcc68f07253dde35e87129eeb028472a4f738d220e4a7b8ce971edf3ab40b04f6d8d223d9c1c94f6b82663da607f83069ecf3a641de4f6581360f8a7b1c50b0a853d863c9858e8f331c543cc4f5f9eae130a7aec181062d3d6e026806c9eb315b42c74f578ede1e5a7a0c5791ca93cfe2c18e549e7715c41324f3581723af675e858e9e5f1d2c38f4f2b86ba0a3a241c60b09051e3e3c7863a9e23066c09a4f078c763bce3ce87689ddb3a5c771ce4101711b961038cda87430e0c1d046d58dca1b5276fc7790ecd0136025804d0345003600686d29c87390c74b4ed383121dea75fc0b70b1a3af635f87989d73026c05c4eb5999e141466f4eaf884e31d274ec57904e13a6e06f85b1051d3a3661e8501186139e6007801b01e539d61c48f3e9cc700f473c4e4d870e3ad2719c3a51ce91f1e27c8e4c84e7073c13947c58bae3cd20aec49f02b91f0e1c38ef28f830e2477147bf839e3c1a3dec1ab1d5d018e1d280628f6f073c7a047b58d123b4a3d8c6811d7d1ebe1bd8e9a8f4f12ac79747a180623b7a3cac6171d191dc61c08eec8ecb0dec75e43b9874a0ee23aec3a51d7104de2a781368e2f12ac74e44c18322398a05fc039017d0e561bd839484c70e04131422b839608aa117c1cb045d0f761d483dc87b306b44ef43bd895213021d3c3a707790f0e1d383c2859f0dfc16741e183920782132c38104c909861c0826086270ea41ec42cb86fe0b2a13fc37d062507360e6827e880b0dec719439186f60e421c7c37b071d0e361bd838c876b0e941da43b1874a0ec21d5c3ab08090efe1d383be87830e9c1e043c5874e0f12200c3ab080110261d5840888070eac2014485895612121f1c4af07c51b3e38b86ce8e2b1c5c38a47078e2e1c1a37ec7170df91afe38b86be83131dc40c446cb8ee21b2a3a0c7710e811c263b8875c8d7b1dc435e46dd8e121b7235ac7090d6900363b2800c8f271e543c9473f8f2a1cfa376c7950dd91bd63d386f48e9f1e9c3a7479d8f6e1ed23adc7b70eb51c063db87008dcf1edc37347798f7e1de2355c7bf0d551d663df87588e771efc39d46ff8f7e1bfa37bc7bf0ded1e2e3c5879c8ec71e2c3b147578f161d5a3b0c7a10ec11cce3d087328eab1ec43aa47758f5e1dd23a2c7af0e8919863e186608f371f1c330477d8f8219823bdc7c50cc11de63de86608b3f1e6c2cf44d58ef213523bbc77709a91dd63ba84d48dab1df426a46d38ef613520c4c6d303111b4636881888d9f1b540c446ab8d9e0622006c6ab00191a96352800c8d9306ac25484c10ed21edc364813b02be1ed430686390ece1efc37f82a506290c461be8310862b0df418a431786fa0c5a241c4ab0905112e256844a889b12b422643e5895e0f921ebc3a907ad0f6e1d483da87ab0ea41ea44078756101a25fc4a9097d12ee25484ba897b12a425e4ca9886a32a2784c1b11e753c161c28f2a9df30e0c77c43a183860e8277dc1cf1e093b7625a8edc9db30e1477d4ebb875e3c2275bc5271d6d3a5e0d78eba9d231a4474b4e878a9e3b62734c3a51cd139861be8e90896f0e9c74344b387123982138c38904e109de1c4827687db12dc1f6423f83a208fa121c1d1048509060e88240891312cc24445d183a61742170c38705c10b961c382e485cf0e1c173440f875e103a198c38506610cae1c2832a86530e1419441f7839e07da0f9c1cf03e507e60e781f8848b0744122428983a60a22146c1d30519) (ReplayFast.packedGroup 6 0x1d412150ef81a643b60b98e34a1d70b4414550e9806e0ed2721c1af1c8542660e584f72131439e1468330a1cb008407950e385a207c23c3c4fd0f0d438627e81c6a1bf06c434883951d323c2286ec9b5092a2be286dc2070765390604d81af1c8202e27d8c47d1f6143662d390d781a60a3a815c5a72055435639783b88e93152c3a4874b0e661c7c1ed80030771434e2d3828ea1a3006404950cf86320dc2866c1ff0765098e04e8262a19711bc3aa871aa1931a3c2b681ad1ec33d841ca50c78d1a3a5c7abcf570b1d412e309904b20454316347838e9ec33d8438850c383621a443058493069a41c4860cfbd0c713c0e2d28f02a17f035420850bd80a20f2a82ac69520a918ee342860b0c752e062808b808f6b12a424e85bb0f6a42ee78f85fc9d0b1a4c74250b586060b92853c5f7040a14da84ac0d91ded0a0e16882830519422e28e8bae98231c0418a4c07980e0a8c1528c02980f301c15c8c10a1071864244504389c607da81ec129022e068a815c319051d0f06287804307810c4e2a58312975f0b440fb4ba58a2240aa5cdc2d105192e262f4903c96b700dc8214b4b825e085c0984b478d220ef25a1cb8d17122d845968b47168610ec5cd4b47968e2dfc12b9084968f142401b8ba5168e0edc39186dd169609345ad4ba5974a0a845d74fb1819a3ec25a5c509006e0e1c1c181c7052a07ec1838b4a974b09341508509006e0e1c1c183b70e461b740e382ad03f60c1c5d24fb18b3a101a5c4cb8916c22cb414d82b3168d2f262a6856697631a2c2fe8395173b1c543d647818f021c841d84b858d160e525bac0d51c692cee28d908a965b2cb45b0478996ea1e242b34b2d965a2cec5a14b81876e39cc2b14b3b85722cec5d04b758e4239a259dc385070e41fa596c385070e4082591c3850712427258fc6a303b20862351c6a3170a428c5ba4b199d02158a351cb8d0d462cb45b08b1909fa2c7c1068fb117392c7e3518b2d16c22c6427e8b75163e071c0fd907716452c7e5b08b1909fa42d2351cb6116ea0e1c1c486a3009e07e42709083173d1a8e5968b8d16ea09248488b61163213f41da86a3163e093459d46a38e461b745ba824921222cb45b08b1909fa425410686a3170209345e44b2d96c200bc01b8295165a2dd48538bb0973b2d8401783b496332c645ce50b98b4a3bda0cec19d032204d258ccb8d16ea0e1c1c48eef042a2c8c5b08509070e2dd41c48eef042a2c6428e81f9007e07ec84d4b19806e00c458c50b7838e42d636d8721076942ce2a786d51d0d42461c2838707120904848823ea163034c14850af85e22a8a856c4e303e542ae27485c8a153169477e50a7842241da84dd09b076942961518b84a1470e141c3838921430a2c14484e3213f006c0fc509d80ea091a841c38507120924126824116fd1a8e01786a297930e141c181c705420a6c1248b5b21062f2284dc7230d6a019284cc54d0ee91b5e36b81c6a12f12bc04e8188a12b0e1c1c490938a4e016c0fc509189c200640fc508f9fda057a846c50f074d422e22783cf80a20f3a844c06f0a9e0f6a843c0df0b620a42842c385071241ea841c17306e142060ce8191025941fe2d3828aa0fb16947fa507b80ea08fa1d5c59d019a0eaa83cc5a51d7541de1c3838920eb013c0f850738ade1632838c34d0ec941be1be860d0ef141b61a0834d154941ae3478f99835a3e62834c03707623ec67d881c6881b138c1e6840ca0cf07440e78270881b103423045ab8b5e16aa800c02b1e7a4002832c1bf02021324332845e9fab02747ea5063820204ba830c6650ce6165a779c4930c161a0c0d58fc706b23bca358c1bd07310ece020803100ca1ac41d94f5d82a63d7280dc6832035417e7bb8394a0bb04ec3068314a0b71a541b28648a0b3179c17350578d06124c1de505583721322829c6670cd209d27f5c1af1fd541462ef80f9059d413e13a8fb30cce25e2826c4a102c1412e380877ca0931e4c330504789422812822c20919b5410e28483b68f770d1c3dd504199ba082c6db4f6f985a35cc1068cca9d2b01d40e88e9494a706ac09e84951ede12fa2a3c1ab0a8d26662ec82ce932b265452984951331265624984a113293d662998f58a07f082c6d5503d82161182783c60b1e0d40ee2eb85fc81b3037406c81a29fc30e140a381a28f3f0a0c7f045c58a0a0ed43cf85c4a01f03e48075039866e40de1138f8e9ee7089c19b861302823dcc18b87010e193f7e1b38fdea06b06c47b94ed9828e3b624afc2eb12bd40ce2d385cca01304f424c8ed4a00f184c80345478276184c24a8317201205822a2c54509ae151a818c09b205f069c7648fc69fcb051c7f241ed814e07b413a46d18da202da816c039012540ae02081e0a023160c808502984de066c17350278aa60912812c2a3187d1cfe39f876c85bf0b7c2f1828ea04709e4730502181a60a2280fc10b08bd4076080845ea03712fc779cef30c71406637e879a9e0f1a0c78350179e7a09d280ac3af0915404e13c8d5ea02302ac13a5007844e3b148038316a01f177c1664caf8b8603ac6574ebf8d02069c2ae8ebea01b0bfc7518fff8cca199c7ff500b8d9a0582804c6cb0e09401e38086ea8f7704ec30687bb02c1401601e8e5ea00700f404946c989421b22800c2331ca93ff60f1827104de19cc7fe46ad87ca))) (q (q (ReplayFast.packedGroup 6 0x88c10d806703f13d2633c8677239a3d240fc51e381be1052531c2eb14c5257e17c895ea3c346fc23051df8bb20bcc8b54c0b8a12302a8b3c04922cd0f9634183e4a3bb1a1c56351db9f422bfa36bc6d700c912f609d84bca3b30cfc55251818cf219dc06b9180a39701e48e551d789ce13b42c251d58b9a19128e9cc63054a33aa8e8c5a705192b36344868b1599473e1518c8ca2d71a2c8b551cd80ae46c28e5c551048d472624a849f15b915fe285857ea38f147c1e451c389ae470a083c1071c99180e8c88602934f0cd41a5834d134d2a7e17c8a9ea38b2adc55f8467156929f62348a7c9d5b06ac75651c389b216127f6cfed02b546e61a5834d134546c633c866f0cee199c8dc515d80e601c40d1426b8cf219dc134826b22b939de33c86772362462c73b51c1801e03ca18dc0db06360a228dfc055079946f606a90eca01f09e4807515fa28a457a8ddc079034546e678081f8a36f0a3c17351b583a2074c45c9171112146ce07a82e6a2ab12a48aa911c897f16f434484bea363154412051af8032029c7d9502983a2073c0e99028a0130d2c80451ad9096212427a51ab803a0f328d4c06b01fe0c0c77a51a7837e199c23b84c8a333466409951a5839e08628a7c529229d468e0d784c2a2ff0be48bf51a183520d4c3b28b9d10a9467e27184e90b0946768918460a3370d2c518415f8946057a7d0c67f1f41466608084789f4306ac7d0519782760cfc76a42e1839e074c17051958aa243c28c9cf1f0bfd3e861ac84a10b7a12fe7d084be8efb1d6c3be457f8a2e14f22bdc57f0af5215633f85bb0bf921061d783ad10aa2e244205191875e0eb422c518f83a60ebc2d884f4a01b0bfc80681e309812196431886509e9217642d885d09e9453e179914e99cf0a94673465183a2073c51d46039bc6117a2ffc6030ca217fa8c6c0ad034528162df85bd14093e863b587690f4a1e742fe86571dd112f67d084bca31701dc12146cd960216fc572415f8c721b340af51598c1a09fa674c4ab19d1414634484c2a097008400d80ac9e63042c17340f981f2112a68ad1591f6533a61bf904a99173cc41de4c618d12283a60ecc8b18c233a468a416582ca3072674c2a5057233a280cc37f0bbe406482851898d06127425f5187891e12240a68ef6a30b0d247e74f678d223d9c20251838d1a130a630cc8b18c145768ae81a2a303036c0d1517f86963c22886c4df09ba44328b3c515078942de0a9814b0829310e08582e4981700dc85b4c0781b6459a0b2cc0718160a84621416382c605dc0b2517d827603ac7994ead89423f1c75681648d931a0c3644ee5879a029c13747818f023b928bdc001076945e602b81f6a2ef0a94629516380e6458a8bac145029e0dda8b9c35f205945c60a98330a2df016c0fa42d780ae0b5a8acc0a322b145b633386ba983b301c60e516b87222e7430050bb8b7a42ec26151698bb21ed28aec19522ba09ba8b3c31b051d459633f85bd0bf9434600790d0996f0a9465b516382d6024a370c3050a8912de370872d096d0b5e16b81f6a2c300c4719515f8256044c22f4fcf83623f3a60bc7190d420f0a016c02d182d457618f80791f65456e18f8244a2b301d41374f099e123a642024fcf8d223f3c202515783823a8a8aac6131dbd454e0108092882f036420b515183c642d28a7c5d90c0145360288ef0a297051c19651498f4a1e4251dc0a104dd28be1348584945328a41a68335145d28a651483411475451e06b828ca28b01441e6514387ce448a885c3030ba143d616890f5175d42560a180e09e073c0c84a50b3875242ca800d067200139362778e4c9c67140471950778922442a3dac67f0f693c1e2498f06a0d31424834479f80ae1e7a826c1ab20991e361a2878c9f3706b47cd4caf894632ba3e2c4690f891b261a086c88f7f41dc3df5141886644c289fc501076144760d5911ca23306bc88c5109892a44227a6c4fb1e993a161c28e84a27b140472c50978702425a829c0a720a544ee0d68fc881070d6c0414f6d835e3db2874c50921d144e610a912ca08b1a6c7514107820e41123c3c02f0f0d2e961038ba4a16b03fc85a506588ee419282ec34720b9416e30d905a9fcb0d947f24fcb83523f2a7e3c1ab1f8d3ede0df8fb68f430e943d04137839604da202c691080944de89b913911520ce4410513986760d4c4015137912223141a38806a26b074c0e8837306f2051c198513389f61d72898c505076d44be06780f2a03f17a480f512d8a163c9a895c5170a3219ea3dac46b0f6944a62ec82cc8e7f01d40388e5487cb0ef439f83e4a24f139426e853ca24b01641e5440d8036041420651238a3e0f32084c6790ce612d4084845f224301540d1504583d20b926eccf6f1963083c8224c8b9962376415c8c8a99630a8c1508cb0a23f16ac147511d892a12fa883c469220d0af613c82bca2370dac760457b8af613d288cc0991d923a5a3d7c6910f5d445e2ae86810b19445604d856d07c9444e0e1869d0991444603a8244a21f199c3378644a21b2a540965109827a4422885c4650f4e3fc425e510983560582883c689207544163b987151d210eae22183aaa20705cc03a8257200544061808130a1ff169c5cd50fd8b4e1722529c68914a543ee00083b6a1f3034c07950f782e6400a87ac01b051943ce1088efaa1e3) (ReplayFast.packedGroup 6 0x21260e788490fbe232445690b50692026c4af513589d217423dbc07f242204ba1c8c665203a19ac33386630cfa0244044807f011a1eda059c1ad01663ddc1c850718fc2026c46547b780ce1edc04a8195015a419c8a8904912be0ccc0ba80ef1f7619a41a888ee92bf3e644af9052a0932afc5598a31156e2af45608ab9152212bc2b685d70c160dfc8249116a0a73e644b7896512e6252c2ae856d1f293da63f088af20d623923dbc7b7066605ac89a81a3152a1f8446588af11ca262e04d906a8f6f1edc73581748f6f019c0c981470286059c09882111f6608fc6a786699092212c01544118122022403f808d07ea06e4258898b2226132482a86650cc619ac1f78f850a8a48fc208806d1eb6012c027816b028e3ecc11f8d4f138e28a467a44119ed2199480e866b02e603bc0b384110cd2068c08792368cd315142e5850d0cca40740cd813505d228f482990711976073c33487b709ca00aa3dbc7b703ea13ac1339220a0e327c44fb894113ca27e42339070a0a7138c27484ef09e21edc8298cbb1a9e271a91fc089011a48cc91c8167247e3b747288ebb2483138c8df523f80fe44941e58055242148e68319125025d3ad675a8d8d1b6a10fc63e4b8d832606540a48143082247ac5c68c79246b10ec6c44a3d959e2b8c4b38ae1156a27bc29990c893170fbc046809107ea02242a2807f037212c451e812b00da0454025804f1fc248d47d99239131627544fa894113ca48f604c906aa4734524914cd732452332a91ac1b909621a7491a4a3d81220fd40448a3d02e6048c76892378a8a48dc4e389f513da25044f2809b069241aa91bcf6f22930bdc17d8abe947b024423b8463246e48e452389c7147e290451e86870a6616fc2eb856d2292163a91cd23707ea151423b8463037248e291dc9f113ee250483889e4a4730234044807f247227c44fb882b13da250441689ef0bae1a1c04d856d152a16fc09682e90bfa1eac3d486bd0f2602dc88b81ad13f23b0c4f2523983aa336466d8c55199e14cc21d8ae2a46f02441fa8ae113ea29140ea8cd918aa10ec6675235870604ac7ad816b0739414e54a824521e2051c7f090531e7a3eec070831902e948ce028806c971b01fc2108425171a484463a52319b46363c2148c7ea3d736346d0842918f91be60bc81770df10b36387870b0df61bfc8f582cca45f0dac7e2522d8cde198c2cb522ba13a0962913c0ff05cd487629c853b1d493e563478f95071d484604880891cc528361098544940f0eb4913498d940e283424d898c8093127c0245149a29217e23cfc0d70f3d3dce0d88f728f8b12443e24a2f8aa228ba689c5091a252b363438acc9f4b15c47d2440d8bc210328a0c0312281310e2f48c42a2df149c8b74ed986ce3b62576d21d24222be42328aeca407480c8c14d279a4e07f466d503fa07e335a914c2011a39489e28f84f4a44b39cc1d852238be617d42fb8db8a443353c8d6521f840234a2908d21d08d6484290ecadf15c611a456d4f2d886e10cc21a8c829e2b01448914eaf8226068a561ccd71b56080469149ab958a26ac24a8ac29a170edc25287618ec21c7262ecc5d1a16319262ec427087e317269acd351d5e3c5267accf51b013ad675a8c83087231d275ac43d0876364a67acccd0402347a4edc2f313b51b5629081f2826f153c36a8136945f14845174cb9997230b265ec9e50f5e27ca624cdb7187a083466e498b93ca278419b89c687cf147c1f385848b1b16347bc479988720eda2c6c7990b190126248898a801b01240064c2583a2096260fca951e59306e1048c1e9827093469e4c0d997a308460d8c0d040a304a610cc21041607f46124c219842312265eccb9041e080c1048cbc997334c465c820719e934c610681ff1a61344e28084fb1a25386e27e85030a12386a610c2011841141e75a85070a12364a031c04300c5342e2148d0aa43709346344d499a9209346d652199b5e10fc63d44379b26362c21b8c7499771b9461d8cbb181d1b9690c86e51969486610681ff1a4d485e61d820b181d34d678a842b087e362265dc20d0402307a611ccbb189630541008c22997734d467e8207197534d60ff820d1a6934066808c5b0856341a614cc3d181e09346145215986e348c909c1ff19ad48462338ae8a41f30dc66b820d1b55483623c810108c1482e4fb89f308d227c2904c9ef13e6127c4c3520793ee27bc23589f2a40b2a5409a51e38b62478a604c0331811353e12592049a9b336c6a6824d1b6d35166a1824d199d28ae668824d1a89093e51589a914620d0c552424b849e353c1258cdca40b35046c1824d1999480e3468f56897b06ac25e4a2ba4060d3c19c8a2aa407264419b89a4a33346640964c118d1630441ca520181b210428ffc22704c547f623e88d8a3f71a3c1ca51f99b16302c66b458d8d1e16328fbc34f07193abe7578c788be735c46d585f31b5d3d7e3468f5ea3eb06c434884c31d3240d28f9c6cb02b547c63cc8f78a3df01a411150bb8d1242ea8e5c01b02a91be637c91288f3719e433b8551048e472c03b81a28dfb0df42ec82ef04f21e6c37e870723db44a48f5c17f0629406e2dd846b093a406a608cb9d0bfd078602481e08df3304437c47838d8a1e0a838c5bd0cfe06b417c907123d32e7481d51e78362130a8f2c3091d0d3b3e1b58ecea39b)) (q (ReplayFast.packedGroup 6 0x3c843004485877a3fc424249e98d360e6a4b1c36b24411e0e293901e8ecb0a9466f470389ae3d2a37ec34101ed1be611f8077237507f60fe81ff18591bde60d8d1c8de71a347ab8f688d833b2c7b446a7834e3eba2b5d1e3171114fe27384df0a79101e6438dcd0542328a178c4e709be14fa166c4e109b214f213bc1d104ed0b2e80f916f18850af61c486990af219ea13fc2f103b634720c3cea30d361512006c1c9001904fe2cc840681ef0bbc13c85d90c1a19fc2de86f70de61e8c3d982bd057645942fd86390c6e00cc21884f701ee1c0c82e831504fe060c09f854d049a1bf42c480ed0d4e1b0207bc5bd0c1a19fc13c82ef0dee1ecc31b86390bb21e8c2fd84f70a521bcc15e91650862118c15d803301c60b3437c87650d6e0b0437d82cb22520804288818501ea061c07b86fd0ad616243c189e912c62b141828e7a92c7444c0df84c9025e1a6402f806b0172258a4f4c9e922260c1c0df81308f0710c425080ed0f0614d24f4ca0913d23a6634d85968df30bbc13c86f88def1bdc37f91ec8eb73da474c91fa8e9b125c3d345818eb61d320a8c3890b0219ea0a6c151029949861b48fd0a4bf040492ec1b3025d496e35083a6a017402c31c52598a1614f28d0c2f32341495e0a9862506590f3e28d83cea4ab169476e414d829a00aa929c61d0c4213d2586c4771619494628c85e109e9000e25784ab0005493e21c8bf48a9f12bc255806f0a9e0f723afd2430ebe491a7b8c54d1ee1493638f83b080071ca435087330e320f5c00183b4a49704845ac5247895612a4923524982422d3a923c62d094949160908b50a48712bc255854b07a9423625784ad211948fe3ab846e9e5f3cbc91dc4ab095a032c201475f8e4a1d7a91cc0d5005548de02183bea4431a5c1cd43db8a960f6a09bc1cb026d3d9e0d88f668a4f016c2934e399c7207e2643d22105720a8c64345278a4e0f32914c5e508bd409e1909026a443316c1528ce4a3d315e425991e904e1486627084d90a8521262d5828a8d9b21243664939a432244c2df8938a433170c2de89108b5316b42d4867aa423178433d85ad08c147a60518244a37f3bc428d91bf00b612ca8eec51d03ed471e2d185a10cf546ae1098f26a2ef06b434591e90729445e0d3835b02c1443630d83308c6b182c24b8634a0e306b419b83929e77027479d505f8ae2076c3b85019835a406281dcdef1bf2109c6f35019a0be02e27b4c68d23453c8632f858e998745dc6614d279b5e36d42168d92840b48a4693820b040a32d2759c3c9238e395e291867a971b44ac29e4a2d89b213a45164b119e42151255ccdaf053e358a552cffb04ea160c8e3414581e203bc1c48f3d034605147dd4a2d8c2e47524b4d06700563cf4027827484ef073c13b495f802a0074036495da47627e23dbc1ad07251d4682f80b6882303fc0964391835a30420bcc3910ea2048c0b9817908221edc424c5c30b7a2b8a3dbce3b1b0910460bc875102e6192c2088f9d012229245608ae516020d242df8d848ea305e43db41b9948e28fc2dd8a4882f310441c8847707ea12c455c8a2d171a0fd40448091072205e425881b9011a01fc20884770b6a0fbc2628ab915aa1d440ba83331092135c26d8b4309be137454a81a312ca25bc3478463095e15b44b8896912ba0ba44af903a92bb25a44b88f690436019c0ec80ad03c609b42f5895d0cf60bcc30290188ea305e41fa809108220e4455c8a2d098a0fbc23b807f011a06e42588b8d02ea0ccc42484dd09be2a545a181a3012a41ac3a88aa490932ae458585cd168613a427784f10b4e16942d08e57152a038479e88489617138c2e64ad58a1614f42718ff482f30fd4208839115723e74044817912c12ae60918121044608642858eb2954b0fd41f78ad48ea3026c57e868b1f3105e62088f9d02f20fd455e43e38b4a103a0bcc1b909620e4423b8a2d171a05d43db85b508223e74231809100fe023455f8a31156e22b445786870bae2a540bc903b05d204b402f83e307de2aca1f1c4ad013615b405a86b70d7a1cec3ac879707c6445c5608fb506ce2ae455287a708fe0df43bd41798bae02443d587a90ea21af43c98a3107de2acc2b6809b016e445c0bc8ac108963ed41ff8ab8949b16847fa4a2d88223e7455a87b70b6a28b4048839107ea11dc23181ad20e229345888b0b0d1644341a48392a21b1a2c38787a505f240ea838c7b70b6a28b40d6839108ee118c3478ae315b60be48f491fa9ed3088c8868f2184323ace28e853c9a2b138c29e4a2d8112259a3dbc4111f3a0244044807f011a0fd40dc84b11d6a259c4678ab5147e234c3db8a9506923e647cd8095109229ea3dbc7b70d1e1a2c58847b7a3ba1eda4bbc97706920cd4516495f973a0e3a424c3891fc2068c68a81e51e411ede75a8ac887231044048808900fe02341fa81b90962444c26490550cfa1994331866b07de3e141c883ad10923da426b84e30a4e42d43db90bd00a23acc7dd8095032a171c0ba833312be2ad421bcf2d243210da3dbc3ad00fe02344248a9524721edc02a8fba9ed30eb403f808d10922a548a291bf0f6d212627391aa8723199480e866b0cfa0244044807f011a0e4442490711ed2414e8248a31069a2922824c34906ae2b027b4cf69240a0ba41819053209141c6044807f011a02543db90711529) (ReplayFast.packedGroup 6 0xebc6e98dd108fa373a449ccd7105a22d444982a7056637b408f8ca4916b20b41d782a7056637bc08f8ca69127335c48891fd105a0a9c1598df5023e32aa434c02f0a062c640e3482f8dc63a1a402c80511a520b666b8c37075a20b41d7882f1ae208644348b8911aa0ebc6cf84ef00520a546b1828f061220a41ff88d290d3007c272888103f20bac043482f986e20b46cd83af1b3e20bc6b18303110209e4414847d1b5120be277802906060a32416c4dd105a335c909820d1a463c9c6d5475d8a021d72284c509038d208e73f83b6901311f484441e18a2a0782402c3af1e72385c65684291c5519de336864685af223c5c4891c838306bc76483bc8343040441740878342021c16b81c110120ebc33b8f5d117604f4463860b100a22fc3418359035616dc45a480587ee068233bc1a107ee068404382d70382224c46388090d9222fa116c80510461bf440041c189de00a40e08fc3051e028400f84e5107619dc0fb8a3b04ea199c12b822c8cef1aec7d7866704ae3dd20e0c1c11f220c1403591270445070633b8f75014209d464781c1003e13940fb830110760c641cc46c786b20d5443446778142070433b83890cce455c647839f1c7a0c7c72d83af1eba1b1a71ec66722ae02841c4801f09ca09bc8b68273175e20ea363c4ef09ba17243634c8f838200942758377048a48e41cf42d7810e06844578fad1d820d8401284eb223609147ba867701423ecc34b915703820e2401484e502aa068c35d82d6990b3f7490641b586aa3b52043c1a1115e13bc01484dd004a13ac7618911010e06d41468933048a17247ba8667190a3d120dac9111d8613bc26e900d0b9206d4642c1730d8f24e436341b581420094043904f036a007c27584e5073e0e643338baf1eea0914499c35f1c7924be6428c8e92571a1c04d856d0a663cd2451c2d903ed2236147883b837a0c0407f926105c520de3398270905f0eb41d7847708b520a61d788971eba236240fc88b1712245a279c3611f8906863f088af034213ca3fcc7f912561a3449947f98d0e1a24494473d836e0db477c41a18ff2024448881b709de007c01284eb09ca3b0c39e85790d3625e475182450c4e47a416b8e5503ee06540d08fbe8e7b1374761881f122213bc2e7873d1c523b1c1fd481f9d8624e23fccec3127213bc26e8ec3036e171c488830507321cf60b986c7875e3ad46ce8db51b4e11f448444f3915e009400b809309e61b1c39e8e2907f6137427287f88e7b009400b809309e61b1c0d38fc3049238a412d84ef005213ac1d18ec707ea095c1b5901502aa189c82b882f105220dc41d813710651b1e7ce8fc30e7a1b1c40f922f1155207e7e387691d56207c826910911451b1e80681a70d920cfc497849522121b1c75586ff0ed2408c1de8689111924be1d7922f124e1aec3318488903f0ccc7d7473da01a069c7e188a7111648bc497873d02c21b1c37f827920b913ce0128017012613cc7e1900d1002201440f922f0dfa208a279ce2909ba139427987f98d363c82279c7f9002e007c26e84e507f60e84180806d0a8213cc65d5057803e1374272801709620e840e1869d00da150465d81f705ae3efa80ac3af202a12240ca866f1ca93efe16c8e749147228c09c90149f0715b47af473d9f86403439e880510021bf440f473d8942229c44586fd12551c5e7c1873d0e2d1eee080845a8b871db471f8fea8b6f03ac2e1815e826f0d1c09d860d06fa1a042b6809b095e128c0b087bb20161b1c2ad86ff0e761de42db8fbf1f06445428981369fa707ec00f801700d93eb61d790829c53160c1d680ab07d938567148e15084e38c2488c1492029227e9378147113e06540bc890b122222d493a869124e2024442883371f3124467e9891092273fac7d68262922349bc0ca80890fce49c40bc890b02922424487868d035e0ebc05b8e3f0eda415c26189111226118c2348fdd1dba241a938c3ad0132026c938527581121f9a326c0ab0c9938f671e8f44a4e722145c48906a4e323cc3268874a4df49bc489927106ae02444285271a4e205e44855271a4de244c80a8909092635fa937c4ef09ba173432545ad8b5a103a936c9c505f22742935c1b31fc149a60de869b06023a8a676c3f10a4d319619d901a931b263415a8c8e931b2634632829f18ad263614e82b719d90126024898ca4cf16a420a526586023c8a8ddc9e10dfa27e278ac1ab092a322a643c5771e29101e6438406a31b45748c64c89a3760e7a62fccad18be0a8c6445263855e0a9c70552618cca3a8a2d9c6630b65344e06f8e669a0b169420a4d039c36344c68284f71a053b9e1b48ee6a47f06cc0a28130a473199c7ba51ed9bca10746f551bb831e09d2828c1af20a145963498f46a25303fc8bc4f318bd23cc2855cd690542320a203c4071a0d429e0de84109fe31444853472ba47e1caa6e5c4e309b614f264dc1f71dde014c72a4c8585460ad415c8c84991f323c15082b31b95323e64d829b191d3f5e0f182749fa3127c3d74f779eee02d27d7c3050d613dee19c8f7a82c304ec1a381609eff13648554f719ee2071a7abc1bd1efd3d3e35e80b69b7b09e46de4f4b896a3f5a790c5431e8d39ee27184db0a8537361b58fd0994706dc930417b819e03cc0888f4e817700ec91c40b5816a05ec05d4c1b8d0e1c3c38887a50f26)))) (q (q (ReplayFast.packedGroup 6 0x1d643ce86350c720ccc1a288410bae0ffc225817f09050d1633f882d06fe17642fc877b10aa162417482f311fe27a4457430b87de232a148c5bb11dd091e34484ba845b186c1b28e06834313bc014828d1db103de07b8179048d03de29888eb01ee20442dd84ef09ba06842e383090052005c1d780f3051e0d041168e0310760dd2123c53101ee068418488eb09de00a4123881b10221014457828f107608b2123c5311222091c4858921092e0df2123c9110a6223ac123890909260d1437e8884848f2444475853109de13740d085c7061200a401284eb075e16ec24e84051e320d140438291048e375c6ad830b02e63832202c60d036231921bec53111d60d1437e888a868b23ac298867f0c1a0df441683ad075e2e2444183450a56242c48481410bde23cc30787050e261dec2b88875010e0cec20282fd062e0ba441982251ff9183e3b784ba8bdf20b471483f307e221d43f3890f1ed215bc76f4345875a0ebc5c4888311d614c433f860d09de13740d085c706fa16ec1a28917103e24843a683ff0e12388470e877b07c2224c47e83f112510d1629888eb0b760eb41d78b89058219fc30685ef122a05043078345203618e40d887b3010e1bfc7dc886a8c1f20b423c86c68bdf220c29888eb06821f142eb85bb0cfe183480d8639035e06c43d987ed010e41bc1f988790ae223e2298c1a111dd0e8e5c4847881ef068447780f70946234a07bc34711d619fc30681a1061220b42778029074614ac49c828f0c7203dc3dc88850f4a17f417c883b115d0e8e27784dd0342171c1d78d3502ae32b20d0cfad11a60e8c46c853111d617bc1fa84990342184c255837d11ca2354343856d0bae1df43d345ef874605e4406453191960fbc1d1452b91d60eb41d78870874723ac41683a30d2614ac49086890a621b1c42c808b0fda06bc261876b0f4a17bc33488ae8bdf23ac4908689105a0eb41d7920d08f219cc5c48597229e221a298c68907e223e429883f90fd914c641691a30ece1dcc374871520e2021c8ff88788a572384469830909de137401284eb075a0ebc248852b01220914298920d0b9a3c5a298c82d0d8e355c686824d1c5d14ae4068491035620b4475852b18d50e8e47287f911d620b42f7890912420e8c47c8e2907e621e436087ec874712a464e837d105a15b436787790c1e18441d188170356127c78e852b8ed23aac8cb43a38ada1f3c3148c99105a479c3b987150eda1e4c0d883a307263d7c2c783370a5614c473e46cf905a1d9c78e91e71932205a2f7c5ef11c103e61ff80f88bdf1fe4475882d0bde1f841f986cf0ada15bc47988730f8a1244043884105e6437a367c7f911d60eb41d786cf10ba21c62eb85d924e5217630984ab06fa20b43bc91550ece20448f3889f06da22ba367c7f90c2612ac1be88eb105a1f1424884bb0ece1de42e983ad075e48348c888d48bdf050430984ab06fa23ac41681af1ed21d9c2f785d720ee1b3a2f7c82d1ed21d9c25588eb075a0ebc2f78907171222142ec86cf8ef215b42b7885d11e517be4168f690ece12ac24886cf0bde17643bc856d0ade23dc71488768bdf20b47b48767035e35643bc90c70bde1d6c360808710d51b3e4168f690ee61d9c0d783ad075e21c46ac87790ba6118407a86cf0132026c6aa4d598ada15bc6aac8411c5221aa438c82d1ed21d9c0d785d90ef215bc438808705e61d6a69fc2f31d2132761d683af0bae176464e4cad8052005c0794c6da20a479a334c1bd1b99007e41690510eda38fc0d7801f1f9221c200fc82d20a21dcc38a868904b6021c8389035069e20b4014801f004a005c4068871112e0be48c28fe50cd131ae344911c98a7314c63582a318d9329e69f8ccb049a35d2360c1af0d813296180886c993f0d3417c840490db13bc014886c91770ebc3bc906f0c1622ea436c83b1e561ac2430c1af1dc520f61d7877920de182c4368f5d10f1139627784dd09d61394432883d10c1207e1d683af0bae176440f4883895a12ac48a4841875a0ebc4418b8911ed20f641e83810ade1dec2eb85d910810b5e344882d075a0ebc2fe91070bb20b5a435c3ad075e21ac5c48876993b24545c4888699333b0c4574c8f883e384261bc41919392c668f68433083637ca463c193026122fe1bd8381010e21ea45dc9211eba229a45ac68f0b1d224e2b6856f11fa38a443d482d905a234c23388ea905b20b446a485d9c5221d2428d08f0f6d20b6231882c905f3aac386838c905b0eb41d787ba900b352466b4199833219ea3fec1470651102625684ab08111b1e363833319ae13bc01484dd09d6139441787fd20aa0d9c1b7836d1f6a0a3c42e8859115e22d414a8f09092221423fec4ef09ba173c41687fd023e2012417c017005203cc40284ef09ba17323fec4ef00521ff415782951baa389470b828f21d20c2418c8719105e35623fec4ef0052224c6f3828f21d20c2418c87190dc61ff2449cdc1054637e23fecded1d0e3552363ccd70d8e3804874871d1ce21ff47028e0109de13742e78629227a38223fece0b105a0abc15c8ddf023e3262363c89319ae13bc26e802509d6139415382b3117e43a438c86e311761ff4363833f06963eb404388af10b2090c889885d092a388c7438d569177335c15382b3117e302c04588ba917f20b46f3811f193d22ee7e9882c916b) (q (ReplayFast.packedGroup 6 0x7441948f0511220cf40488846831330940c4433f81d61f920c4c023002a024c1fb818884ef074c0e883291e0a225212fc6951d3d0976448813b100d0626612827703a607441948f0501f2073c31f88430ff6216c09d81ab067e0e7468f830f04be097413c883f03123f14423433f83a607441948f05067d062625480f90702074c0e78691206a1c4c38581890a561de213bc3291f8a18e40e981d106523c146128277108d18e612481d303a20ca4782833f0c7109de13b8d408d8f089c44a463983a235021b1c63909420d8a354c2490cd3008c31ec015012518e640a849310310d8e24d891e865318fc19443398c0a182c30691b486570cd41758dbc86530cac0e981d106c63094433863906720d4c19481470ff518e627884df0c7217246c2463983a637121b1c3630656231427884df1186172431c439d83a6357a1b1c32b108e0e741958847118a0d8c1ac88068a63175c43243398672211a295c5d323650e7604891368657074c0e8852b01163ebc31f88250a620cac331839c8a6314ac045863f01f218f47d7882503b6074c0e788430a6209e4696463d8a56022c2f7863c8cbb218c37e88428c7f07446a7463d83a2353c41f452b9f5e14aa31cc5bd1b0918d60e782f11975184609d85b68c1f1ffc2f7c1d3039e49921cec0f909e2074c26f81cf10ce06f41ce88630b920c042de883f03b634bc69b829b197d14ae00a801d00da137c273882b0a8614aa2efc4f109be13b427391ac8b0307fc61740f990de073c0e88a3b01f10cfe19f884306aa200a19fc33d067e1fea298c53106820d5c421453190ce0cf4454452b839e32ea272c68d0ada3af47f5444598c60a5c6754137888a1fa207cc86f026e03e427283fa89df12743f244eb893e1f92163c30f058a0b1c76944e5839e074474e44dd88d6462225dd10d06e112662e982e68897026c80c43398676210a13bc2770ff60ce44214277866e0d3c40141378156160c13b40f982f221bc32887df10de419c33381d1039e09bc0c7866f032a1324231848f0ce640a40e98331026e202c43f85df11ae233c44a80f9093216043d3413790de419c0e7901103a209bc3378195003a066c2788027091e105422589051026069c43781cf03a23a7448c87cd03a609bc0ca90670cde0cc4450901111ea02543288023002a024c1248259026e0ccc48d906b1d9e22da225c6732339107e0e981d106ca3c121b1c1d303a20d8c3fe441d89e2137c2e642d786d630920a9c15305ad101631f864f0c790ffe28e82151df50f862278ffa875f10ec2148df0875b335c20f8cd4874700d41d140cb806a032c1d1c6a9076d0dfe34290c1071d0df62a69160868b10cc20e8e10861710bc21684191c250b5e0e981d10c4a0cc2148c1a9034e1f72123c68f1ec107f63488c6c836b0c8c14741a184ae409a0bfc121044503de24f9196810f07f437b40298b7e0be48bb4025837a0c0434b83610739007e018909a802f007c00b880d105a23ac04388e101ee20a463587730e2a00a41d683af004a1b1c425847922362e244578d3f1101009641688eb010e238407b882918d61da475581ab11a6126409e81b4803f022400bc087105a0eb41d78017003e1b1c23c8b89005203dc04881a11089007e043802911d6238400f87e0802f021c4168025002e05fc23c86c70492024a0bfc3ad075e0404230866d0cca00a427784dd23a9021e01480f7004a005c1fb889702f2416c049402991de021c475817f095e19fc305882d09de13742e388d30b76125c5ff82d70c6a1ecc1238e2707c21de42ec80291c620a4444042d785ae234c24b808685af0b5c014408781ee20a2014c08711a623ac2dd88d309de13742e38029002e0ebc0bc80f31e31091e1d68e1e810f234c47585bb0cfe091c0bf84af01ee20b41d788a7117e207c7ae89210c1618e43dc87b30f4a22ec42a857110f60be404342d791a623ac2dd84ef09ba171c1be82d706660c2c1a688ae8617091c1d788eb103e22fc33f817f095e234c41683ad071606f4043887b0ae222ec3d1885505d20e74332920c85af13bc26e85c711a623ac2dd837d05220ccc014834d115e3b44091828d13190a461488333069a3fbc4574291875a0ebc1d14247905a23ac4698291093a091c3b987150ed61e9449c80f709de00a41d78c9f115e0b5c146830b10fa3d744438ef312662002185c5d905de215216bc82d11d6234c148849d048e1dcc38a8c9f115e13bc01483af05ae3d7444642d7905a23ac4698291093a091c3b98715193e22bc043876d0f261da43ce876b0f4a1dbc3b389390d1205fc25782d70cae196432e860b107a0c2c42a82fb10690c2e1808f9110da248c3d8885885af0c040de863906660d5c1ce869b194a1392148c93911a613bc26e85c701ee23ac41683ad075e22ac7ae89270922091c3b587a505ae0bbc4478b89123a0ffc716417f91a623ac148830b11c2234c07b88eb105a1a24477849d02fe091c3b4879d0c6a20a20bfc0f7105220b447588d3093a091c3b4879d0ed61e94344817f061613bc26e85c70c1618e4199837d068a234a1bec82d0d8e0944688434591d620b41d683af241a11e42e986650ce62e2442a83ed11020ba4179818f073a22ba0bfc30b11a603dc475882d075e240c44d88fd0cfe3d74254849d048e23e43b587670ed21dbc305874f0f4a) (ReplayFast.packedGroup 6 0x50419981530c2220c20a9c2f10f4504de074815706ea0502074c0e9026e107c47641378046055c31e401582ae050401180150fea0d9404940e9801a1a040a9830901f215bc0a08333026e05dc04c81a71d7e03a409e860b0b6e213a0bbc68102820ccc07c87eb0fae182c24d855d0f1e1ec209bc00d0d02054c18480f90ade0504199838104920d7414881770fc61fac3ee84af013a04f4305849b0c760e4c38b855b0e261c2c38487410dd21de42418fa504c6144c09b41778d02054c0a0833301ca22e419c813d0b6e22ca09bc59b0395039607c804581320504199906a801b05ec09b804501ca05dc46e814104ba09e400682d706ba226481888a8801b06bc25480f90132050419983810f9622c4448857102a6107c45c88c5027a12547e3868306720034783427982820ccc7f984a1092a127c44e8153083e249212ec1410666200c3d3815306ba208440383631fe508a6755911681d3210c0a98856801b0f947798767090a3c542a587790b820032072c045026e05ec0a0833301f20e043ea87e30f921fbc3ed81ab095e02742b881530fd604f424a815b0fae08a41b087f51f8e1a0c783860b07ca3bcc3b384851e2a157c2ac8779001b16e43be83d301d20394289800c845305041998ff30fb9056e0a987eb092a04f40a0833306ba107c3ee87f50d223d9c77982b11e29011609b817b02820ccc0bb80450faa1fbc13c87dd09d63fca022c177026e238c0a0833301f20e040e2809909da12a40d7804505ae02dc35b86b91c7e1ba439d8eab0eda097409d8fc722121aac0ad89010fa603a40728fd51f4a098c02382290d4909761c580f9101e09ec82f860e808b13b40d784a901f20264184813702820ccc1c081c50d0a097440387cb116202dc36889130d6e1ae411486e90e763aac79d8fd502b6442402280e901ca1a92276c17b11b909ee4038f910fed09e616b86c90fe905de33481378282173c1b688ed0282173c1af836902f603e4199813702ee23ec42d88a5044e098c375870122b209e42f7888882ef05041af836906da2254464860d0d0612a407c838103a6073c2b881770dde1dec131822709da214c798827a89db13c426f84ed09ce14c20bbc6bd1fd504de0a0833301f20e040e981cf0fc61fbc3eb87db095e15c4341860d044e098c37786eb0dda1dbc3a087010cc23e948ac8fb904f205dc3ec84c31e6204da2e7c17b02820ccc2e787ef0fba3fcc3f884ef0fe91fc60a080f906ce0dbc7da87db0fae3dcc3f545cf828203e42e7865d0d0a24b447d836706de229442d822704c61bac7da87012072247a342c0f902820ccc3488f9a8cbb050419980f9116223141b3836f1122211c11382630dd63ed438090371171173e46e88ad0d0605041998f9b01f109ee433865d107d05ee01180f904b60074056817907ea210440e868503860e0c49a84b1028213c426f80152226173c486817b195d058609d81a7095e03e404c814106660e040e280b70da21adc35c86e90dfe1cec75582631e7641747ea816102b608a4022827b093603a4352c6a50e664222342c9350fe203e40a0833311821a147cd484182f2008c00a80930d2a0fd43f8814106d6230448681bf099224c423184770b7e0be48bb8918907b05e43f7483b8f1a1f6a41ac78d114920ce02c9120905b1a347be46378d0216f417c86371f7a4312414ccff054a338a054c0a9005520960d7901a8c2318343084485827a06ac242481f835e3bb222cc459203e1784146481b89ea1e5429e44b7896e078228fc51f1cad005e00b923e902f005c80b40bb802e02ea40ac01724a5204e00b9250829b005c0a64811802e25a2406c0171fc5200600b921c828b005c0a247ff802e48123fec017183d08de00b82368af7005c2bd47fb802e40023fcc0171f751fb600b8e948fd3005c77047e7802e3fda03dc01700f51f8600b8f248f83005c3e047cf802e3a923e6c017154d1f1600b8a948f73005c6f1402b802e00aa27ac01709e91ece31685648f471e8c0e78cbb040a1ee408f87b28f73073c65d8205023e319a3d1c0e3083a074c3d18c1d04021d963b28cc88f6731541008c7e8f4f050420f836f10051e8e0e981cf0efa32fc1508d2e8efb074c0e782b9196d06660cb819881ef06ac07b4345885e0d123adc56f11691d66199898c8e9b06c43ad42c5858a3082194c05f1bb109ae1358328820f13c408342c789e20b1a284c0370a111bde34891e68d9f15e47eb463f8c32123a31cc301214d14ae0d691fa857b12c415e41a180ea0682290c01704b603e479e44998356322a1cec2e924450ca62a88e76820f178c083430f8b4a3c0a0e5c1cb21650b1e2f18e4c858b082469842778a423d22101c1a92011021e0438cb51996080c60741898a0215820a0c0f903a214ac13b8fd9058e09dc2958189065203e41c081d3039e024431c86cf1fba12ac0a086f70fae02640d7830f109a15c47f586d10d6e03d437486ff05ce1dc473082c5107d0c3e1f882c78dee06241948ec3058d0c360a09006858f074412c852b073a18fc13b80f90702074c0e781d10fae217c42380990ade06b43478f791a82347c5c5870b061a0c3c35582c70ef203d424c883e8def02240c4452b84ee0cd4295463986521a4c0c480911d3e215a295c6390a551b3e0c4809107ea216a31cc3291d860622295c18903a6))) (q (q (ReplayFast.packedGroup 6 0x205424446bf81f6038235cc2e50a3214f2356c671091d1aa615c90aa8d4f28ac6cc46a599b2352c1268db28d0b3a043d9467b8f72116a236c75708d9145634d8f56827f36546918515027d19a61f2828c8cc31f0c28c85428cbb121c0cc463d902a123a31dc3f50a89166666b8c7b0542358a09fcdad1b3e366c6918da9027e36ba1d4ccdf19a6337465a8cd919aa04fe0e484ff0a960ea423e85990eee1354399874b027d18d615982b51905184e62f82b905423752302c605199a183e66582a918a918162f78d6b056631c22f7c2a7052a357a2efca47148211a452145dd829e052c0154337866e47d22eac18f1f55173e1c380ff0345171e497882918b108ee11d814f1f8239522e0c3191d3516de34a84c88b57015c02981a28b53037c2d88b9a8b47111c2cdc167034516360ea8cda8ae301e40d1455f99be36e41068c3e8ab3171c29b85a10b46164c2ca82d68a6f34542e3417782ee20ca28fc1770a3d04160bb81048a6305dc40d451382ee2122278c177231913be0bb926689db05dc935401782ee005a275c1772079139e0bb86f882a305dc0a844e582ee480226fc177242112de0bb911e896b05dc5c6414582ee0512258c17722b912160bb85a8890705dc8e3448182ee3aca23fc1771c7111660bb8f5a888f05dc897441f82ee39aa20ec1772255105e0bb8e8487cb05dc2d543db82ee3f821e9c1770fd903660bb80d8877b05dc3f3404d82ee01321c9c1771ce90e060bb8e6286db05dc3ca436382ee3c0219fc1770f7d0ce60bb8e8e862f05dc73642f182ee3972067c177019d0b5e0bb867a834705dc0d142c99962485a101c1a9069620bc10142c382ee16a420b429182ee20cc1e6427b8426422a13cc03b01e509761268bc884b7142c8d54227a1ba2bd209fc3db001604fa103c46915dd05de79481771731076e17e90ae8397142c73d85cc838b26f44dd8469137d05de25884b515d9058600c806c82b711ac78e41538fd2205a09bd1d30572473a082c079024a3aba07cd16f203d03d622c810508b503a628590fc802b1c7c38d878b0efe1f1a006c01507e20032072c1d3039e0c0c791409d8c32191200ac7df03a6073c00a8f2306060bc43d1882a802b005420e80e9026d005600a85ef10fd005607a841d01ca027418280f9002a076c41540e5802a074c07240f5883a0b0407c801503b603d209bc30705da027207ac82b01d3139c26f853d01f202640a0833304b6073c10e91cd00be0ba445681ad071a1c4c35e80b881cb0b0c6b482af199100560e981cf002902760e9806f9aee332c1518d5c808b32ac6548ca0804706bc05b401d981e409461540159a3632d41518d2a801b050419980f9001a007400a8099008a41ac0114045835e1d0a011c00d00460054037801d1eca445402280f9223206bc23f84811fd6027471f876d230502760d780f901321a34254856f07023fac27286d10d6e14a422386e90ef21e8c13282c9096d011600a800d004601bc7b2801d035e03e404c868d0ade011437787971d8a0994839858f0a2214a427b809d21121cd439886c11d961d8c3bf83bd0f46129c2358536813b03e42b786ef1d8a3d94346879720e6163c27b809d1792391c844409d82ae1aa2037c14101f22404458836b06da0d84426880f0d4e2262022c1af01f202647a74015804600740a080f90fc61fd400a87dd06da0dac1b087d50fae1f6c11382630dde1b2c07b87e4802b008c3fa87e3003a03e4006856f02820ccc7f9903503621634389870b0e221d0437487931faa098c3ad84f70fe21f5400a84950fb6422411387251c91008e006801d02820ccc022802309de3fca011c0f90fba008c3ea8fc70eda1e4c3d887d702b61b243ed4045801a007434680f9035e01147e6806f01f2128488c406f8aba03e42b780990d1a02740728f8101f202640d786bf01f202642b780e50dde099476285570ab61a342548381038a3d9488a83a900de03a41038feb22321adc249862b0ef21ab42ee85db096d03a607c86ef1d8a3d9403783a9013215bc13285110a52155c2ad868d09520e040e2881f092618ac3d190890d5a1dec39885d51c9d03960d78f4e813b050440788b106d22132022c0f9008a003200ec0f9001a0504199809d01320074074906b11790076072801d001a03a40a080f9125a20641b4835f106a216a074c01d02f2202a072c01d028203941b6880a81cb027400e880b0c5203e404c800d02820ccc835865c813b007441e87d48047050407c836906be20ec3eb401d81f2096c006858723ae15bc011801d015a03a407287e30fde1f6c09b81530fea1a0404e85ef0fb21bf43f9409d827603e404e84af02820ccc0e981cf05221f741c987130e16425c374906f01ea09942e982c905ce1f620a9c7d702760504199836b05221f743478393067e3fb209bc13b096203e40a083330f1a089c3fa82630d2a1bac37487010e160c5c7bd86050c261f743f583830386122433d91130c8a114418740e5801a03a407281a701f2026405b86b70dd23b1407c86c70bbd03960a0813706d6003407288ac826f069c00680e902820ccc09b815312022264340861111e1054e0d38153125a3e7441c8587039e0bc449b86e51255054e0a981771f3a1f440b0417b990631bc1518c5482ef3e7445241538b0e054c413895f0c69054e34081a70b0e) (ReplayFast.packedGroup 6 0x243614c8cc89217498c67d82ab1a2124261578ccc920f33cc6ef82b51bf12416457828e920738ec6b54901a3f60e545668b1491fb23f45608359135123ce62988f305420ae46a94045995201142188c36808b32a4647804491ff2afc2998abc91fb0d341a589b68eb3317468045c78eb2171a47dc68d0d022c3a42dc85b1a510a1e320841c8297052c143417182e205ac0d148f98ce6203a432c86518a923de8348cca915f035c45748f593b246ec4fb48f39986331a478c9c7148e14cc52248bd98ea108463c48a18cba228242fd1d10b4e036e06d80d710be0a2a368c6d1117923be6388d77054a3572476c2b311d90eae6688cd507563322476c2a11abd23ae66688e5a0d235e2470cc0b104123766658c710542357246cd19f09050a1614282e68da31b4462a88c1855e320a432c2b719bd1aa63548cda907720ec66646a998fe0ae46dc417b8d5205ea2c8c59110c90d4e1a98a30846b08d446042398472055246bc49f093a26da46ac0512285234e90f8cdc9197108471548c99a4e23246c584391b512326219842f1b19230e6928db1040233622f9c8c31b1d0e761ce85f31ae617c46bb47e98fd209d2462c1ed0ff5230e6908201199d23060f784f4912731fc66d82a11ac9015e8488056904f0d3c7cc461181fe46da1a0c3410c2100a62338028819710a40654145836605123f2c257104d1f0613387e484bb140c12e45af8ca21f0211dc5af1125028e051823a82b71a240ad46518ca200321b1c1d906c521460d38850917f1a1c7ac423783a608da45ecc7119960ae46bb4839907235f245dd0870472463a410cc75199e0a846b042f587f2003441041db83b62a4c17a8ac89173364c66782b918e909fe1768ca704fe271a0b0c01102c122de4d388b68f9b164c2ca819885c30b8c17087cc916f41b456048199032150a45ac5b1216e3a6a3d1c7a305d62a7a459c48508b922c650189db13cd22be06d81a2915b052c3f5414f8042053c87348ab8352477c8b585d713b922a6144840d0515229e5448a5f150e1bf453348a5957e11ac55a48218fc22082451c4b915d9228606c84ee913f28c417c8a46911728c444588708faf1f5c16b46a981c61aa244ed1810511226e34986488b0333342c08d1e9133290c0fe8a30912f15e436a489585f60bdc51c4893863a0a2a13fca23143209fc51848918b5607d2447cc550402319a446c31d096d222e1a58990911306a41ca48878d1216fc8c9815a910b120c7fa4883947e290c2358a46910319bc324435394920d4c4c8487f90fe220467e820918952206105820f182921fe6f08cef041a3112215c43f085637fa1c7c68b071d20463368810897712ec1bc487d8a0248942b1487b99e637dc1068c4690f317a423c4877946247d452148759eba104c312487383b207cc1b1c6a306c521c65188fcf148503e607c8f3090df053424546ad832e1ab2436d04713110d464fc835113c921ae25089ac90cf0b247b7486589be48a427a4863999e364c1518d6090bf0e140d1485d807a111a42dcf891969216615c8c8090af1f1401580cf026121562a9824090a7154c16b484f93ca47d44f9484d93ca07f44f9484b9ad6332c1288d7490930bb46b847838f063cc2423cd0f041e3062243c19308c2121c20a48459a8a3642421cccd1b0208346174841980a0a84615483f96fe2e7c1268b60907b14642f5483b98e60ae46c248399b5a094466b4835806a3152419c4b121ed20c60de9044905f1f1c7cf481d824220722b4c19b0ad209d2415d113241520a603c915a904f0c6414584e9222120862aa84f4903b048c10c481b883a3a8240ccf2720b1180634386008ffb021403e87fc896b142c32084b4902f142c2e4c4830b9120566898e6e8c3f146c9144339870a0b5c19c861e90231554409480f8cda203a18fc31f09cd200e2a98802901f15543e346258c4a45c2405c6930b2d201e7378ffa90070c8412047f7890a3bda3facac10b7a2afa3f9c02101591fc624185cd09ae17aa3f7d09f05191fb62ec91a08fcb42440c787e48fd7030c05e81a28fcf461c20747e5a316138423f47e38cda0c741714389871209c472a80530fb11f7e02981f68eef00643bb47dd807211623edc9e51f9e27ca3dfccf70f7e32523ecc36303ed03d674480f48c3f187c27a4777801e1dda3ebcf4b0bca13d23eac5d90fa70bbc85d461398be184c6738d108f6b13a41224623835e209432b87b4866326b45768ae315be294c56e4287850e0cc431184f48fa306f422347cf81b23bda3e5c7cb087610f46f547cb9bd210fc6fd47c98872324a28fc51f07991f1e2f385e309e91efe1508dc28f63172c2e6836109b244423d3c56d19d10c7e18f81a28f472a441778abe8f2b0fc41e6478f900219223c6c07701591e2e56f91c913591dfe088811d03451df60398092865b198c196477b8a4a228a3bbc01b10211d960ca818f02e90d6e3b2835b13511d961a8834f136d015e03a900300ea0e040b6805707a51d0e0d98e508e37034c33440158be210cc00a914086b70d6c5604717824a044c258410580ee0412384c1250226068a380c36303f11be6093811503451bb640681a28dd7034c015460b8c5a18cc6c2413d827a182c80546a98d521d9235cd0d30516040c35c46e58f9e1912368c2ad0562337a361c7c50d8512360a6848c8d8f)) (q (ReplayFast.packedGroup 6 0x39e2465c5211ca920be66c8c0b1b190c9e66c8db1041a30e2169cd1f185e0ecc6bc42858b5e09bc0cd82850a41066616982d5064e06640d146d58daa0ad462881ff1a751b5615a820d0402309a1bfd16f03e21b5402983ec81530dfc16b40a5814a02a22d6c33513491616913830686ff0d8c2c2433b86760dfa193c1a3064e24121a2c6190b590c2e1a2830b119610e441748cb8616232c70b486d90da27fa48cc49315b90d1670a83451c32106c71649098292122a458c9ff03fa279a455c5d1051a03ec09748959572382c6e482a319f5036e06d828c905f108c70747d7912a49b2175c4d709c2138c86b882e8443088417c82eb154519860188041213514d64898efe84432a4c1778ac883b7076c45841df8082144429a405d80ba088441890610f860bb402e822103be0fd441884630fad01763308091043201723f6c4791ae1137e4b882f912c108de08084de80bb1984418852903be39ec231805d06661fb4043823706ca435c79182ed0fb6261c4f288ab13ed1fb6840805d0666165411b8287010e1fb478b87c28fdb077c231883105da0fd43ed4287850e3d8a11bc08703be118c41883f90fda021c621895c80bb077c33085930b2a017401e8e4507ea0fc411b8c85243209645918817120508de73c8ef080bb486433085930baa12cc02e82370a32105c9154237a4323d8c116922a80bb175425992190cc2246479180ff04b2242484e805d011e08da48cc1df08c620c404387ec8cc320c4330821903be39ec7fa892118862462490c5d105da01ba330c6611e1e42042ea8743123204ca330c83107f21984490821903be0bb4088811d070e22ca490c1330cc22484418821905d924866218411037e11e2330c21903be1984088811d07f22e1c45946618432165484088dd0da2332c638850b1ec60acc330841d047635aa148c17703460a44052802a92330fd423c478f8d261e3a455cfb711551f1e3e387c28fdb27944fb89d913f2261c3f689ee85e7289452782f3146515c624f90de80ef01dc2b849178026454a489c08d00fe1f1247bc111116712c4801435b81a612da1a9c35b06a51e3e1fc800d0f1d214e4008e828faf32e442647cb864a1f5a3e4cd851b0618b46bf418983120ee2359c7cb19221f2464b461fa10a214c88842bd8a9a2e020fbc61b06e10626739818883bf20c448c81f7245a41840ef81d90d463b5c15e81f720c2077c30f886724150af634c81bf057a1f3a30fcced2039077e0fb906110621f0c176891f096607dc83087c31972161c4ea89d91ada30b468e8d7303be245c01880410a6b1acc29a446791ee35b20fbc3f503ed103e58c903a858f187c27a8813116508d6242840e83ef20c440789130a3a04cc8948135036639e40fb8f870af2061c48f8f97046a136c86b850b00dd08d67a08233046a00f416343d392ea0f4c4be8467130108d61fc800d046a3d0248ecce50532341a489c913106224664078d709227021c903490b9b7e33c41518dea92130fc41e44907a03e244a407d14913ca1a1617c89f688cb140c34281c687a711ac232897e833b37746058cee830f06740c38867138d09fe00d8918830f15141fa8186833b061c0df813501fa247c76b85cf026606741d083d304fd1f5e2a986268f9f0d8c448445788ae1f3a1e4c52707911f4e457828c8b2311ac24f917e859704043eb85910ce6495450341878266061c0b981410fa6061c48f819d1dae1d0c670891d24160bb416589cd03fa27123e9c187026605cc0c3873d123e067476b8743123a172c90583819216241a165c9091a9d061e1658187124e248a0c3c2cb101e0ccc48e8187139a260c4e2893f1eda127c4e4418785960034099880f0666061c48f891d01c63b5c1c082ed0b9e06943e98a0b13d6263c4a28691206a209c389818123e51f4e48488050bee35321c0c381194d0b2e099880f06660b2c0c3891d01c606f47498ea91d461a5c3e98927124227344c18ead13a5248690588048fa706f47518697124227344e889cf130627044e587d3127d248649085cb07391f4e2348f690ed61bec3e989d306c2270c177900e8fa717640d587d29243282c4c78a0f128a020c508480f923a3b5c35889211a9e27344e88983138a203c77589c3139211ac79b4923923a3bd407f8101125124860a08909923e04cc492838085970fc448f819d123a3b5c418890919c21d0c165490987f2271c4f989f7128227b44c389e50d12026c41348498202407c91481f68b87170c828480f939a27144c18fa313a50b2e9058848830f1514491891f1e82061c1658ce107f20034099891d12121f0c339880f0a16482c490492984fe27344e889c51382272c17984691ae109fe1768ca6830f248c48f8f411dde061c13f492392461512493c1d1124b04cc77a803d00ea1f12491c133123e0fe41c0c1d1007a01d484287c50701061e0de81869243335c6d782af1ae10d3e4e3898713ca0d3c427491f831e3c4248ec86702661514043851d225204d40c781b312130fe486880571e823e1a481ce3b120624246c2487b9142068a1e4cc430792449429182e48f2b0fe48688794908f10fc1d9420990f6211c10582089237147464d4919803205542d5491789f614046fe49158ca6478a236c71f0be211b2489d17908bd24462dc8774921f0abc66b42098412313a0b4c1690b55) (ReplayFast.packedGroup 6 0x195e02580ac8ca33594615820d199118be3178a548c8f16ac3bd462f9f9e28da2d9c6650b65154e3a28402847f090c11f85532295182e2a982428c0323e417345ad89ae136c3f74385900609ac16b41cf8c62182c6dd41bb9b6618bc6da408987ca1f2c16b40638112018a09ac6670cde191a045cc0b12bd01ae32b85fa80c7018c035808b172a0e1433c866b0cea187c1fb883f110501f635181d9043901ae060806b00c6022c0c381bb026a469403e406b81820fe40358545039d14fe55a87af15bd073e035806303760fe405e81cf10ba418c8898aed18f636ac25dc97f01d615aa0e7c3f7039d0b3685c8c78839f02f40dd885d00c601ac17481bb025e0b3465d81cf00f90b369048cbc80f72b7c3c5807a81fb297c1a585ac80f71ebc55a406b80d606ec03180bd10ba04bc03d814100f901ee03181bb017a217403d806b025e46a41fc80fd0ca201f207ecedb025e0c1407e8dcb059a22ac87884ba81fb0c141b883790c3603f410e87010f3e190c0bd407b80d606ec09780fd01f60fe403d81cf0a7e08722f2cf1f0c0116363668db88ad7261c4da85331365138e2a6878887e7265c426433785a242b45cd419792422b7a0aec0d31c69018e0458062815f31cc6bd84291af1027e4ff89e7066e278a031c0c100c502162b58e6e80c7018c04280bd074206ec8cc803d0fa1021603183f9010a1514433808508c60fdc1a7406387ee057404f830107f202142a282e9015e23c468181971976275c6c78c3b00c6365a0cbc9d11392260c44389cc82bb0fdc08b809f07f202142a2812307061fac09c830103760fe40ae8327125a0fcc75a843b032e31fc49b8c5487e72b8c57085330b1905764f7898701d6057204fc123010a045c1f983f911e22d0c3f5854505d2118c1fb809f09c622d491843f3810a0c1c08b812316861fac1fc8545017a0ba423181bb07ee0fcc27180790b4e301c6a744e387f2299a1f9c2e902f63ad41688cbb11610216042821903b21a8c05e91a5037621743fe4085817a06ec18183f9010a372c06d8ff5063f048c0bd42f385e62892042c0850445027e5128a330696264a042c3f7022e0874182830302460ba404f81e508f206ec0ec86a30962073c231808507e600ac456840d06e21f4a04fc303043a11e40ec86a3060a045c09182e903f6118c492809f03f246c427185e5152611e423081bb07f202f43f588a1216e21ec1b8864a813f076435181bb007e027c55390f1063e13a43e94aa79a062264614801f108905764fb898713de05744f94137826e376c68b82a119652a960e7805b00551fc63f882d6954737a41d78c92953f2af48fa8af6952b076435184111e1e11fa0fbc64503ee192a549c4d716151ed630c918680f301e419187b51209299e42689971125297e8ec89a88f1313fc3c4488b94be466c4c8407d80fa02143e247d3817a222c3e988ed14bf0d241aa89a894a704040984a51a08235d2527cafd1366476c57b4197832e065445791d08c430b4477744899eba09143108488932f265c0fe88fe932f2be42998af6932b26544cb4227844e11a44d7849515cd0ce619c835a94973a2c16a925681eb407c07a4a41853631ba4dfc1e32021263660289bf187d23b663988ed19990386006802b01c2024a334c98d0cd128ee6d78d630546335a515cd9d1b6a11f46d347df9e821f7c1384a2980e202b20a8c5e702a128965198fcf1495288e14a8d60942310946f24a0f9bd60a8c6df42eb9f160bac83a4a079af231cc21d8d7e8f1b099c3c6487f90fe06724f6c00900c9038640680e093d70a546ee48e38556435c149488d88c63cb23f4c6510fd1052e331888c804f009c0a5435786ae28a20f8c05303e11f060ca87c08dd7074c3754811801a0fe447146b98b4e1ae23f8c6650fe11ec612b87b0896b19cc40844878cda121a24dc643096904f624d813c8b4700f42d145598a16156231bc34d0c6d2236337888c910f11ac44347d187061f424cbca5914a2126c4cb49e98556174414949dd942e07f450e435786920cf41ab8aa893b7075c6f549d3937634aa4e7c30308210a7e14f8cc89397078c62142b790ce3c6c04342ab856e0aac64182a91b090aae15582b118e50ade6b58d77056e31c232cc6591f29245648a8e9a937f0ae460749bd837e22ba1bfc9d70c9a0dfa4ddcc67057232d20f8c26703e126de1518d64934f1fec0fc49a581aa19ea4c7cb9b09c62eba43dc4c50d3d1e6e3cd83ec88a7114c228887a8f0313ec3c0431d85aa0c7416b498d870a0a22119c233127125fe570897f13dd26061ae828a92ff14cc57148ad870a22b2436c3970d3d0126024886c92fb16bc849427f84fe07d22d7cf3f0b5d25d655280a701560f2a4b4c1e5028916be2d7852709ae3b924afcc4d054631024aeccdf1a5607fc61f48139026407244ed0a10a2609b444e494588d62b9249cc52104dd06ae0d584c28fe739e422387f301e524de1068840926b024447e4931a3d6109491a4045808a47ac6cf84211b1524be01880351805246648c8ae4925b333c6c7820d186124ae6c5906919ad24a616890a0853b0a744768cc891b323642e64927856a41a46c94925843a0c0c8494701843a0c0c38043d1889e0f422d7cf3f0a4e16bc920826e906f078c10e4285906e0a12491c4191b1124867e78ab482d307640f886a302d2))))) (q (q (q (ReplayFast.packedGroup 6 0x230a025c07d1976018c1028717007220ac089800d0be6340c063815702e20e8c025864e818f01f46818cbb040a04ac56185f3105600d41db871d1ce21c7c3ab87190dc60e9419980630e2e0414100902d0492234c2a682bd179206d4299852d01960e8c23890990016031c06485db0b72181c117859f0e0e0c52100cd19040233020dac07d1976018c1028717205a234c1248d0302562b0c2f9882b006a0edc38f87571c6621f429984750942230a082c10519760814415812b023e1aa441d89d302f6080428885c1075a0ea2082c1fb1976018c102882b024a041467a829d0b4e00e403e8701036a1162082c2571fce172c03e8cbb00c60814082824506ce40b2415ccbb040a047c4478c7e8fd301f4031812708b10f6e1ed91ae8fbf012418347c98872320a06dc07d01b51f1e033812c8f77018c4b347b980fa26f23cac21d0b091e360338069005501f603e8b42858706540a482c28e37113c85c468f8d1e222235cc06312811ab62ca8593102d10ae2158e028d4706a45c2464f818a00aa132c56f04c901ae327806a8cf330b46b68d6f1ae644cc021850f182d19d600d801300d9168e03e85a28ce301f447b466980fa265a323c6750c8d0e260c683888c17182c7c9431780fa0c5a312c6950139166e07d89368aeb014c3c6414b8ce2052a28ac03d012605b403e859a8a273a4448044d78a161ae215bc1fb056d0a1e3218286897b428c44e429d86660a7222bc07d11650e260cd84568707018c49f433d867a3e3a121c3c9203d036e03b82428093036c74c80491062044c08f92690aee1a6c7a38fe9037a0e0c1fc84b10072195c0d1831b22c637342e5817a80930fd4024847901b63a640de804924d23e4444b869b1e8e3fa41c48249197646544158804871332ec4e38dcd06ba23d2024c0db1d3241847f48049097a23541c4925f237a3b721c4c0db1d321a6c02489791d8649a42bb8389106112f634d80db009225e47618e9924d215dc8308831203a0e2609185cb070b22a40bd404981b63a648d3810124d23e4444b90610d363d1c7f481bd07060e241b0835d070a12f480e84610a2a3a243128cbb138e012435244bd9fd20e2406d8e990aea0d743ca438981b63a640de91a724d23e4444b85770aea41847f483331062457c1c48463197627bc4c389e113e6127c25e4389a03a418c73c9122858f39ec7a9414f848209142b4807681b73fa406d814f07f220c41c1922f132d053e7f480db1f221a6c1c1828701b63fa434d836124d20e0c2c9851302f5036e0de8fe91f220e0c34d859301b620c4091810f24d21c6c0a784d702e60fc41c183f91cf2200c41985a301021f7c056414fa4320e0c34d8593102e0fe400682c707ea2bb451d40db87061a6c2c98f911fd249a441881bd07f219e4289823b0cd2036c1f28319029e006c1c4868987e202b233cc3830d36164c40b817a814302843f445238dd2098222ec45d08b6148c1e6466b8cd61a243458aba8cd72be43488abe8a7f1b3442644fd8eee01b2221c44315b5109e27e892c88470a546b4438784360d8c8e64273923601720e7cf4104e62a9c0fc4109805605dc3dc81090a7d06ee3e481cf0375075e0eb89db1bf5075e0eb8df1084e37a20ebc1d7084637920cfc3871246362a020cd1f185e01040cf4387884210b46cf419f985e360c6bc8501003d06462be895e80fb01f45d08b61165a429203ec07d033e06445c3419f80fa0e1c1c182ec83230e1c67c86a303b219d41c1858480fb19d40c88123172a01f483e8ad51dba1f4203ec191023e01f20c8c6a303b2086c58f81910cd604842648b9500c61ab40cf907907f645343dd87d0833f048433c819f0cea1ab41f690791dba0f3a0f5c4f503d61f1a577c57f0a1616943f04ae795ce10ec21a8da895cf31ec2168c7c959b051c1b381749593018c00689128fff43144f240e180c600341de87fe811b023407040db87ca036a55cd0d305552aa60c7819b02612a9e29c822294cf1514793805c94bf018c9194a5580c625c2519c215144b013c505c03900d92826027806c91ef047447b46d7841a010c36b49d780c603bc48b48f780c623da3c0c5f70f01274601c916302c202fc22c49cd8072458c87b8071083d265e0b9811b021e22ca432c30717123a6c798483b907618d443249938e0219a24c1c5ab23b914ae7bb852a92bf185c7d3493781de425233bc6650ced17ee34585fa925b01040ff86d68153076435186411fce02a2490c0390182116248cd0791d76185432247618ec20eda29fc45f08b61994336848f09dd066629f891915bd036e0cc80da91b3136c26b90f4916b088c0c345c98a160b5c40085c89163241414780210cad22b60ec90108fe3172c32087f0914311a4828488195ee437c55e485d90ba1a34630485d94121a1c505422f8a9a08ba3add1f10eb504d62bf81348a6f142c29b484d9b2641a466f483f8cce220213dc63f0ca60dda12dd1c311b101b6031806c82df05bc08f883e82df047c8fc921504b636bc66b8b95056a28ec6be827b05a2034c18d800f0b5605bc079483fa41e47e2401c173007a01d412b87fd80c6024a3f7c42116b51fae2dd919323111f4e16b82d50a251f461fa8aec80af099c02b46d7805e1b5a3cfc1d10f8a1e7a3e5c6330acd1e7e12282430a4213b23c4c1731b091c06009801b00d9) (q (ReplayFast.packedGroup 6 0x153c2368bfc8a9f2e8c28283b70e3e1d8c38c8725095612a439d84a517d62f04318854f17962e0c12b86688e0f1bb41e7803117461c1c3a182b916e51d465d18b6f0e762dca383cba316ae1cec5ae46ed97462f643838bd4879f2e8c1e78bd917aa1bb4383c75f179d1bb61e78b2f17aa2e8c217843d24922f4a1e7cba3079e10e435586ed0dfd0f3e1e78bfd16de00dc236c72f17d10f3e5d18761006a1cec59e83cf0e0e2fe21e7cba3006a1cec2368c0114662df401c83cf17c61d4438443cf80c6003425584a9167601441e7886f161911b65d180350e7611b45fc812b05622f023b0cba30ec22d7459e8b73023e0abc5e0476197461414923876324991cee282873a8ea339fc7344743974614141db871f0ec61cbc9238be88e771d8492346f9895e12b4254846f0ea61d5c350871f0df11cbe86a92428e5b12bc2548adf07de2b3a38bc4af09522c12384c4af095a459a383cba3086612b425490cb226111b6219846c8e0b0fbc23c46ff8866493a37cd0fb077d11b625684a908d91bb60908b368d5b39fc846446d88da44c2355c439087e2d5a354c4af095a48da327c72f248518fe0a3835f02e918767b5925c8be706b43a845db8c9a1e6a082c063001a03c40868104891b018c006806900ce0412205c02b081612322e4c44708b116c6349849a8b570c6425b459f932206a40d389488afb2a645718ab5159e2b745708aab0bb21a2c3d3456793f628044f3898b12850b0e2da864a80fb01f4161455b80fa1c5a0a7c07d029d156603e86ac8a9701f4384410980fa0422298c07d102d038603e80e0839f01f40e7451f80fa273203bc07d00ed144603e87f089e301f449044ef80fa1722275c07d13a1139e03e88b089cb01f44c144b780fa1f4a03cc07d00f1022603e8088863b01f418e44b180fa224219cc07d0671114e03e845284ff01f413f44a780fa1fca1adc07d06b508de03e8236846b01f411a449b80fa2212143c07d050d0a4603e8290871301f41c4449380fa1f3a165c07d0595121603e87f6890701f4482448180fa22ba0b8c07d02e111fe03e885688fb01f424d447b80fa1dfa23ac07d0df111c603e851e88b301f43ec444980fa1d0a223c07d0b55107e03e855882ef01f40bb441d80fa14c2209c07d09e10fde03e84ee87cb01f427543c380fa139a1dec07d096d0eb603e84b0875301f4241436d80fa12021a1c07d08fd0cf603e8458866b01f4223431f80fa394218ac07d083d0c4603e841c861f01f41f240d980fa0362186c07d0779013603e804c85e301f41b642d780fa0bc2067c07d019d0b3603e82d6834701f40d142bd80a2282a053c0a707410a0621d87c884b701f48cf84848483140c7b840a787ea1b84053910f00fa3b1c1b5836102f20fdc34e8241122e12da120c0a703860c7c2db41b598aa31dc63f8c051c361b5a053c0a71d8e070c2db836b06c20fd41fb8fe7048206d2053c07d0d3a3b1c320825b05ae0a0472a8271014e0c143bd428180fa3b1c34e825b09061ec212dcec706d60d840e183ef07ee16dc1fa825b0afa44440dac30502f21a7423b812306d60d84180907f050223c40da42819a9a1a94422891712fe10ec21082cc84b701f434e825a84fb01f412e84610346472c1e6425d83364782125c96715c22aac56e830d14f509166a789c51386270419a901280230044872423380fa06cc258422f91fe2792100ccdb04a236da0dac07d112605ec320881a81970044065413980fa01dc42b410580fa06cc37640cb804208ca064c01305020b82061c6450c32246205ec5cb0d9a30fa023c0bd15ca032402380cb15bd011e61e80c9017a2b9446888cd164a2c841fb83f507de259c5708acf034e3ae42ae86810aae156c2b6809b0d6e38fc35e8a3f0dfe1cec3888797222a3f2c2c78ab50a1e3b1c1ae8aab0276417483786ab04fa112402386d30e5a0f0a05ec07d0c5203240ab8c3d017a12e41fb83f507de1a544b38ae1159e30e40d38eb90d6e1cec7b28c31227e1c7c38e87631ce2129489e847b08fa092461a89171a0a443c27740bd987a03240ab862915be30c47468c3318720ec43c584950e3a18fc32987491ce204e4555913d068630bc0828c0500fa0ccc61e8c330a963a34618913f0e3a39c42b38249181e30a412e8075036a30ac18c8aab048a0c4427487050d7a02d44b380bd018624120dac2a1181d041601e90f918563ec45ba8c34819326b40bc8c3901922b7c4d6810509262b940da8c3d04023b0c55a8c2f206a47d41b3870b08c62aac37f903920460cf453d8a99044a16bc80f420184a2303a0dac091147d041608284a70ec630c4746924c820b30f4314862d0b9630fa064c07d01922b9408289ad18622b7c7618ab50d2230e40d9806312ce06bc74683b10e3e1d8c253847b016a38fc619876d08fa130c61a846309ca42fc7c6410581922b7c61c91c915ca1ed484185b10b4a0072064cadf0192032e2508c3881932b7c031896701922b840658add0926390a065c9ad0c523e1430e890908263bf42e5816481932b7c03189670d060fc45678aed1c81031e03e844f061d012e03e804b19b620ac0fd8cbb040a049408f8063057236e444982b30b4e33d460387dc809720ac65d820502562b0c02584350be5012e0258d030be620ac01a83b70e3a39c467a81050402234c125854d0f96) (ReplayFast.packedGroup 6 0x2e4c08a8b570842014201fc4af095a113c3828ad08013000c1e784ab095200fc00480c1166a2c6c0918b37162e10ec5ad871f0ec6129431485ca8183000c0958b96801300fc0018001079e12ac0048bbb16522ed45de8121176e049c5a680c708762f045dc8749247500260048b1b055a0a541538b17164e43bc5954009807e05dc27d800300122db406080370416033439c86dd038e0ab412482a716aa147c5e340cd80062f9c9218bf8801300fc0008009248a000401f8009055a2d9a004c183079e048409380c7001200d41568d0901990026060800d00722d5c59f8b53084200220bbc00317ee2ce45b8812116b204ac37f403f807e2cbc5b2812102562d3c1568bb282bf201c4be411588523cbc3d0403f97a6000e08a8003171e10d401f411580062e3c21a8035019b2dcc3978b6880b300045c84011837a418a001c003169e000c08a816d002205b401e8063023206fc08d800d00b200ac06a80cc80b3016402d83cf019a01742d28efd078e0fea08ac00300b2018c0068317022a059c0bb87f8822b000c031800d007a118c18b87c500b20f3c22b824916ca033420c85a51dfa41e406a8115179e1c945ec810900561e142818e59078e057a066c03d17a2106439a874b019a43e45d44317879e01c4039831f215212bc25584ad0952122c58383ef162501660008bcc80070f3c00185a5168a3bf402c81bf022a04041d64115807a018c00680d5068e00aa02cc0d5022a01640b68e34822b018c00680d5007a000403880a500561c5c02a842d17bd016602c81930b4501661e785a5063e3bf2002c64f0eb9000e25584ad0952000c5a9841b022a11bc00285530ea501461e784ab095a1e8438c86df0e8a100c06680c51692474416082d10cb5002e02c801b007a059c0b682908013000425784ab095a2d6c38c87250e8a100c00580c507ae00ac0288bda8007002401b8115000600fe25684a9007d045625684a908360c5a004c00908c612b42548b7116d6106c08a8b1b00620c5e23784ab095a1d4c3ab87450e3e133c200411580022d9c01e8063023e01448a68317001a04641f4847e801300245b5841b0e59002601b800909f612b4254811f076a1c7c3ab846f08e6106c2fb8bb8801312b425480091666106c58d803fa1962d6a004c4fb095a12a4018800921960eda004c41b000710b45f7400180020024001859c8013000400484af095a00e41d8811517e22d6406080d5001a000c1df803f062e00aa08ad08d00070e9c08a800287630e9c000811507622fdc21e83c588762fd21d8c3a7095e12b4254843508de102437c43a780022f5c212908c800304540008bd317aa106439887270e120f145bb8b4f085e28cc5974001822a0004001c6a10e32000c1d38be680071ca439984af0956000c26683d4874f2fac5f48501085a0ec2000c4af095612b43548709077e0e9c003800109960ed438c872507ae2cc45198b7883ff00bc0ff81c6822b002408a8be5001204545e88bf3095e12b4280924300061c941df871922f5045608a83fd165e1aa4212c7290e6610662a78bd887fb04541e78bd9179e490c39887270e1242345bb913917ad060e038807308e9045608a84fb07fa423208ac1150d421c64874818316e1045625784ab095a1aa438483bf074e001c000803f09960ed438c872507ae1c1c5988115079e2dc489c8b5e822b00e4060800d0256045409383ad055a00ac15080df174d0ff635080030e3243a45b443dd944a012a004c65500120f745a7400987fa002432a8bd324761d1c393870916ee12bc2128bd707822cbc0958418884b0f3c28591ab08332ecc1568b6487fb19541ee8b4f084a2f521eec0090caa2f4c1fe83bb07ba048c5d9829516c90f7601e83cf095612b42548ba919f2436487c8b891eba05e458940098caa002420c8bd4801312b425480090e8e1d5423743c5a11a1aac5eb40098caa12bc25584ad08061004005800909a613441e287290e660f745e7465b974a2d0232ac4af095612b432d841b0dda100c20080050ca91bb625784ad0e8e1d2c393871f074e0efc26590fa8cb7196c2108bf50cb6108421486ed019a1d1c39387068ddb1bb435486a10e3244cc1e78bfb175a142c81946ed966e04845ab465b8dda1c6435087450d521c24846923b0cb51bb625584ad0dda100c2008005099f133c1db46ed8e8e1c9c35487090dda423432dc65b0e0f423438483cf0e0e492c89c812116811c1e3548b170b3a0f3c285812320662c6c5948295164d1bb63a387270e121aa41e7843d0cb61bb459c8b1d0a1646ac59482ad16351bb601a843d0e8e1c9c376812b16e21bfe1568bbe8ddb1c2451983b916f9196e59a8b7b14662fda32ac009099e208c1df4183a0fa0f3a063c44f217a0fa4063417d885248ea0afc4a9095e2c141e785a50b6a196c0c1817d0caa052485b89b902be2ac21a3c1791cf1057e1a3815e8d5b142c2ca83110a8510be218842e8d5712bc25687090d520efc5bb8b2f007e085401d806c8b3b42343548b388813132c92d8752819b167406684088c6313ec1db446d895612a421d80350a02342a21ec6ad1e9910be25684a90e561aa21e7cba3079e11b45ea842f087a2f4c5a78b65055e048c5d9454fa4862f3a236c3cf174610e435586ff16de0abc0918bbc879f1bb41e7803100c61c1c3a88ba3055e))) (q (q (ReplayFast.packedGroup 6 0x3a7402582e91286279c42e85f2813f08240318091018201f406e8fdf21a63a6c2d3907f018e06cc24187650c82190c7fa8021002602340068ec302f205f425b82dd0d860814231809f1391037610481b3012203047f38acd222101f604880c11db2076c12e807d041206cc046809101823b0c09f86430c8205ac06e88dd04ee208206ec2e901ba1f5a13bcae7022e0a7212ecfdd04ba05ac06085a100fa08240d9808d018e0e240968277026109760b580c100fa08240d9808d1d86191c1838f31018e3ed41f1407d9db208240d9808d01220304761817904ba169403e83071fea03fc09f86430c8205ac14e85e905b2012c4e4920b013d0a7608a858483b73f9c888407d84120234761807d03b6237203ec25d041206cc04680ff1f3e39bc20881310cca19cc03e827780721fa212ec0911d863b6410481b3011a03042cd825d11ba076c7cf84111e46179c7f3867300723e2c88888ca84bb02447618ed912ee08240d9808d0182018c0bc830701fe097404a819504ee191c33286730936165c025894313ce21747cc4277832a2a4c2c284b104da05f4476425d82e204fa104c091011a09140b98fdd04110916087825c8413059c0b980f101de06cc04680910182018c0068ec3075a168c3fc830d0a42111c1228fdf1fce0822122d07b21a60b9c1228585010d09760868111030d092e62a8c8104a231ca108c7650919051608781448417359c66e82a119010006000877882fb190c32082cc82ef05cc6a740d782e620e2066c0910b0646547ef828f01ae20fc1f58170811b018c0d980cd02d605dc046817d042215e42bb820a842305f40468177060603340b581b30422160c13b821d07d6152a108c06302f20fea105c30304ee08740338113082505f604680c10afe018c00680c1019a05cc0b5808d02fa142c048867306ce07ec0bc82f10fc244443e885a508f22014063892a82fb145c33984490afe2bbc2bb825c811b03340608643093606cc066816b018202440bb864307521904166817d03460eb41b3830320fe05cc03181791016082c1088f8d043a1144223808c842306cc1d6830320fe05cc199800d042201a4033812b08163f9c888827110421664573824b1105082e0608643060614420bec3030226040441e85eb0a4a08720bbc0cd02d605cc06086410c860d9c0d98063001a05e40bb82cd02fa05c42e7831f041601d439f8555070e1464001420b8c82190c16683a90f8a00e441e822282fb190432182cd075200340cd80710baa04c43e38069005605f4105849b0435087e10f8835199d087e01b803318e9082e1b181e30bd612f422886be82fb1f1c09886410c86104c1f8847d10f20e1a0bbc0cd02d605cc06081b300c605dc0cd87c702fa0fac209417d8af209b42bf821a82ef05dc066c0c102fa20fc1058ad502ce03c407780c103662a4c10f8303001203342908342843f083c0708223021a0eb2107c12302fd082e3c7880a82fb3f7441f80c1012206cc0bc81750eca3c2c0a4814702861234786812f1a0a3f9c8888e55241a05f44924209836601dc3cf417d8f1e2b5209fc8ed053a290462a40cd843a044c08f8765091a0872060c0cd01821b42066c64b06ce08240be8f17019a0304031817907f63a6c69a819b01560fa44948461241a2bb409f4209818205ea0bec64b02ef018c006891302e103360668063001a214c349910f0b2d04561c98492819b0304048883b019a018c00684eb0a690336761806310760d9c06681b301220c1c90c85451cf605ec1688483051e47a4010801b0d1103766538f9f05d9033641d80cd06ce0374084c17b05a21b4206ec04b02f63a6c69a89ee819b3b0c18386d0818f24c445e91ea818305cc325405980c6253a028c05115f626c42518ade80a3235c4358ae4807f11741e54009821e046c2d14005883635ea001c50b075213d2000c003172e000402c83cf0a16146c29e803f00020fe400680590a360f3c28584af095612a41fa83f10d8e2c22000c001000a2f34000800500062f74004805102462d42028c001000a0f3c5ef85cb0c5211b45f14009800200145ef8001000a2ed45b38009055a2d42004c001000a00245da80d5000200145b382a721da2f12004c001000a2f8400480cd16cd0016002805117e203045fd84210e5900160638051018200240668be9000a2ff2066c20d006212ac2568b9308421e8438c87230e8a1ad44f68402818f01440608009095e12ac2568b7116d62dbc08a8421167e00f456788cf15b62b741e3886e80a30144004805f000612b40638b6d16e22d8c22783e1041e0332063c0030012017c02880c704120f8416240c780a2002402f8003095a031c5dd844f07c2033610f89f0818f000c1e780c70e360ab414a82a716aa2eac8778bc6818f035406f82ad052a2d22060cb6500a22ecc1568b4f0182034c14a8ba881832d3c0288bb316ca0a9c8768bc280a32e3c004800300a22fdc5b680c117da031c2108bf4818f000c5f6811516aa00f410690690492046c08789d7219a0eb45528b7a8183000c1e780c116aa00f485480d51c6a018c080811b02ce00341d681088183000c1e280030f421c6415086df17563a242d482c1174a2dea028c3cf095e12b4091805117f62d6421d80c117e2113c38d8b0301ba0fa41f240c196e205f43a5871f0fdd01460918009007e) (ReplayFast.packedGroup 6 0x1065738c750862362a013ca7f013e25b2005c00b00b601047c8802707f200340fd8c7b1b16037c21b84290206367a06fccd720d209246a48839219e166202dc00b0366009c1fc800d12262d2a020c3f50a7614e401383f9001a161c57681010082085c033806900162d2c0d9805b07e20f3422e840d1026037c2a480f50c52050c2e6843681eb107c368405b87f20034015805b07e2451202dc00d203a204c3368673010202b42aa404195da3e4429d8539004e0fe400681fb001638dc099925f04260104400869307e2045402d817b01ea43441e641159fce0b2a02dc22d070901062e58041086e092429f404186f20d4c020400b801604543e8802700b608641fc80d702dd045600580270a76085c3e88cd71ae20abc14a82a71b5e358c0678d7c8223046409c400b8a7204441fc800d07e2002a088c101004e14ec1fc800d08be12d403a802708be14ec22d80d50bc20fe400684b500b604440078153022a440c04880f5047d04561fc800d004e116c08880d52381044606a803d0055002e1e6801b001638d2081caef0205009e01380fb8b26040a067c08521f9009e1fc80fb004e1a9466c8db31b6a09446bf9103057231f2013c5390a7605b4088859507f200344298027050205ec067811507f2003436383f51f2206620c4cdbb049a3542088c3f9001a214c0b68cdd19be10e43168ae481f7161c088816d031206346078cdd19be00c43d98e7301f5063666c818982da07ec83480271d6904561fc800d01be463c2b9811482db05b46c84027804e20720b6c1110a7614e40fd85871b1a333c6188503005e06240b68869038e153436c8d431ce21594319818d1af105b60fd8d8d199e0444618802f03120fe442282511af2440c0b68820831b0fe48818ccf0a0600342c386d91ce206342b0862921fa20820c6c54909ea169c4104189999e0fe42c38d9308ca21141288d79220622e20b6c0e9010a1e3a0b5c02f1811045624283f70c7a114432e4111822a085c09086d082170fc432b40cf855a2302013c53b2356016c08e83f508f2042c1fc816b012204441d6803d0a7200342ca859307e2149c11b84f5004e11ec0678453090e1b1c11c82f4804f00340ca80530aea18f44d386eb096a009c75d827c82d7044408e83ad001a19c428a80530ff1042e01e81e9021639bc1d686ea82a322dc6b5405b82d614ec8d582150a720fe4006816d031a063c02d815100ea073c25a901f1cde0f242bb85950671054601e83f9001a00ac06a83f108b9016e0b6818b02a200f429d91ab0a720fe4006801903d2016c86886030cf618f425a907904ae22ec149416d8a7646ac10a8ea682a314ec8d5853902d602440b3816d007a0fe40068151031220540858290831325f402b909282a305b40b3844707f2003480f81510af20d0a0b5c1fb07f21f448fc80d78492035c802880482a300f480f81f90e7e26940154143843e20840c4820a822b072c1fa85cb149a14e41fc800d0a161a4c20e84ef0b4a321c90641038b62172a07dc5050f3102b603a902c8153143c3c0408580c6011603e80ad06ca245c0548e350c860fc42d3828d21a2301c320833315263fd407d8f4707ea0b4416d81f508e2104c1118653031e11d48f18085008a0cc207dc0a9015a01f41b285a7122e0a341b083331fea418402583f5216a481c42740a98b4e01f40568365122e0a341b083191c6a40cc28580a91e7e194c8f180c714f603ec081821b05aa42d2081c04b1406279c17c804b1392280c50089e7128621146a6885b0d0e026486d901881f701f40568365122e38d418c80a91e7e194c8f180c7206613642d3828d06660b740be83e707de2e2419840a9a066142c03e80ad06ca245c71a85a7051a43441b08319180e190c320833302060b4416e80a905b63ff40be811504da03ec2208a0b030e219c2b380c707a2203c33c40fb834a3bdc43a80c70ace0ca443381bf08ea03ec81f8d708207142c1b289171c6a169c14683610632190c199804b028605f418e85e904363bdc08141438a16012c48b8e350666470c49c826f007208742b380c71f1a3bdc2318477069d03764228c290766216a056c5a70c861904199807d21b20a3c48b836b015a03741fa83ef0286142c188854082870a3c3808e9b0206219c8758cba8207031c2b340dd815a01f42d3828f122e095c06e40fb838a0f4c05a8e3f0eda1c4407d82f7071903ee4d58ac5105a2b1a06ec36b0b4e0a3c00d828b1d3643643218641066603ec06680dd05d212dc8a18b89020615fc063804b13dd040e2c9804b15da1f6a07dc6430c82169c0e985af0322054432684f51eaa0fea06ec5a7051e1c04145801b019a017426b8c0d1886482c42740cd86c607d2056c07d0b4e0a3c48b828b00363a6c3218641015a0fd41f88471171211e40fd824901f502b603e85a7051e0a2c081801b00423a6c60380cd01ba0b4416e81e3044605f446a846102860fbc05687b8828707ec48b824907f60fac23a80fb95da47e206ec3030435033603e85a7051e245c12b828b0206006c60386430c82074c285831111f213d40be81910af6104c0df83fa8183302c66e409f813217ca046c913026101f610481b3011a03040318ec302f201f42d380dd1fbe434c83f8e9b0906008400d814301f602547fa87650c861904063809f0ce6033408a80ad0f86)) (q (ReplayFast.packedGroup 6 0x53e2ad902c80af014c92e40039a9e09240a890f1014220e42ca857907f2002c1fa83f1237e000c6448307203e2bb2001d0f1001a147402b8003111a192c0dd8ae4828b00f40a0c0631cbd00166be80051af1044601d810d0221043e069805301e503c6306833a81df3a6c3c140d991de0b9c1578298817f02fc06c40df80c6046c087845681bb01f42e5408d80c6014c0d9800d0119029601089a480ef027c0c340538122014c07780f10366018c006824501ba01f406f814709da172c0528141028a05dc03b8575061a021c1a889f7140a1e220a2c5cb03721f5c6bb414186be1ac206fc17301bd041616f87c281bf014c12281b301de03c40b381a30a420f0c03e80dd0d620d5c6b581770fad037603e812300a6091407780f102f206cc06e85cb01be14840b382d681bf01f406f81770372220c6d740df87860d7c0e840dd80fa172c07780f100a609140d9816703461484091805311920ba41228179036601f451f817700ee182c0cc4053820a047c06e80ef01e2018c00680df00120874052805281bf0244082810f01de03c40d98063001a14840a280df07b5041608281731f5d04d614e82e4820b041406e8222820b04840bc806300fa019c006810501de03c405281350792407c5768d710b96243c6d741358b961b343d18d7681bf018c006896881bb059c078800b01de05e40d98063001a244c0d180a507f5036e78b84168143028409a81a500c628342a2852908c6036c03e80dd029e01f419982e907f64044182859f0c5e037c2b789dc81bb036c03e80a1026a0694031854503f6372c506812b0a0e037442281970d4a216c33489170872050438c86df029e0fec0bd8c07051a0b041f281e107d21a9a0a7c4c5022f029c0fb40dd814204d40d2910f00c628340a880dd098e13140a783210c8903761fd901121e1036e0f580a1026a0694031854503f628340a8812b024604a418281171d6a21ec12d817907f6404406d80dc83d7028409a81a50a8a0ccc0958463024604a418289cf1d6a21ec12d817905e5069623e8536826b02840058135050e1562018c031006e303a0cbc18919bd04d61fa8134828330a44228031076d04d61fc80a10cd20ccc174846300923ad40cb40a1826a0284005815105d2118c8788d4f0c76065209ac0a1001616542c9814102a204d40d28530826b02841fc8463026a0fc432581bb15b225cc57d85c3160106560248898826b0fd4050c1350142048c0dd8eb515c904d66e58f53014304d46e58a0d02a2192c28590f1222240440508fdb07f504d650681eb032a04d413841eb9a9e1514182887b03d615fc29841eb837629220cacd4f0a8a0c1423182e90a5201f44c881eb062e28e41618194862f1a3c0d48c1b048e15bc50f41eb80fa26442a2852905d2118c52d8305146e06a41618c10832b01f44c885ff0d0e306c3d587a90d1e1dbc3c981ab0b1e15bc50b80a7143905b60b68dc481cb03940f5416b806e05aa064c021019101e60ca807885d7047c17542278972089a188c38b0a2507ae18181ea861f032c50742f580c613aa03cc18b00f107160e282aa85330a641588c5685cf320c6b4829711dd0b6e4a882ef128d08a68178fc7030208a43b442cb837a4662162c37300fa0dc2070c2ad054e31ca03fc09100fe1b0c0d9816713ae0382116c4fb0459067e0cf8da11b52106c6c6429f957e0d2c4da429d9e46178c86b429385260be4531429394ba0bbc53a4291a41e24aa037c06f0196243466f428f80921b82140c66d0fc60d6c17141d180c6074403a803d200624cc0698301226a1e7a0e8c03d03a2024473c90f90bba0cb47a1427d8b4a1f9a12dc1f706f1036612d8414817f412c06c404d8032003c05f806322c6013213bc2a1180909d608489d2840308046c0426fa0961202136c9e513b20cac4f0425d8a162a4c05d42518446002c11fc50b162108e646c8f1a846f002c56a40e9810a03a2116cff11ff218c210ac0ff228d08260318668840b33741518d6683e72a8c1d78a1083b7142c28e80ba806700dc497402d806a00cc016415189c2136405d4115862202ea01fc3e9007d032e15784228177150c005853c802f002c00b8579030e1ddc505401783e6002c0ed869b05da076c349869b001615e40f98017123e3b5c2598f9709ca06cc1ba8150802f076c349869b0af20fe4006877707fe09d474e80cb03362aa411880bb002e04542e585b306ea27a20f9c1f3007215e400584fc822b00ec08a41f38af2076c3328f9f0266034c01e88c483b7002c2bc81f303b600ec27e41db8016081448f8f4103b6002c0c38257052508162858a6683e7076c0f9813302862aa425983ff1cde173c0df8aed0c2507ce00585790a163c9c554827483b7002c2bc830f03b607cc0c3891f02663e5c85841f3801615e41fc899283b715e400583f903b613f407f8701007604c40c784c11e820b7416683250779076e02e800b030e15e416d82dd059a076c11887e304b1076e1ad813283a7018c4bd41cf80c600320e5d25900163d8a0e2c31911dd06de0db863e834b000c356851d0c3647a20c8c46b0fd5063611d831b0b9105b615a829e82a707cc02541438316231a09cc6951f5104660de80ff2201045606987fa820706f4751869701eb172c36840dfa40628d43ad8a1c80a7014c514409f8016088a02dc68b0be5) (ReplayFast.packedGroup 6 0x2bfc1bb80e7027a194c579402595ee2b8457e81111366056c3b48eab093e059c07582ef01ee2a74556802515fe0d640b14167822226cc57e80b915c2069457f816715ee056c3b48eab24420d8407b8aac82cf059c0d2c0b907422bf4570811113662bdc2358fa082232bf4570817915ee11ac0d281c302222bdc5708881093a124457f8fb515e5070e570817915ee018c4b783330c46070a0d2cae115fa05e457b846b0172075457f873d153e0ccc0d241d595c22bf40bc8af708d6018c4b7849d034a0ccc4128f130c1a2af41af8aac834b2bf408882f91579044635880b9817206944d940b985d2044457b80b9157a3a44389876f15c2056c57e40b9834a02e44d941a580c625bc0ea811115ee0ccc1748ae100fa2bfc3118afc8173044457b81d506660ba4570815701d62bf42358f330172293a088c1790222172c57f8afd15c216fc4d984a31b6904460bc89b3014e07ac0888afd05d207541998abd071e1c4c35e86cb15c203ac0148f5115d6017c0d241d583aa26cc1748ae100c605e44b78af7035e0a1c1808afd153a45a40e1428783aa26cc0bc8af705d22af474887130ede070c031896f02f22bdc0d78ae109ba2bf20eac1d506960d641aa8abd15fe48bc52242338b4e018c18091d10e0222aa0eac15715c203ac63981231c6a035400241c380fa2bfa0b3c0a715fd0446031896e817304ec1b08aac80ff03540b34069801a0442033c06703860732033c053039a019c1fc800d00d2203405c8f9103660fd40ba8333012201fc2318870839b0fe438081b300a6024427882f5028e2ae430241c39f22027a0a4c049013d02e605c8831013d02e612480b90016052205cc24900720fe442591630386073423a81830172042a0e6c24900720fe4006807f015a329a05cc2490172329c3e0821a838709240a4c2f5109503f635990b901f903c634e81c3014e2bfc1cf83a106ba0a1c55640e781ce19fc1d08abe81cf0e84560406b8b7e06b41748b850e1a1e7438787a50dea0c0c16088df11b627cc1a681491dd21014078806b0c12181c27b852f0a6613543ba86f10f0a039c0ea856281cf0afc15d80e7039905261a6868b05d2014411981b30292173c04a85f2853b25c44b6897312ce0d340d8846b093a12fa121c06312c22b0431188fd0122414a119c23315be125c57842338b7a188c8618adc824f01f456040c981921e8c04f84b900c6049a0f4d01107f5049e4df83fa813f1e8c174880f013e02e4064ca6f05f22a0205cc00b1ffe3d1a04fc12707ea19ac3d180ff0192203c2c3881105d2026404f80b9035a209c0f4805f00d2277c71f876d0486014c11984790d85090e4da89af136211a437b41e9824e0fd4335809f01320ba406487a301fe02e4413822905f226d205cc66b157e2adc55d8469035e3b24261409f824e0fd433587a30192203c00582e9013e2afc55b8abb08d206bc26190610ece1f0c37481d91e760fc4559409f824e02641fa866b0f46203c00582e9113e41843e181d901720ccc04f805f07b2096435b82250a4502e60d680990f6e1c4c35e80b900be027a093c3f909bd041e0058f4681930324174809f101d032617487a307f2161c408880f188607a42f489cb1cde01a41218127030600ac08383f10192139a121c7a305d20fc4121429980164592146c099013629e211dc6450476192a061c57910163c9c06d80c2850f2bf437e8301153909fe57687ec84df10ac63942678c6e0d3432c424599ba21646dd4237888a33da0f9c2ad052a32320f1c04b24150676380833d02c205520b2c6d10ba201ba0a5c35d22e504de2c088ea81d317ec5ce8b84800704dc0748002826f0124005830701fe142c40c4129a436315207ec1f318e1036e11b80da805b00b462d40db8a16072c2a28f2701b61c0a07dcfdd05e102ee2b786870b1d027628e80bb012203ec094821311b2030c109851d0a8a1a4c04e827f023605ea061c1290426092404880fd029606742a28a330b5e0b6410988d9066614743498579059a18641fa8629026e048c061890706160cc209bc16511e604dc1be8406833b095c07e414b81fa04a4109836b060d04a607d84db0da2435c03740fd81f604a410984d904b242740f1922103f6024412480fd0f460672094c0fb09b2096484e826709b6238c46c80090b8d03ee1b2864a81b7002c06d828701f5036e1f8807d0b260fe4349800b0c96027406d86451e2e0684138824500ba02841b58585029604a4137424582c21c0401c81550fd1066623b810100d2059c0cc80a48453014c77f41f7823e20ea0f6ca6f03fa29fa0f5c1230271078662a820d18fd0746127861b06a506ee0e18ea2834b06fc23b90628347172c41d41999cf20cd407980d5007d065603183fa82e7198c1cd404195ce01046c6416780a609e20a6c4a1045102260d48495168d000e00587df07ea059c07d800b1cf63d4c00182d50b8d000e001859304b205340a8909d0b2a292c0b380fb001639ec7a980890b8d059e0a683f900a600f41f8811b094d053602481670006096411880fb00160fc48df808f02e6000c12c8231001639ec0a8857907f2003413383e5060e07b416c814d0c4e1f320b3c1671076000c00585790ad209241f891bf02ee117c2f4830682ef2bb40b7417390ca11e20b3c55901f703ec325400385d2000c1fa88830329)))) (q (q (q (ReplayFast.packedGroup 6 0x197c2f2411d812a069208ac11d0229072e32f8246801b00e400640558cc6015201fc19b007d041656480ac814b014c08240138026029206fc05301bd070e02986708383014c30e40558cde0a0201fc055007d06b620d844280af2b2402b41ab8d663bf40eb41a590c23da20cec7bd03020702028c05113f10666087806e82d700f408740b7836605d2058c2890516006c8214033816201f405b402d806605ac0164183850624a20b3c21f018220840b2cc0b198a38ca060c0c11b2101a66028c67084e31fa031c06300d1058e03181e882c3018c0ce414b80c6052a0adc1cf0f1902960e780a4829f018c0a740bf80c602fa0a6c06305b502b603180ac81af018c06b4149839e180209ec1cf0dc9049e0e782ea822b018c253411180c6245a085c06308ad041e03190d0820b073c36140fb80c61df207cc063147903de031916281e3018c81640ef80c6400a073c1cf0f8900ae0e7802a819b018c4a640c380c6254a05cc06312a102de031893a8163018c4ad409f80c62552049c06312b10226031896080ef018c4b9406780c6255a02ec063128501261a981d10c91011688885510c3d009e4fc8987094627ba00cc7bf03e608da00bc03501da399438f8f4d077236da006c0630306024a002c00511d5002e17b86848007000c741922d0016019c00580031e2e192c74186150c3600340d0910f004e09ca006c3f90e02289430887df02c9000e00583f900061c0403580170112434c5128161007200343e28105009201f4176827911b9000e0358003003220fc44d80fb0c36427440580db04b201da00cc6930c8200642858114803319041fc804500d6000c005869300ba0334439800f00324184170408986ca186c44d406b8016019e01387de80071a4c0018f46802f0fe40e681612059000e06d8003002d009e1fa802680a3018c4a0898713e605344e340278292009c033806b1946049c033806b1946009c55f8abb0c520142035c0270092019c518807d209203c2033c049004e2aec4d4806b1c7e1db4335806680d7009c031896115760fc47f58ab280cf22940d5405184862ad2013c3f500a2009c031896d15f2019c0358afa80cf009c56f8693004e019c031896d035a2be402882e913621a8c38986bd016e1c3c37a834b071619ac00589f3005216fc10180eb15d22bc415f85e90c32083416683910aee118c0448ad280cf018c013817912da014457c80670c5201ae0358ade80cf05e403e8afa80a3019c005838b0162203c3458051004e018c3e1809f03b206b45c287130e161af437483f513e626c405b83f115a6026c79d882714fe07bc1948a430016005c0e580c31aee16f457d40b79d720fc456940b1804e0fd457c409f87ea25b2033c0ff00cd0146005838b101e17a41fa827e805f083415f402780a207f423187af005e002c013807d013e15e4887883f010a03e4451409f88c61a4c20b82cd0c32089c73383f101dd009e02881fd0972018c2f4802707a501461c5809e805f014407f802f05d2019e0338228805f03fc02880630d2206c425c839503fa1c4c231876f00ae017c05883d308960fc401740b180a203fc0fe846300ae002c15e901e80a312e41c5800b101e01443d7408980160e2c40781ad072a1a4c4f9808914fe3d1c8df8017203e1f7a044c70b0dd21c4c3a08fa520be0eec80f8a9a804f0fd4013402f95ae2b4c4508ad0804f002c1c5880f15da07f457c8ae900522b7a005c00b020e1a6414c80e70716027c0138b0115f625140fe402787f2009c4b8802f01360fc456b40278016041c34c867d01ce0e2c04f83f9004e06b41ca870f0df600bc04a8185013612cc36781d913320fc454b402f81ce002c083867d02b5009e314829c80170fd4005802f01ce0e2c04f83f9004e25b40fe846307a6014c0d9810124be0eb40858170804f039c1c5809f004e2a0453f805b03d9009e1fc80e70716027c0178333004e04f202dc46b14f5009e38986bd2275002e1fc80e70716027c0178333027a1c4c3b7800b06e20fc41fa865300b619ac01380f7127a02244b5400b87f2039c1c5809f005e0ccc09e87130e821af4005858710224184047808107e20fd43358027036207f423180b112ae25941e98fa50776180a058c28d016d00be0fd802f049202c46668c0b1af102c601780e7071624d4005922d113500be07380b90222353c1fc80e70716027c09e870d0dce1c2c374811100163604112825504a613dc017895704c60fc44b2402f844a0fe4073838b013e04f438586e90e261af40058d8103f6161c0d68163013202c4017826082c7058c1f8828c82c7039c540868b02b70e2c04f85f2827b0e3c1c681ad12e1044607383f91296291c50c868b1f3502e61c580b920a500be01781de81ef06b414685f3016e1a2c71f89b50e2247da02dc94b148e0a3402d40e787ea039a078cac1157e0fe44b0809f01e1039e1fc80e71f22258455d81af0fea2b0455f809f156a172c8b48d7706062a42078cabb0c462ad2073cf9107ea0fe44b0807d13520a645378099157619ac55a849f038102e603e888a804b2b8457e81111366009455e80b90b222bda05cc1111366009455e806312de06fc57e80b915c2204407582f9005231c45758fb70076066452f9064804b00940538afd15c216fc08889b3004a03c4031896f034e02e476883330716) (ReplayFast.packedGroup 6 0x1c6439286a5057233046648cd310122454064401181ae09240678011007201140268041004200ac03a8129194e0a5c0b182b1032e021405d402180420294088404181ae01040228011049200e40898125075a1ff403e8057034205e403d80d7008a092413581d50b56208203dc04504920044092811300ae00e402683ad005603143fe817900fa055c07b854b012a017c06780d70a02087c1db87230d8a03b462a85cb18fa0ba41998c83041618b415188fb03a631bc05987e506022b2a02bc01100720924022804d022604941d6802b018a1ff40ab80cf01ae201435281290862015c0cb84ff0746211202bc249100a01140088039022604941d687fd0d4a035c06781290862013401580c502ae097400b884480230924067801101ae011402b8edb04f60104352820b0aba1e2c09c80628023004406b8249008a05ec02b87e51d26433a008c04500ae092408880d720560974449804501ae04cc02b8edb0492033c13d804105d2045c09c81df002201ea022cd4f00ea035c1248045020a03c401c81b302f205d43b28211028e077c52f85da808b011406b8edb016e011412480fb01ae04cc12e8111008204fc8e890ff06063a4c02582d306aa0d244c240fb81ae20ea022c0fb049201f432580db040201147e2811108c6035c1258077027e212c8e8830303e903ee06b81a2808b09246a780cf098a045c7ee8fdb0089035e02980d7049205146a740d78492037c40180530ce200f407d80ef00e20c5445a8ca701ae089c0cb88450bea10cc5714163819e045e031855d0049032666a824d1a8d02ee6098cc881371a5408b4077852e0aa41568ccd010a3322031c02501362b040318afb02f201dc47e83ef13162b6204dc025017627e404d828f160214cc2e5858c8177018c7ce8afa8137018c1d08afa81333cfc0ef40639602018c4a2809880c72c0455082ef15422c0403b8025035e018c29989450399018e58085d9004a1a3403b84b913f202ec541809b1582077c0b18f3f015607940de830500c641443b587a50d9a17f2031c463040e3a9c0318a52813702ec5418b010bb201dc0d784b9035a1c3c37d80c9030a026c16788ad15b1032603b80250d1a17ca05dcb01128a00943608076813301dc0128b0120a21dcc38a87670dd206bc05d8e91039a2b04294853313f20bfc8068a830132076413240bb96020bec1748077004a2c04828876d0f261d9c37489f901920264132822f01750326541900d019108be29481d983b2086a116c1fb032904c60d980530261000e00184ba844f000c11f4025800600920b1c00302c5082e0018ae08413000c4fa40bf800602fa102c0031489080e001857c83fb000c6e541f580060fca0f9c0030ad507be001897e83db000c11741e9800623c20f1c003056d0756001886c835b000c188418d800611f207cc00301f106260018a2e82ef000c34f416f800629ca0a0c003151504260018a68808f000c542403f80062982018c003151900260a0803d00a6048c12e8e79023e38d408780d50012340c0b7819f0212011c01883b502ee1c6439187450dba1e1c1d5400980a638d406a8009024600fa0bbccdb1b2e302c0fd804b109242a40d68da28293340c0259069186224b469041099b1e333c61886d71b0d004629481bd060a0c04008823306fe078c2cc40d1857201e60a4817b10761b44068810900f204ac2af407999be3ad442682490312068403c85c1091e28ac4fe41098292337c41d817b1b2610dc0bb8c3f0abe41a4866810882ef052436880d102f619d40bb804b009e263a0bbc43713dd03463688cdf107605ec0688d928293364c0bd883b0da2337c0ca80d183f60344605411b800608e2084c18904ea1f92068c24903121f9418c81d480bb04240bd883b060e0e5c0c640138c52092412b836f06d6004c042825d060e0344798804b02ce38d408f80d5024607ac0cf805c81a30dbc00986430c822a4c1b58081011e039c18382d901a2021412b86290492052406740d19c6a39e4068811b072607d20a4c21f104238cc2a68cc118d20a8469e401380260654286405d8096482c148401386ca095c1b58081011e039c00981491d360c1c1428177066634d453d800315c20654025805d247a279a0cac0030a8905260a4830682ef043c0a4401386d6095c1b78249032a45bc0f48e350236048c00985b702ed07a60848306832b0c1c0ec8f3f04ea000c08d81230b6e0652058c2d10161075e00181d683bf000c0ca41d787da06520e8c0db007a043c0e8411580a604520e8c12300dd033e0608c3d03a204846d68d91018230f40e880cf083601fc6d240cf83be35d40eb8dbb03d2142c66e82951ace0a9c0678d8283d3077c6ba81d71b76337401b81d1018230f401d8db714a208b46949069054e0a5402782491b06359c04286eb00e245d418a41df818230f408f81d083af33740e880c1187a047c1578d748183075c02f8c4903be074406082490385077e0eb805f189207440608249028222d20ebc1d71aea3374157825d1b75075e0e881410006364466e90e90e461b7412e85071b7614240ff81fb040a08e4694414180a600f412482090282353a0e8c1d10489075617f82c483a3337464082b30416360c07ac0850b9501ae0df812c800701ac00185cb01ea066601e819881eb000c07a41cf88ee3ea20e6c6f32306)) (q (ReplayFast.packedGroup 6 0x12c8b781f103ad00c6024803300a20da41ae836b008e2754020804505f630b418080310a6600e2022c9a114d61b24547404180660d741b589d5008a040c093810d0082012c163806e808b00cc1b589d50602047c0269075008a39ec0254051806627543588fc5060201340fb8c2f187e0ad4607404d84ba1c0c0a94047809a00cc1b5835d008e02f401983a1023e29ec2e58eb4808f00cc4ea8047150e229c29982fb060206546b9404d80663b1c02389d5150e14cc76380911f8a267c54483590b7a360412e8d848093004450c403380ce00dc0198a7f13aa0094540853305fa43241f78a788067009401b89d514f600cc17b8fd08067275401b8a7b0066268403e80491d221c4c0338a830ede127474b4049806e0bdc4ea4033836214cc17e846b03221d342b88032808b05ec4c0883a808304d481040278242074409188670446004441789ef0082002c0bc8026808300444e389f3093e02444c3403f839603a201bc03715762afc04481af13ca0bec0f68025114a073201bc00b00c62ad455f85bb03da0094340808913ca0fbc5598037117e0eec3c890650f4a2adc8e285d70bf100e60ca8c3a806f15b488a8e530e6d00d6485830f123900c60a0803102121bf401f400d806a070c006402f8eb218d4137400d806e13cc01a802f032a00447638653036e00344ca832700a100de01780370022271a01bc03506be003401c80db006e219a01cc6d1006f0d7c0838111005e0c240a7802d0022033c01b850702f6263403c88b90632263c1da89bb074a1c64391872103921b8c36e81ff18aa330421f854d09c60ecc11585b903ba1b4a01bc02f00220d7c088825d03d20c048e88892806b00d40c58193028e01cc08580f11db500d601b808d007200bc01b8187015a00d201cc02f006e061c0a58071062a040a01bc0370072053c0c7819b021604ba01cc4f301be00e400881b900f100e601780df060206f412e885f002207a4449403786be00da017c02f00720d7c08890ec80730c14368802f06c2172a017c02f006f014c27981a2805f0c1401780ef028a01cc01ac173065d00be18282ab060a0e6c3318305005e028c0788250805f13cc1cc818b065e3dfc87840298ade1bbc3cb8771045e163a010c23104b100661ae8fae80270404098400b8026002c34a8179014e0fbc325905b04be192441f8fdd0c2e185409c84c7039e08d412c909d0102023c00c915101b6083c145813e803300841748123003100860b080e701b6219c09690f91f3e09b2009c00b0d2a05e441f8fdb145a004c0088ec70092444451f8e55031e13243388a068027002c34a86491fb6215400981fb02f218a40088ec7009233346a08d79019e00dc120401380163f6c005819502f2029c127801103d23602005c6951f52004c00583330d2a073c09180a707de00840fd83030052191431280390c36080a014c0110c520214288818902cd008600580a707de048c34a81cf05d2006407c834504fa3ad200cc0c701f1004e0538695001607ac0bc801904b6004c181823b02f5006634a8fa90016073c0df81eb01b616d4231812b05d20ccc025801902fa14442e989cf13ee082434385fd0f5a1c543ff82088033036c042812b0ce61e52005c6950016073c7d48019014e0fbc010864101b60db410d804b05da27bc4fb802f0cf21ae401489e4805f048433a80fc804305e434a800b00320fbc11d8645221e3ea40d0809b011e09c408a80d880333c8c3e180851e2d002e00583330d2a05e402080190c8a189430d80a707de026c04e802f03ce1a540df8fa923de02fc08a8d3504050066020818d009a1a5432083630032013c0f281bf1529006634a8041001619041b181f9031a01340228c71010a07ec31481cf004209a40088d6d003200d40b2404580161a540dd87a28083002c34a8179008219041b18459067e45e473c806a80831a540dd800b07de1a543228615039e0bb40d580f8801703fc005402f8d2a143409e400b80160b8c04286950c8a015434a86450c2a185c0df812d1466289428680e480171a542e98f170bce01047d480a71ec616d419981790016203c6b9400b88c6000c0f681f30352002c638838d1762048438789f7185a1bd401740418082015c02281fb05ba0044314889f04ae059a020c0411e2e142c02640578d2a06ea022cf170082142c022804d8d2a05fc7d4404585ba2372020cf170bc6173201cc645068a34d2015c011040900863218510802300ac0ef80390056008403a8011008a0ccc06b8249009a02ac808858300820fb408083e102e20444056807b0912015a03dc10102e202b40d08455059a20a488883e506320b2c7378177044205f40e24057844a136411e815102aa0f9411181e313c626244ff854713f9013612480450042035c878907b09b213a418c85cd02f50106055858312ea0fb201cc0d71d6a00ac010801101ae092406385a50072113c0ef85cd09b219348784039849242e406e81108057092400880d702f211dc088802b1d6a42e4063402b808a033c19983ef0416045c3dd8acf014e262c55a40218492033c008846301ae04a442280210b6a00ac0bc8477022242e40648429022e1eec5718adb00ee029c8bb8ab48057211406b80cf025200ac21d86a480570044231820b01321eec56f86c114f5008606b80cf025221140cb82a51cd2) (ReplayFast.packedGroup 6 0x86c401815e802b005c005807d000e009c01e80150cee03cc08780d51dba2bb444a4015800e007c08f80170c52009c0fd8035007e011401880150081007e00b800b06d619ac1b2833300fa001c01380e3073a29544da8abf15f22abc09d8851093e2b8a00bc5cb0d9a00c2003c00704ba001c0fd86d1042e084c01d804100f2274c423898c800f07ec02280cf002e00d410e804109ee44cc00f8719000e010c39280290a4e0f7c1898020802f011402780cf09ee00ec1248041043e0ed438c871d0dc639c4095803f086a0c140898125075a056c0628017004200e472c81590c5200bc00d404f80761b4401980770b95012671984d30b8900b602080350cc200b2023c045007e01040548028805f0924048825706ea00bc8f28020800b00143074001a01a0002022c00519b501060028cce807f001466b403b800a315201cc00519b100d60028c0e806700146654031800a337a017c005198100b60028cb4805300146684021800a334a00ece550001006e0028ccc801f004443b4005801e006c0028029003a219c043912d00dd0076008800f181600ca007c00f0036002401780050052007410681950041003e017800f04ba0014014802d0ca2083413b402f80620024017403180220014470401b83f6004400d8031181600d414d89ea806b00146e382a71b7d00c6014801b044608640fd81db006100ce0028d61052a35b2018c011000a032c06c8035004e41a48de840e8037006c00481fb005f00440028c0b10c5006e00d802d800a05ec12e88928043001401f401b805200440fd8005003600240458009002200143c386db0e4244cc431401b802207ec014802d21c21b6c3908005104244cc420400f82f600160148031002200e4007800904ba00140fd804b10863adc15981b4800b004401789c7005e00e4007825d1a0600240028031004202c400d402f8062001401c800f04ba00a441b8e890012340c014802d0022071c36d8721005e0acc63f8c05226631d2017c011015e23aa007c031001d0016018800504ba003e0b5883a800b00e4067850300620014007816b00370044014801b056601a200dc011005230bc4968d1e800b001401c8031003609743108011005200bc15a8d9312ba41a2017c011005204da00dc0050072033c28180110062006c0698009066e00cc017401b8022001401c8031005220ec0a490e3003643fa019c2b500521b54834803a805f00a46178c2320d20102002c03900620014007816b005200cc10e400f8b520b442d69033005e034c087800f030500ce12e8303006500ee626892d1a7100160028039007607f48854005807200ec0048027002207ec0188029043a16a44938004807700440fd803120d200ec1598c74807700444724039806200a401c89030b4e08541144039806200440ae8029007604cc23180db007101064968d32807700a40708c71056621fa018c16b01ea1b440088029117226340688c0b03c207ec08d803101a23ac2018c98d00530104022807f0012009c01d8031002200a400285ef0536357201dc03b008b00440148c0b006231d41598d7880830104018811f12050106018883a807f26dc6dc4031807e00c408f8041104100fe018812b023e004401480cf043e140c0e386db0e4203d410f88b9086e0eda018c031004e00fc008802900fe067c8348a2308cd00c6018803f807e00ee01d810e808300440148c0a807f03d4368403191ba0a541568c6e8057013c0f4806d007a040c092811f060248bc879870300b900a60fd822d07b9008e2ab8910803327cc35c8063130e3f1c36489e11f863b3400040139ed21dbc014400d837a01044e74001806227540008f9d005629ba000c00d000200340158013013e05bc53b868d14f601f44cd849f01d60672009c00d0026008a006c045006227540158a7100320032015c03f0056002c8dc8067004a0fbc4c58a788057011c011ca870056008a023ca7f05f20094033805b0e9900fe0bc803f00fa008c544403f82f2000453f400d802200340118a190062275453286bb0cfa3e74048800d1512024c4cf81a7068229ea015c00d14ea01f44d0806714f6127c1a58f6c804700040314013800200340098091134600c44ea801914da0c14358833322fa29ea009c00d00020044510400d8d2e00c435d89d48003019c00080470122004450f4001801a011c0d7803113aa014c0128001002601347b487730e2a008c0158293170900ae01889d50046004c3ea8a5c8047014c0d980ff091a1042000c02505d229bc2de81af0d060dec5c2874d0f5e099c01f870b0c5617b4000400d808e0244015803113aa0c140098091035e01240068f691f061dac3b6874f1c7e1e4c2c58023016a025c02f8e4b00ca08a4357810100221a845098a1b07821132009c463002629f2026c09515521754231805f0349003601889d500920244006855d142a1bf4509404980a603fc31c811900be1234231811c808f011c4ce40018b120002023c0471f4629ba023c0250d92020c01889d514ca006450c403183f600c2022c011143901060138e9280730e0401382aa8067171c744802e806327540188033032a0ca2019c9d5006601249178301009a06f4018805f00720654025816900b900e64ea8033245e0c0402681bd1d8e09647a1883b0cce048c01c8e7b1dde22ac0b6895c8073))) (q (q (ReplayFast.packedGroup 4 0x6e2e58078801f00bc02240038006002c0bc801a8007000c007401b808223f400d400f80220016016803e8007004400182e908c600da001c02708c60014001800e8083000c1bc403d8006028201dc003029900e600181b8806f000c44c403580062642017c00303d100b600188828057000c2ef402980060e0a011c0030199008600180c2803f000c02c40198006296200bc003017100560018a26800f295c001c015000648bc2e54003800e00640ca8045002e0ba400181c102f2118c0fa4003802e001c0ca8045002a0024001803a8033001c0ca801f07ba006200fc017000e049433a80150012096409f90d3064613c200cc007002e00641ae922f060223d200cc0070d72017c012801705d214ac01b4017800e00cc4078017245e0e8400c8007101e06540228249009600ac1644017800e3b9c4074015804a001c0ca82490062011427c8015007a009c01f85f113ee239c4748a55009614b400b8035018201840208433227e01240118718802f001c50440159172001c0ca8045007600c421f81ee800f005412e8015002e001c0fd809d003e047c283802c803f06640034015800e009c00a801f002e00244b1807d003600fc02280330bee0a7a00fc007002a00240fd801f04460024013807f0066067c023401f802e005404280070012) (ReplayFast.packedGroup 3 0xc0088001002e0c14002800d007600ca002c0030022000435d86970042005c2de80270035000600880010009001e2de8007001200c2003c6290b7a01e41638044800300440008007007a003a003c003004e040a000c0030d761a5c0318025000600447d786bb0002001c01f801300a600d4071867d06660c1425084990302207c02f8ea90055004e0018011060a06f45548143063e00aa003c003002200041828007001a00541778032801b000c182803f0d76199400687c3006628cc2fb80448003009400186bb0d2e199c33e83051f5e118c013801900260134000801d0fca172c06c40198022009c00c80070b7a)) (q (ReplayFast.packedGroup 1 0x60008f9d00050016005800180020044012801f002e0014014853305f60024003802100fa00d444380228013004400080050052005c17d8032800b) (ReplayFast.packedGroup 0 0x40028011032a00bc2e580391b71))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24953 : (runProg 6 (evenMask 217) (s24953,get4 s24953 0) p24953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u101 := (R u104 (R u102 (R u70 Z1954 70) 102) 104)
  have u98 := (R u104 (R u102 (R u70 Z1963 70) 102) 104)
  have u110 := (R u104 (R u102 (R u70 Z1965 70) 102) 104)
  have u118 := (R u104 (R u102 (R u70 Z1966 70) 102) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4140,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z974,(R Z5295 u106 106),Z974,Z974⟩,⟨Z2104,(R Z6703 u118 118),Z2104,Z2104⟩,⟨Z3096,(R Z7692 u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R (R Z4432 u36 36) u100 100),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1273,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1273,Z1273⟩,⟨Z2304,(R (R (R Z7093 u24 24) u88 88) u118 118),Z2304,Z2304⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4646,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1426 76),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2547 49),(R (R Z7251 u82 82) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3591⟩,⟨⟨(R u15 Z732 15),(R Z4899 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6314,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2850 127),(R (R Z7519 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4186,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1021 u88 88),Z5326,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2141,Z6767,Z2141,Z2141⟩,⟨(R u127 Z3164 127),(R Z7807 u101 101),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4490,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1296 26),(R (R Z5616 u36 36) u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2364,(R (R Z7133 u98 98) u110 110),Z2364,Z2364⟩,Z3318⟩,⟨⟨(R u76 Z606 76),Z4696,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1482,(R (R Z5973 u24 24) u88 88),Z1482,Z1482⟩,⟨(R u113 Z2633 113),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩,⟨⟨(R u79 Z755 79),(R Z5100 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1657 u88 88),(R (R Z6398 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2940 113),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4264,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1071,(R (R Z5376 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2189,(R Z6808 u98 98),Z2189,Z2189⟩,Z3210⟩,⟨⟨(R u104 (R u70 Z392 70) 104),Z4542,(R u104 (R u70 Z392 70) 104),(R u104 (R u70 Z392 70) 104)⟩,⟨Z1341,(R (R Z5716 u36 36) u100 100),Z1341,Z1341⟩,⟨(R Z2478 u40 40),(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3415⟩,⟨⟨(R u15 Z634 15),(R (R Z4774 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1507 26),Z6107,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2696 u100 100),(R (R Z7400 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3686⟩,⟨⟨(R u79 Z792 79),Z5195,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1788 u36 36),(R Z6487 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u26 Z2983 26),Z7573,(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z3882⟩⟩,⟨⟨⟨Z153,Z4304,Z153,Z153⟩,⟨(R Z1150 u24 24),Z5440,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2241,(R Z7050 u82 82),Z2241,Z2241⟩,(R u63 Z3247 63)⟩,⟨⟨Z455,(R (R Z4576 u36 36) u100 100),Z455,Z455⟩,⟨Z1389,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1389,Z1389⟩,⟨(R u113 Z2530 113),(R Z7215 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3505⟩,⟨⟨(R Z695 u6 6),(R (R Z4849 u36 36) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1530,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1530,Z1530⟩,⟨(R Z2774 u38 38),(R (R (R Z7491 u24 24) u88 88) u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3745⟩,⟨⟨Z941,(R (R Z5248 u36 36) u100 100),Z941,Z941⟩,⟨Z1989,Z6591,Z1989,Z1989⟩,⟨(R u127 Z3056 127),Z7640,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4012 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4148,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z984,Z5307,Z984,Z984⟩,⟨Z2109,(R Z6738 u98 98),Z2109,Z2109⟩,⟨(R u63 Z3126 63),(R Z7725 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z4454,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨(R Z1282 u90 90),Z5505,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2342 u101 101) u110 110),Z7102,(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z556 79),(R Z4656 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,Z5828,Z1447,Z1447⟩,⟨(R u49 Z2551 49),(R (R Z7279 u82 82) u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3613⟩,⟨⟨(R u15 Z741 15),(R Z5066 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6358 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2860,(R (R (R Z7525 u24 24) u88 88) u98 98),Z2860,Z2860⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4208,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,Z5352,Z1037,Z1037⟩,⟨Z2145,(R (R Z6779 u24 24) u88 88),Z2145,Z2145⟩,⟨Z3177,(R Z7833 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z344 79),Z4510,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1300 26),Z5662,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7159 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3324⟩,⟨⟨(R u76 Z610 76),Z4712,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1494,Z5983,Z1494,Z1494⟩,⟨Z2647,(R (R (R Z7318 u24 24) u88 88) u118 118),Z2647,Z2647⟩,Z3645⟩,⟨⟨(R u15 Z761 15),(R (R Z5138 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6411 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2952 113),(R (R (R Z7557 u24 24) u88 88) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4274 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1076,(R (R Z5381 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2209,Z6826,Z2209,Z2209⟩,(R (R Z3227 u110 110) u118 118)⟩,⟨⟨(R u1 Z414 1),(R (R Z4558 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1361,(R (R Z5736 u106 106) u124 124),Z1361,Z1361⟩,⟨(R Z2503 u110 110),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3452⟩,⟨⟨(R u79 Z648 79),Z4788,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1511 26),Z6119,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2700,(R (R Z7406 u24 24) u88 88),Z2700,Z2700⟩,Z3701⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5201 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),(R Z6526 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z3013 u90 90) u124 124),Z7583,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z3895⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4312,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1168,Z5451,Z1168,Z1168⟩,⟨Z2248,(R (R Z7068 u24 24) u88 88),Z2248,Z2248⟩,(R u127 Z3251 127)⟩,⟨⟨(R u26 Z476 26),(R (R (R Z4583 u36 36) u100 100) u124 124),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1394,(R (R Z5775 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u113 Z2534 113),(R Z7224 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨Z703,(R (R Z4862 u36 36) u100 100),Z703,Z703⟩,⟨Z1540,(R (R Z6203 u82 82) u101 101),Z1540,Z1540⟩,⟨(R Z2779 u38 38),(R (R Z7500 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3759⟩,⟨⟨Z951,Z5264,Z951,Z951⟩,⟨(R u104 Z2010 104),(R (R Z6615 u101 101) u110 110),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3063 127),(R (R Z7648 u98 98) u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4164 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R Z5312 u124 124),Z1004,Z1004⟩,⟨(R Z2131 u106 106),(R Z6751 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3139 63),(R (R Z7755 u98 98) u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z4470,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1287,(R (R Z5598 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2349,(R Z7108 u98 98),Z2349,Z2349⟩,(R u63 Z3274 63)⟩,⟨⟨(R u76 Z595 76),(R (R Z4668 u106 106) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1468,(R (R Z5850 u106 106) u124 124),Z1468,Z1468⟩,⟨(R u49 Z2598 49),(R Z7286 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3617⟩,⟨⟨(R u79 Z745 79),(R (R Z5078 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,(R (R Z6367 u24 24) u88 88),Z1629,Z1629⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R (R Z7529 u24 24) u88 88) u98 98) u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4226 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R (R Z5363 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2149,(R (R (R Z6796 u24 24) u88 88) u98 98),Z2149,Z2149⟩,⟨Z3196,(R Z7845 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4522,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R u26 Z1304 26),Z5683,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7171,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3352⟩,⟨⟨(R u76 Z614 76),(R Z4722 u124 124),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1499,(R Z5999 u101 101),Z1499,Z1499⟩,⟨Z2658,Z7340,Z2658,Z2658⟩,Z3663⟩,⟨⟨(R u15 Z768 15),(R (R Z5153 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6454 u98 98),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),(R (R (R Z7561 u24 24) u88 88) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4288 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1094,Z5408,Z1094,Z1094⟩,⟨Z2218,Z6882,Z2218,Z2218⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4563 u36 36) u100 100) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R (R Z5762 u36 36) u100 100),Z1369,Z1369⟩,⟨(R u49 Z2515 49),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3464⟩,⟨⟨(R u79 Z659 79),(R Z4797 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1515,Z6135,Z1515,Z1515⟩,⟨(R u113 Z2739 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3722⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5206 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R Z6547 u98 98),Z1817,Z1817⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z7618,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩,Z3959⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4332 u36 36) u100 100),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1177 u88 88),Z5460,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z7083 u24 24) u88 88),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z496 76),(R Z4622 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1399,(R (R Z5779 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u113 Z2538 113),(R (R Z7228 u82 82) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3559⟩,⟨⟨(R u70 Z711 70),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1547 u90 90),(R Z6223 u82 82),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u63 Z2826 63),(R (R Z7507 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩,⟨⟨Z964,(R (R Z5271 u36 36) u100 100),Z964,Z964⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6663,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z3085,(R Z7674 u110 110),Z3085,Z3085⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4174,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5317 u36 36) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2137,(R Z6759 u82 82),Z2137,Z2137⟩,⟨(R u127 Z3153 127),(R (R Z7765 u98 98) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4482,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1292 26),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2355,Z7123,Z2355,Z2355⟩,(R u127 Z3298 127)⟩,⟨⟨(R u76 Z602 76),Z4682,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1478,(R Z5962 u82 82),Z1478,Z1478⟩,⟨(R u113 Z2622 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3632⟩,⟨⟨(R u79 Z750 79),Z5087,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1653 u88 88),(R (R Z6384 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2920 49),(R (R (R Z7537 u24 24) u88 88) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4250,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1058,(R Z5371 u124 124),Z1058,Z1058⟩,⟨Z2153,(R (R (R Z6802 u24 24) u88 88) u110 110),Z2153,Z2153⟩,Z3200⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4534,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1308 26),(R (R Z5712 u36 36) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2454,(R Z7176 u82 82),Z2454,Z2454⟩,Z3393⟩,⟨⟨Z618,(R Z4732 u124 124),Z618,Z618⟩,⟨Z1503,Z6019,Z1503,Z1503⟩,⟨Z2680,(R Z7361 u98 98),Z2680,Z2680⟩,Z3670⟩,⟨⟨(R u79 Z788 79),Z5168,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1737 u38 38),Z6471,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u26 Z2972 26),(R (R Z7565 u24 24) u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4296,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5414,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2236,(R Z7042 u82 82),Z2236,Z2236⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z4572 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R (R Z5767 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u113 Z2526 113),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3491⟩,⟨⟨Z690,Z4809,Z690,Z690⟩,⟨(R u26 Z1519 26),Z6159,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2762,Z7482,Z2762,Z2762⟩,Z3733⟩,⟨⟨Z917,(R (R Z5237 u36 36) u100 100),Z917,Z917⟩,⟨(R Z1894 u38 38),(R (R Z6563 u98 98) u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3025 63),Z7631,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4352,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),(R (R Z5465 u36 36) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R Z7089 u24 24) u88 88),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z531 15),Z4632,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1407 26),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2543 49),(R Z7237 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3574⟩,⟨⟨(R u15 Z727 15),(R (R Z4887 u106 106) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1552 u90 90),(R Z6263 u101 101),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u127 Z2841 127),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3771⟩,⟨⟨Z969,(R (R Z5276 u36 36) u100 100),Z969,Z969⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6683 u118 118),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3092,Z7681,Z3092,Z3092⟩,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4142,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z978,(R (R Z5296 u106 106) u124 124),Z978,Z978⟩,⟨Z2105,(R Z6731 u82 82),Z2105,Z2105⟩,⟨Z3097,(R Z7696 u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u70 Z285 70),Z4440,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1274,(R (R Z5472 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2318,(R (R Z7094 u24 24) u88 88),Z2318,Z2318⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z550 79),Z4648,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1428 76),(R Z5817 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2548 49),(R (R Z7254 u82 82) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3593⟩,⟨⟨(R u15 Z734 15),Z5057,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6343 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2852 127),(R (R (R Z7520 u24 24) u88 88) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4188,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5342 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2142,Z6768,Z2142,Z2142⟩,⟨(R u127 Z3165 127),(R (R Z7808 u101 101) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4496,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1297 26),(R (R Z5636 u106 106) u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2367,(R Z7136 u98 98),Z2367,Z2367⟩,Z3320⟩,⟨⟨(R u76 Z607 76),Z4700,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1490,(R (R Z5974 u24 24) u88 88),Z1490,Z1490⟩,⟨(R u113 Z2634 113),(R (R Z7315 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩,⟨⟨(R u79 Z757 79),Z5101,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1659,(R (R Z6399 u24 24) u88 88),Z1659,Z1659⟩,⟨(R u113 Z2943 113),(R (R Z7554 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4266,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1072,(R (R Z5378 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2191,Z6817,Z2191,Z2191⟩,Z3216⟩,⟨⟨(R u104 (R u70 Z394 70) 104),(R Z4546 u124 124),(R u104 (R u70 Z394 70) 104),(R u104 (R u70 Z394 70) 104)⟩,⟨Z1343,(R Z5733 u106 106),Z1343,Z1343⟩,⟨(R Z2479 u40 40),(R Z7189 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3417⟩,⟨⟨(R u79 Z645 79),(R Z4777 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1508,(R (R Z6114 u24 24) u88 88),Z1508,Z1508⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R (R Z7401 u24 24) u88 88) u98 98),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3688⟩,⟨⟨(R u79 Z794 79),Z5196,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1789 u36 36),(R Z6495 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u26 Z2984 26),(R Z7576 u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4306 u124 124),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1153 u24 24),(R Z5441 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2242,(R (R Z7051 u82 82) u118 118),Z2242,Z2242⟩,(R u127 Z3248 127)⟩,⟨⟨Z459,(R (R Z4578 u36 36) u100 100),Z459,Z459⟩,⟨Z1390,(R (R (R (R Z5772 u36 36) u100 100) u106 106) u124 124),Z1390,Z1390⟩,⟨(R u113 Z2531 113),(R Z7216 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3517⟩,⟨⟨(R Z696 u6 6),Z4856,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1534,(R Z6187 u82 82),Z1534,Z1534⟩,⟨(R Z2776 u38 38),(R (R Z7496 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3746⟩,⟨⟨Z948,(R Z5251 u106 106),Z948,Z948⟩,⟨(R Z2001 u40 40),(R Z6595 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3057 127),Z7642,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4150 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z985,(R Z5308 u124 124),Z985,Z985⟩,⟨Z2122,Z6747,Z2122,Z2122⟩,⟨(R u63 Z3127 63),Z7726,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z4456,(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨(R Z1283 u90 90),(R Z5506 u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2343 u101 101) u110 110),Z7104,(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z557 79),(R Z4660 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,(R Z5840 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2569 113),(R Z7282 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3614⟩,⟨⟨(R u79 Z742 79),Z5068,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1606,(R (R Z6359 u24 24) u88 88),Z1606,Z1606⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7526 u24 24) u88 88) u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4214 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1045,(R (R Z5353 u36 36) u100 100),Z1045,Z1045⟩,⟨Z2146,(R (R Z6793 u24 24) u88 88),Z2146,Z2146⟩,⟨Z3185,Z7836,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z346 79),Z4512,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1301 26),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7163 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3325⟩,⟨⟨(R u76 Z611 76),(R Z4716 u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1495,Z5987,Z1495,Z1495⟩,⟨Z2652,(R (R Z7319 u24 24) u88 88),Z2652,Z2652⟩,Z3647⟩,⟨⟨(R u15 Z762 15),(R Z5141 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6431,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2953 113),(R (R Z7558 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4276 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1081,(R Z5399 u106 106),Z1081,Z1081⟩,⟨Z2212,Z6836,Z2212,Z2212⟩,(R (R Z3228 u110 110) u118 118)⟩,⟨⟨(R u1 Z415 1),(R (R Z4560 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1363,(R Z5737 u106 106),Z1363,Z1363⟩,⟨(R u49 Z2509 49),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3456⟩,⟨⟨(R u79 Z656 79),(R (R Z4789 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1512 26),Z6122,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2706 49),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5202,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),(R Z6527 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z7587,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩,Z3931⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4320,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1171,(R Z5452 u124 124),Z1171,Z1171⟩,⟨Z2254,Z7069,Z2254,Z2254⟩,(R u127 Z3252 127)⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1395 26),(R (R Z5776 u36 36) u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2535 113),(R (R Z7225 u82 82) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3538⟩,⟨⟨(R u70 Z705 70),(R (R Z4863 u36 36) u100 100),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1541,(R Z6211 u82 82),Z1541,Z1541⟩,⟨Z2806,(R (R Z7501 u24 24) u88 88),Z2806,Z2806⟩,Z3760⟩,⟨⟨Z952,(R Z5266 u124 124),Z952,Z952⟩,⟨(R u104 Z2013 104),(R (R Z6623 u101 101) u118 118),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3068 u124 124),(R Z7651 u98 98),(R Z3068 u124 124),(R Z3068 u124 124)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4166,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,Z5314,Z1005,Z1005⟩,⟨(R Z2133 u106 106),(R Z6752 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3140 63),(R Z7758 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u70 Z294 70),Z4472,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u26 Z1289 26),(R Z5601 u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2351,(R Z7114 u110 110),Z2351,Z2351⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z599 76),(R Z4672 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1469,Z5853,Z1469,Z1469⟩,⟨(R u49 Z2608 49),(R (R Z7290 u82 82) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3618⟩,⟨⟨(R u79 Z747 79),(R Z5081 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),(R (R Z6379 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u104 Z2891 104),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4228 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1052,(R Z5366 u106 106),Z1052,Z1052⟩,⟨Z2150,(R (R (R Z6798 u24 24) u88 88) u101 101),Z2150,Z2150⟩,Z3197⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R Z4526 u106 106),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨(R u26 Z1305 26),(R (R Z5709 u36 36) u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7172 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3357⟩,⟨⟨(R u76 Z615 76),(R Z4724 u124 124),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1500,Z6007,Z1500,Z1500⟩,⟨Z2665,(R Z7343 u98 98),Z2665,Z2665⟩,Z3665⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5154 u36 36) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6455 u98 98),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2961,(R (R (R (R Z7562 u24 24) u88 88) u110 110) u118 118),Z2961,Z2961⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4290,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1097 u6 6) u24 24),Z5411,(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z2219,(R Z7038 u82 82),Z2219,Z2219⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R (R Z5764 u36 36) u100 100),Z1370,Z1370⟩,⟨(R u49 Z2518 49),(R (R (R (R Z7207 u24 24) u82 82) u88 88) u101 101),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3465⟩,⟨⟨(R u79 Z660 79),Z4798,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,Z6147,Z1516,Z1516⟩,⟨(R u113 Z2744 113),Z7422,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3725⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5207,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,(R Z6551 u98 98),Z1886,Z1886⟩,⟨Z3018,(R Z7623 u110 110),Z3018,Z3018⟩,Z3971⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4340,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1179 u88 88),Z5461,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z7084 u24 24) u88 88),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4624 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1401,(R (R Z5780 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u113 Z2539 113),(R Z7233 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3563⟩,⟨⟨(R u70 Z714 70),(R (R Z4867 u36 36) u100 100),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1548 u90 90),(R (R Z6227 u82 82) u118 118),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u127 Z2834 127),(R (R Z7509 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3764⟩,⟨⟨Z965,(R (R Z5273 u36 36) u100 100),Z965,Z965⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6667 u118 118),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3086,Z7677,Z3086,Z3086⟩,(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4176,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5321,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2138,(R Z6761 u82 82),Z2138,Z2138⟩,⟨(R u127 Z3154 127),(R (R Z7766 u98 98) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4484,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1293 26),(R (R Z5613 u36 36) u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2358,Z7127,Z2358,Z2358⟩,(R u127 Z3299 127)⟩,⟨⟨(R u76 Z603 76),Z4690,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1479,(R Z5963 u82 82),Z1479,Z1479⟩,⟨(R u113 Z2623 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3633⟩,⟨⟨(R u79 Z751 79),Z5091,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1654 u88 88),(R (R (R Z6386 u24 24) u88 88) u110 110),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2926 49),(R (R (R Z7541 u24 24) u88 88) u101 101),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4252,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1063,Z5372,Z1063,Z1063⟩,⟨Z2154,(R (R Z6803 u24 24) u88 88),Z2154,Z2154⟩,Z3201⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z4536,(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨(R u26 Z1310 26),(R (R Z5713 u36 36) u100 100),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2475 u40 40),(R Z7177 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3395⟩,⟨⟨(R u15 Z621 15),Z4753,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,(R Z6022 u118 118),Z1504,Z1504⟩,⟨Z2686,Z7396,Z2686,Z2686⟩,Z3680⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5172 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1765,Z6475,Z1765,Z1765⟩,⟨Z2977,(R (R (R Z7566 u24 24) u88 88) u118 118),Z2977,Z2977⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4298,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,(R Z5415 u124 124),Z1129,Z1129⟩,⟨Z2237,(R (R Z7043 u82 82) u98 98),Z2237,Z2237⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z4573 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1381,Z1381⟩,⟨(R u113 Z2527 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3495⟩,⟨⟨(R Z692 u6 6),Z4812,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1520,(R Z6162 u118 118),Z1520,Z1520⟩,⟨Z2764,(R Z7485 u110 110),Z2764,Z2764⟩,Z3735⟩,⟨⟨Z922,(R Z5240 u106 106),Z922,Z922⟩,⟨(R Z1896 u38 38),(R Z6571 u101 101),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3030 63),(R Z7632 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4002⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4356,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u26 Z1241 26),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2295,(R (R Z7090 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4634,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1409 26),(R (R Z5785 u36 36) u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2544 49),(R Z7243 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨(R u15 Z728 15),(R Z4888 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6275,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2846 127),(R (R Z7516 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3773⟩,⟨⟨Z970,(R Z5285 u106 106),Z970,Z970⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6691 u110 110),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3093,(R Z7684 u110 110),Z3093,Z3093⟩,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4144,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,(R Z5297 u106 106),Z979,Z979⟩,⟨Z2107,(R (R Z6734 u24 24) u88 88),Z2107,Z2107⟩,⟨Z3124,(R Z7707 u101 101),Z3124,Z3124⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R Z4444 u106 106),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1277,Z5503,Z1277,Z1277⟩,⟨Z2319,Z7096,Z2319,Z2319⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z551 79),(R Z4650 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1437 76),(R Z5819 u106 106),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u49 Z2549 49),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3595⟩,⟨⟨(R u15 Z735 15),Z5062,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6350 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2855,(R (R Z7521 u24 24) u88 88),Z2855,Z2855⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4190,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5345 u106 106),Z1023,Z1023⟩,⟨Z2143,Z6776,Z2143,Z2143⟩,⟨(R u127 Z3166 127),(R Z7811 u101 101),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4498,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1298 26),(R (R Z5653 u36 36) u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2369 u38 38),(R Z7147 u101 101),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3321⟩,⟨⟨(R u76 Z608 76),Z4706,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1491,(R (R Z5975 u24 24) u88 88),Z1491,Z1491⟩,⟨(R u113 Z2635 113),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨Z758,(R (R Z5128 u36 36) u100 100),Z758,Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6402,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2946 113),(R (R (R Z7555 u24 24) u88 88) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4268,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1074,(R (R Z5379 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2197,Z6818,Z2197,Z2197⟩,(R (R Z3224 u110 110) u118 118)⟩,⟨⟨Z406,Z4550,Z406,Z406⟩,⟨Z1355,(R Z5734 u106 106),Z1355,Z1355⟩,⟨(R u104 Z2497 104),(R (R Z7194 u82 82) u101 101),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3420⟩,⟨⟨(R u79 Z646 79),(R Z4782 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1509,(R (R Z6115 u24 24) u88 88),Z1509,Z1509⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z7402 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3697⟩,⟨⟨Z811,Z5197,Z811,Z811⟩,⟨Z1791,Z6499,Z1791,Z1791⟩,⟨Z2986,Z7577,Z2986,Z2986⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4308 u124 124),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z5444 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2243,(R Z7052 u82 82),Z2243,Z2243⟩,(R u127 Z3249 127)⟩,⟨⟨(R u26 Z465 26),(R (R Z4580 u36 36) u100 100),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1392,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1392,Z1392⟩,⟨(R u113 Z2532 113),(R (R Z7217 u82 82) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3525⟩,⟨⟨(R Z697 u6 6),(R (R Z4860 u36 36) u100 100),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1535,(R (R Z6195 u82 82) u98 98),Z1535,Z1535⟩,⟨(R Z2777 u38 38),(R (R Z7498 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3756⟩,⟨⟨Z949,(R (R Z5258 u36 36) u100 100),Z949,Z949⟩,⟨(R Z2002 u40 40),(R Z6607 u101 101),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3061 127),(R Z7646 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4022 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4152 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,Z5309,Z986,Z986⟩,⟨Z2125,(R Z6748 u82 82),Z2125,Z2125⟩,⟨(R u63 Z3128 63),(R Z7729 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R Z4464 u124 124),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨(R Z1285 u90 90),Z5507,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2344 u110 110),(R Z7105 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u76 Z593 76),(R Z4662 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1464,(R Z5843 u106 106),Z1464,Z1464⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R Z7283 u82 82) u110 110),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3615⟩,⟨⟨(R u79 Z743 79),Z5069,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1627 u24 24),(R (R (R Z6362 u24 24) u88 88) u98 98),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R (R Z7527 u24 24) u88 88) u98 98) u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4216 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R Z5356 u106 106),Z1046,Z1046⟩,⟨Z2147,(R (R Z6794 u24 24) u88 88),Z2147,Z2147⟩,⟨Z3194,(R Z7839 u110 110),Z3194,Z3194⟩⟩,⟨⟨Z349,(R (R Z4514 u36 36) u100 100),Z349,Z349⟩,⟨(R u26 Z1302 26),(R (R Z5669 u36 36) u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7166,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3326⟩,⟨⟨(R u76 Z612 76),Z4718,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1496,(R Z5990 u98 98),Z1496,Z1496⟩,⟨Z2654,Z7321,Z2654,Z2654⟩,Z3649⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6435 u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2955 113),(R (R (R Z7559 u24 24) u88 88) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4282,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1083,(R Z5400 u106 106),Z1083,Z1083⟩,⟨Z2214,(R Z6847 u98 98),Z2214,Z2214⟩,(R (R Z3229 u110 110) u118 118)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4561 u36 36) u100 100) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,Z5747,Z1364,Z1364⟩,⟨(R u49 Z2510 49),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3458⟩,⟨⟨(R u79 Z657 79),(R Z4792 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1513 26),Z6123,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2707 49),(R (R Z7408 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5204,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),(R Z6535 u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z7596 u98 98),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩,Z3951⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4324,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1174,Z5453,Z1174,Z1174⟩,⟨(R Z2263 u36 36),Z7081,(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z481 u12 12),(R (R Z4586 u36 36) u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u26 Z1396 26),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2536 113),(R Z7226 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3540⟩,⟨⟨(R u70 Z708 70),(R (R Z4864 u36 36) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1542,(R Z6215 u82 82),Z1542,Z1542⟩,⟨(R u63 Z2814 63),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3761⟩,⟨⟨Z960,(R (R Z5269 u36 36) u100 100),Z960,Z960⟩,⟨(R Z2029 u101 101),Z6655,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z3079,(R Z7662 u101 101),Z3079,Z3079⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4170,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,Z5315,Z1006,Z1006⟩,⟨(R Z2134 u106 106),(R Z6753 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z7759 u98 98) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z300,(R (R Z4474 u36 36) u100 100),Z300,Z300⟩,⟨(R u26 Z1290 26),(R Z5606 u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2352,(R Z7116 u118 118),Z2352,Z2352⟩,(R u127 Z3293 127)⟩,⟨⟨(R u76 Z600 76),Z4676,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1470,(R Z5869 u124 124),Z1470,Z1470⟩,⟨(R u49 Z2610 49),(R Z7291 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3619⟩,⟨⟨(R u79 Z748 79),Z5083,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),(R (R Z6382 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u104 Z2902 104),(R (R Z7534 u24 24) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4236,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,Z5369,Z1053,Z1053⟩,⟨Z2151,(R (R Z6800 u24 24) u88 88),Z2151,Z2151⟩,Z3198⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R Z4528 u106 106),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R u26 Z1306 26),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3359⟩,⟨⟨(R u76 Z616 76),Z4726,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u26 Z1501 26),Z6011,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2670 u36 36),Z7350,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3666⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6459,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2965,(R (R (R Z7563 u24 24) u88 88) u110 110),Z2965,Z2965⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4292,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1100 u6 6) u24 24),Z5412,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2223,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2223,Z2223⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z4568 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R (R Z5765 u36 36) u100 100),Z1371,Z1371⟩,⟨(R u49 Z2524 49),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3467⟩,⟨⟨Z669,Z4802,Z669,Z669⟩,⟨(R u26 Z1517 26),Z6151,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R (R Z2750 u101 101) u118 118),Z7429,(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,Z3726⟩,⟨⟨(R u26 Z875 26),(R (R Z5212 u36 36) u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1892 u38 38),(R (R Z6555 u98 98) u110 110),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3019 63),Z7626,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3978⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4344 u106 106),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1180 u88 88),(R Z5462 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R (R Z7085 u24 24) u88 88) u98 98),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,(R u127 Z3259 127)⟩,⟨⟨Z512,Z4626,Z512,Z512⟩,⟨Z1403,(R (R (R Z5781 u36 36) u100 100) u124 124),Z1403,Z1403⟩,⟨(R u113 Z2540 113),(R Z7235 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3566⟩,⟨⟨(R Z720 u110 110),(R Z4883 u106 106),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1549 u90 90),(R (R Z6238 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 Z2837 127),(R (R (R Z7510 u24 24) u88 88) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3765⟩,⟨⟨Z966,(R (R Z5274 u36 36) u100 100),Z966,Z966⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6675 u110 110),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z3087,(R Z7678 u110 110),Z3087,Z3087⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5323,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2139,(R Z6763 u82 82),Z2139,Z2139⟩,⟨(R u127 Z3162 127),Z7786,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4486 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1294 26),(R (R Z5614 u36 36) u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2360,(R Z7131 u98 98),Z2360,Z2360⟩,(R u127 Z3300 127)⟩,⟨⟨(R u76 Z604 76),Z4692,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1480,Z5967,Z1480,Z1480⟩,⟨(R u113 Z2624 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3635⟩,⟨⟨(R u79 Z752 79),(R (R Z5092 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1655,(R (R Z6390 u24 24) u88 88),Z1655,Z1655⟩,⟨(R u49 Z2932 49),(R (R (R Z7545 u24 24) u88 88) u101 101),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4256,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1064,(R (R Z5374 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2155,(R (R (R Z6804 u24 24) u88 88) u118 118),Z2155,Z2155⟩,Z3202⟩,⟨⟨(R u104 (R u70 Z383 70) 104),Z4538,(R u104 (R u70 Z383 70) 104),(R u104 (R u70 Z383 70) 104)⟩,⟨(R u26 Z1311 26),(R (R Z5714 u36 36) u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2476 u40 40),(R Z7185 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3397⟩,⟨⟨(R u15 Z622 15),(R (R Z4758 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1505 26),(R Z6023 u118 118),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z7398 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3682⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5174 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1786 u36 36),(R Z6479 u110 110),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u26 Z2978 26),Z7567,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3880⟩⟩,⟨⟨⟨Z139,Z4300,Z139,Z139⟩,⟨Z1141,Z5432,Z1141,Z1141⟩,⟨Z2238,(R Z7047 u82 82),Z2238,Z2238⟩,(R u63 Z3240 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4574 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1382,Z1382⟩,⟨(R u113 Z2528 113),(R (R (R (R Z7213 u24 24) u82 82) u88 88) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3496⟩,⟨⟨(R Z693 u6 6),(R (R Z4828 u36 36) u100 100),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1528,(R Z6163 u118 118),Z1528,Z1528⟩,⟨Z2768,(R (R Z7489 u24 24) u88 88),Z2768,Z2768⟩,Z3739⟩,⟨⟨Z924,Z5241,Z924,Z924⟩,⟨Z1897,Z6583,Z1897,Z1897⟩,⟨(R u63 Z3031 63),(R Z7633 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4006⟩⟩,⟨⟨⟨(R u102 (R u70 Z277 70) 102),Z4424,(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u26 Z1242 26),(R (R Z5467 u36 36) u100 100),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2300,(R (R (R Z7091 u24 24) u88 88) u110 110),Z2300,Z2300⟩,Z3264⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4636,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1412,(R (R (R Z5786 u36 36) u100 100) u124 124),Z1412,Z1412⟩,⟨(R u49 Z2545 49),(R Z7245 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3579⟩,⟨⟨(R u15 Z730 15),Z4890,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6287 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2847 127),(R (R Z7517 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3774⟩,⟨⟨Z972,(R Z5293 u106 106),Z972,Z972⟩,⟨Z2083,(R (R Z6695 u110 110) u118 118),Z2083,Z2083⟩,⟨Z3094,(R Z7685 u118 118),Z3094,Z3094⟩,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4146,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,Z5303,Z980,Z980⟩,⟨Z2108,Z6735,Z2108,Z2108⟩,⟨(R u63 Z3125 63),Z7722,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u70 Z287 70),Z4452,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1280,(R Z5504 u124 124),Z1280,Z1280⟩,⟨Z2340,(R Z7097 u98 98),Z2340,Z2340⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z555 79),(R Z4652 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5823,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u49 Z2550 49),(R (R Z7256 u82 82) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3596⟩,⟨⟨(R u15 Z737 15),(R (R Z5063 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6354 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2859,(R (R (R Z7522 u24 24) u88 88) u98 98),Z2859,Z2859⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,Z5348,Z1025,Z1025⟩,⟨Z2144,Z6778,Z2144,Z2144⟩,⟨Z3175,(R (R Z7814 u101 101) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z343 79),Z4500,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1299 26),(R Z5656 u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2373 u38 38),Z7158,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3322⟩,⟨⟨(R u76 Z609 76),Z4708,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1492,Z5979,Z1492,Z1492⟩,⟨(R u113 Z2636 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩,⟨⟨(R u15 Z760 15),Z5137,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6403,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2947 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4270,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1075,(R (R (R Z5380 u36 36) u100 100) u124 124),Z1075,Z1075⟩,⟨Z2198,Z6824,Z2198,Z2198⟩,(R Z3225 u118 118)⟩,⟨⟨(R u1 Z411 1),Z4552,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1356,(R Z5735 u106 106),Z1356,Z1356⟩,⟨(R u104 Z2498 104),(R Z7201 u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3451⟩,⟨⟨(R u79 Z647 79),Z4786,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,Z6118,Z1510,Z1510⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z7405 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5198 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,Z6515,Z1809,Z1809⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7578 u98 98),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,Z3886⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4310,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1167,Z5450,Z1167,Z1167⟩,⟨Z2245,(R (R Z7054 u24 24) u88 88),Z2245,Z2245⟩,(R u127 Z3250 127)⟩,⟨⟨(R u26 Z469 26),(R (R (R Z4581 u36 36) u100 100) u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1393,(R (R Z5774 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u113 Z2533 113),(R Z7222 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3528⟩,⟨⟨(R u70 Z702 70),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1536,(R Z6199 u82 82),Z1536,Z1536⟩,⟨(R Z2778 u38 38),(R (R (R Z7499 u24 24) u88 88) u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3758⟩,⟨⟨Z950,(R Z5261 u106 106),Z950,Z950⟩,⟨(R u104 Z2009 104),(R Z6611 u101 101),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3062 127),(R Z7647 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4158,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,(R Z5310 u124 124),Z990,Z990⟩,⟨(R Z2130 u106 106),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3137 63),(R Z7754 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z4468,(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨(R Z1286 u90 90),(R Z5508 u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2345 u101 101) u110 110),Z7106,(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u76 Z594 76),(R Z4664 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1465,(R Z5849 u106 106),Z1465,Z1465⟩,⟨(R u49 Z2597 49),(R Z7284 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3616⟩,⟨⟨(R u79 Z744 79),(R Z5071 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z6363 u24 24) u88 88) u98 98),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7528 u24 24) u88 88) u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4224,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1048,Z5362,Z1048,Z1048⟩,⟨Z2148,(R (R Z6795 u24 24) u88 88),Z2148,Z2148⟩,⟨Z3195,(R (R Z7844 u110 110) u118 118),Z3195,Z3195⟩⟩,⟨⟨Z353,(R (R Z4516 u36 36) u100 100),Z353,Z353⟩,⟨(R u26 Z1303 26),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7169 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3351⟩,⟨⟨(R u76 Z613 76),Z4720,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1497,(R Z5991 u98 98),Z1497,Z1497⟩,⟨Z2656,Z7331,Z2656,Z2656⟩,Z3661⟩,⟨⟨(R u15 Z767 15),(R (R Z5151 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6442 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2956 113),(R (R Z7560 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4286 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1085,(R (R Z5401 u106 106) u124 124),Z1085,Z1085⟩,⟨Z2217,Z6875,Z2217,Z2217⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1366,Z1366⟩,⟨(R u49 Z2511 49),(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3460⟩,⟨⟨(R u79 Z658 79),Z4795,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1514,(R Z6131 u98 98),Z1514,Z1514⟩,⟨(R u49 Z2719 49),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5205,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1815 u100 100),(R (R Z6539 u98 98) u101 101),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7607 u101 101),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3954⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4330 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),(R (R Z5454 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z7082 u24 24) u88 88),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z486 76),(R (R Z4588 u36 36) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u26 Z1398 26),(R (R Z5778 u36 36) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2537 113),(R Z7227 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3542⟩,⟨⟨Z709,(R (R Z4865 u36 36) u100 100),Z709,Z709⟩,⟨Z1546,(R (R Z6219 u82 82) u110 110),Z1546,Z1546⟩,⟨(R u63 Z2815 63),(R (R Z7503 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3762⟩,⟨⟨Z961,(R (R (R Z5270 u36 36) u100 100) u106 106),Z961,Z961⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6659 u110 110),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3080,Z7673,Z3080,Z3080⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4172,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1016,Z5316,Z1016,Z1016⟩,⟨Z2135,(R (R Z6754 u82 82) u98 98),Z2135,Z2135⟩,⟨(R u127 Z3152 127),(R Z7762 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4476 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1291 26),(R (R Z5609 u36 36) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2354,Z7117,Z2354,Z2354⟩,(R u127 Z3294 127)⟩,⟨⟨(R u76 Z601 76),Z4680,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1471,Z5959,Z1471,Z1471⟩,⟨(R u113 Z2621 113),(R (R Z7292 u82 82) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3620⟩,⟨⟨(R u79 Z749 79),Z5084,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1645,(R (R Z6383 u24 24) u88 88),Z1645,Z1645⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7536 u24 24) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4244,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1057,Z5370,Z1057,Z1057⟩,⟨Z2152,(R (R Z6801 u24 24) u88 88),Z2152,Z2152⟩,Z3199⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z4530,(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R u26 Z1307 26),(R (R Z5711 u36 36) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7175 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3392⟩,⟨⟨(R u76 Z617 76),(R Z4730 u124 124),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1502,(R Z6015 u110 110),Z1502,Z1502⟩,⟨(R Z2671 u36 36),Z7352,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3668⟩,⟨⟨(R u79 Z787 79),(R (R Z5156 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1736 u36 36),(R Z6463 u101 101),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2971,(R (R (R Z7564 u24 24) u88 88) u118 118),Z2971,Z2971⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4294,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1110 70),(R Z5413 u124 124),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2231,(R Z7040 u82 82),Z2231,Z2231⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z4570 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R (R (R Z5766 u36 36) u100 100) u124 124),Z1375,Z1375⟩,⟨(R u113 Z2525 113),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3489⟩,⟨⟨Z671,(R (R Z4803 u36 36) u100 100),Z671,Z671⟩,⟨(R u26 Z1518 26),(R Z6155 u110 110),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2755,(R Z7479 u110 110),Z2755,Z2755⟩,Z3729⟩,⟨⟨Z887,Z5236,Z887,Z887⟩,⟨(R Z1893 u38 38),(R Z6559 u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3024 63),(R Z7629 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4348,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5463,Z1181,Z1181⟩,⟨(R u76 Z2275 76),(R (R Z7086 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z524 15),Z4628,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1405 26),(R (R Z5783 u36 36) u100 100),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2542 49),(R (R Z7236 u82 82) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3572⟩,⟨⟨(R u15 Z726 15),(R Z4885 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1551 u90 90),(R Z6255 u98 98),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u127 Z2840 127),(R (R Z7511 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3769⟩,⟨⟨Z967,(R (R (R Z5275 u36 36) u100 100) u124 124),Z967,Z967⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6679,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3091,Z7679,Z3091,Z3091⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4184 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1020 u82 82),(R Z5325 u124 124),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2140,(R (R Z6765 u24 24) u88 88),Z2140,Z2140⟩,⟨(R u127 Z3163 127),(R Z7793 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4488 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1295 26),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2361,(R Z7132 u98 98),Z2361,Z2361⟩,(R Z3316 u124 124)⟩,⟨⟨(R u76 Z605 76),Z4694,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1481,Z5970,Z1481,Z1481⟩,⟨(R u113 Z2632 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩,⟨⟨(R u79 Z754 79),Z5098,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z6394 u24 24) u88 88) u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2935,(R (R Z7552 u24 24) u88 88),Z2935,Z2935⟩,Z3848⟩⟩,⟨⟨⟨Z88,Z4262,Z88,Z88⟩,⟨Z1070,(R (R (R Z5375 u36 36) u100 100) u106 106),Z1070,Z1070⟩,⟨Z2156,(R (R Z6805 u24 24) u88 88),Z2156,Z2156⟩,Z3203⟩,⟨⟨(R u70 Z390 70),Z4540,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u26 Z1314 26),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2477,(R Z7187 u82 82),Z2477,Z2477⟩,Z3399⟩,⟨⟨(R u15 Z630 15),Z4768,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1506 26),(R Z6103 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2695 u124 124),(R (R Z7399 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3684⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5176 u106 106) u124 124),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1787 u36 36),Z6483,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u26 Z2981 26),(R Z7568 u98 98),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3881⟩⟩,⟨⟨⟨Z141,Z4302,Z141,Z141⟩,⟨Z1142,Z5439,Z1142,Z1142⟩,⟨Z2240,(R Z7048 u82 82),Z2240,Z2240⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z4575 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1388,Z1388⟩,⟨(R u113 Z2529 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3498⟩,⟨⟨Z694,(R Z4836 u124 124),Z694,Z694⟩,⟨Z1529,(R Z6171 u82 82),Z1529,Z1529⟩,⟨Z2771,(R (R Z7490 u24 24) u88 88),Z2771,Z2771⟩,Z3742⟩,⟨⟨Z935,(R Z5245 u124 124),Z935,Z935⟩,⟨Z1977,(R Z6587 u110 110),Z1977,Z1977⟩,⟨(R u63 Z3037 63),Z7638,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z4430 u36 36) u100 100),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1261,(R (R Z5469 u36 36) u100 100),Z1261,Z1261⟩,⟨Z2303,(R (R Z7092 u24 24) u88 88),Z2303,Z2303⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4640,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1425,(R (R Z5787 u36 36) u100 100),Z1425,Z1425⟩,⟨(R u49 Z2546 49),(R Z7247 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3589⟩,⟨⟨(R u15 Z731 15),(R Z4892 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6294 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2849 127),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩,⟨⟨Z973,(R Z5294 u106 106),Z973,Z973⟩,⟨Z2084,(R Z6697 u110 110),Z2084,Z2084⟩,⟨Z3095,(R Z7691 u98 98),Z3095,Z3095⟩,Z4138⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24953 ok24953)
