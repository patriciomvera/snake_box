import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s25969 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 860285395295158292) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 2885984269) (lf 882786895388770324) (lf 2885984269) (lf 2885984269)) (lf 53332555817045) (lf 9445872513900345000124)) (node (node (lf 86321394720901) (lf 1004411580903374904) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802102669491) (lf 990885382684229668) (lf 135802102669491) (lf 135802102669491)) (lf 16443613413) (lf 3547567)) (node (node (lf 12282159251) (lf 765686706262540296) (lf 12282159251) (lf 12282159251)) (node (lf 14228693124) (lf 990885382684278826) (lf 14228693124) (lf 14228693124)) (lf 7584210991) (lf 92368640737296)) (node (node (lf 1269903) (lf 8707529812508821061644) (lf 1269903) (lf 1269903)) (node (lf 51132995624981) (lf 6936804531906789441586) (lf 51132995624981) (lf 51132995624981)) (lf 16577880247) (lf 1687630))) (node (node (node (lf 2483200005) (lf 105015306240036) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 909808493555744788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 139103322218709) (lf 2023663)) (node (node (lf 13892706443) (lf 1062972120760156228) (lf 13892706443) (lf 13892706443)) (node (lf 12416630952) (lf 846774590507466788) (lf 12416630952) (lf 12416630952)) (lf 8121098345) (lf 3227987)) (node (node (lf 10537361547) (lf 8560054936911655288840) (lf 10537361547) (lf 10537361547)) (node (lf 180326886850568) (lf 8707755008982864412714) (lf 180326886850568) (lf 180326886850568)) (lf 13577380161132323209264) (lf 138548129792016)) (node (node (lf 15100813457) (lf 6789167508031340363788) (lf 15100813457) (lf 15100813457)) (node (lf 16443482325) (lf 8117450199120411656248) (lf 16443482325) (lf 16443482325)) (lf 16712130745) (lf 136355548954736))) (node (node (node (lf 13355901063) (lf 134153237332004) (lf 13355901063) (lf 13355901063)) (node (lf 102816619585683) (lf 8117396136133673811988) (lf 102816619585683) (lf 102816619585683)) (lf 1827023) (lf 17249018081)) (node (node (lf 1204243) (lf 1044956072647655516) (lf 1204243) (lf 1204243)) (node (lf 138001260109979) (lf 909830483788398628) (lf 138001260109979) (lf 138001260109979)) (lf 1117024664621465768) (lf 3490145)) (node (node (lf 86322065875085) (lf 8117396129536604045320) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893165199) (lf 1062950674377408560) (lf 13893165199) (lf 13893165199)) (lf 16443662515) (lf 95668786282536)) (node (node (lf 31339370061861) (lf 1062926485121531916) (lf 31339370061861) (lf 31339370061861)) (node (lf 14430036119) (lf 9002893916859104002108) (lf 14430036119) (lf 14430036119)) (lf 16980599003) (lf 122604673597448))) (node (node (node (lf 1138699) (lf 129755190755376) (lf 1138699) (lf 1138699)) (node (lf 7852154901) (lf 8707773011286746021908) (lf 7852154901) (lf 7852154901)) (lf 1990891) (lf 3522841)) (node (node (lf 237589) (lf 8117197971152999383048) (lf 237589) (lf 237589)) (node (lf 12685099164) (lf 990902974870536228) (lf 12685099164) (lf 12685099164)) (lf 9224444023324234301610) (lf 3277173)) (node (node (lf 6936696433977169445004) (lf 8117513223126915891208) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12470512453668972429395) (lf 990900775847247920) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 139104933028053) (lf 116559910174766)) (node (node (lf 1400875) (lf 8707709956493916209164) (lf 1400875) (lf 1400875)) (node (lf 67626206978123) (lf 9003002007648207601732) (lf 67626206978123) (lf 67626206978123)) (lf 139105067245757) (lf 1099000913752653832)))) (node (node (node (node (lf 1138823) (lf 1004410478975811604) (lf 1138823) (lf 1138823)) (node (lf 7315218445) (lf 990873288056274964) (lf 7315218445) (lf 7315218445)) (lf 68725987057749) (lf 1007735)) (node (node (lf 85771571798154) (lf 1099000916973879352) (lf 85771571798154) (lf 85771571798154)) (node (lf 16577388723) (lf 97859890708516) (lf 16577388723) (lf 16577388723)) (lf 7047274567) (lf 3260741)) (node (node (lf 14429905047) (lf 846751500763168776) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 6936804527508742930474) (lf 1630279) (lf 1630279)) (lf 16175194319) (lf 95667175669776)) (node (node (lf 1564823) (lf 801717702841630732) (lf 1564823) (lf 1564823)) (node (lf 64327672045637) (lf 8707709977384637136946) (lf 64327672045637) (lf 64327672045637)) (lf 9150697582724241866934) (lf 1835104))) (node (node (node (lf 10000343173) (lf 122608163455012) (lf 10000343173) (lf 10000343173)) (node (lf 16040452239) (lf 1062930883168043028) (lf 16040452239) (lf 16040452239)) (lf 1135030266232520916) (lf 1958079)) (node (node (lf 7600842263877932630150) (lf 945864786217418822) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136351858475176) (lf 990889780730806308) (lf 136351858475176) (lf 136351858475176)) (lf 108807751488355205487820840) (lf 3424599)) (node (node (lf 14698111123) (lf 828737101985349640) (lf 14698111123) (lf 14698111123)) (node (lf 1486246156383641610) (lf 846774590507466800) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 141303419347177) (lf 95667980976156)) (node (node (lf 11745435783) (lf 8117333081340843999244) (lf 11745435783) (lf 11745435783)) (node (lf 16443416725) (lf 8117459206319666413624) (lf 16443416725) (lf 16443416725)) (lf 16712114409) (lf 136353669906516))) (node (node (node (lf 2751602697) (lf 860288695306485802) (lf 2751602697) (lf 2751602697)) (node (lf 133053122240658) (lf 8560136008302017871892) (lf 133053122240658) (lf 133053122240658)) (lf 12987084341976450695200) (lf 3285391)) (node (node (lf 5570453523) (lf 1062977068226936936) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 1062952873400696868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315742763) (lf 3309923)) (node (node (lf 121506572230797) (lf 7231970428395444469768) (lf 121506572230797) (lf 121506572230797)) (node (lf 16175079631) (lf 909830483788398640) (lf 16175079631) (lf 16175079631)) (lf 16846315699) (lf 131952670539816)) (node (node (lf 57728185999397) (lf 9002812825677532119052) (lf 57728185999397) (lf 57728185999397)) (node (lf 15101255893) (lf 9003002003250161090620) (lf 15101255893) (lf 15101255893)) (lf 16846250203) (lf 1004400582565707784))) (node (node (node (lf 11476770955) (lf 1004410480989077554) (lf 11476770955) (lf 11476770955)) (node (lf 3825508373) (lf 8560280123490093989908) (lf 3825508373) (lf 3825508373)) (lf 7852597349) (lf 3359007)) (node (node (lf 117108525670547) (lf 666607514057605128) (lf 117108525670547) (lf 117108525670547)) (node (lf 138551150198940) (lf 1044950569250865188) (lf 138551150198940) (lf 138551150198940)) (lf 139104396091627) (lf 3424633)) (node (node (lf 8117414155484147122316) (lf 9003001974662858768392) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 133605092925651) (lf 1044946171204288560) (lf 133605092925651) (lf 133605092925651)) (lf 1135043461982863572) (lf 138550143057966)) (node (node (lf 129204361715851) (lf 8707745985290935238668) (lf 129204361715851) (lf 129204361715851)) (node (lf 121510733439131) (lf 9003056051943247773766) (lf 121510733439131) (lf 121510733439131)) (lf 141304224719085) (lf 76972189679628)))) (node (node (node (node (lf 1089541) (lf 1004413777510744084) (lf 1089541) (lf 1089541)) (node (lf 4094042125) (lf 765693303735009300) (lf 4094042125) (lf 4094042125)) (lf 12839366271999406669852) (lf 2105591)) (node (node (lf 3154255887) (lf 1004423675799896124) (lf 3154255887) (lf 3154255887)) (node (lf 466999) (lf 108856349163556) (lf 466999) (lf 466999)) (lf 1908967) (lf 3162443)) (node (node (lf 1261038684136980500) (lf 990866690986508296) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 117661570228358) (lf 7305757423382114566186) (lf 117661570228358) (lf 117661570228358)) (lf 16040911055) (lf 131951059927056)) (node (node (lf 270365) (lf 891789696731217932) (lf 270365) (lf 270365)) (node (lf 12544308438262509879316) (lf 9002956961756329164850) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 66528306077753) (lf 116562057658446))) (node (node (node (lf 13221666949) (lf 122608834625572) (lf 13221666949) (lf 13221666949)) (node (lf 7583703087) (lf 7231925398996240449556) (lf 7583703087) (lf 7583703087)) (lf 1826911) (lf 8658067553)) (node (node (lf 79724190736521) (lf 1098987173548294214) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916399648939) (lf 846777889042399268) (lf 103916399648939) (lf 103916399648939)) (lf 136905372803301) (lf 3178845)) (node (node (lf 8043618171440365453450) (lf 945830694041813000) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128656686538890) (lf 1098976173398310960) (lf 128656686538890) (lf 128656686538890)) (lf 1153054011731837160) (lf 113260167282716)) (node (node (lf 15503532167) (lf 801717702841729036) (lf 15503532167) (lf 15503532167)) (node (lf 1761367) (lf 8117513249515194957880) (lf 1761367) (lf 1761367)) (lf 141303956185273) (lf 131956428636256))) (node (node (node (lf 92918464454791) (lf 1044957720505810986) (lf 92918464454791) (lf 92918464454791)) (node (lf 3825623077) (lf 7748515297854340235284) (lf 3825623077) (lf 3825623077)) (lf 1843361) (lf 3375377)) (node (node (lf 14161191059) (lf 1099008064269221996) (lf 14161191059) (lf 14161191059)) (node (lf 499771) (lf 990899676335603748) (lf 499771) (lf 499771)) (lf 16846266603) (lf 3260781)) (node (node (lf 121506840682645) (lf 9002857859474782650376) (lf 121506840682645) (lf 121506840682645)) (node (lf 16107962574) (lf 1062952873400696880) (lf 16107962574) (lf 16107962574)) (lf 68727597867093) (lf 119858042454056)) (node (node (lf 57727649128457) (lf 8560117989505461846028) (lf 57727649128457) (lf 57727649128457)) (node (lf 136354475983060) (lf 7748524331441874059332) (lf 136354475983060) (lf 136354475983060)) (lf 2072701) (lf 1004410478170505224))) (node (node (node (lf 11476885643) (lf 1044940128856637490) (lf 11476885643) (lf 11476885643)) (node (lf 7852236837) (lf 9003074038853966594068) (lf 7852236837) (lf 7852236837)) (lf 7315693637) (lf 3359031)) (node (node (lf 116558232961156) (lf 6789068426640514777096) (lf 116558232961156) (lf 116558232961156)) (node (lf 516143) (lf 1098999263142838308) (lf 516143) (lf 516143)) (lf 131957302051044) (lf 3187075)) (node (node (lf 188431) (lf 666609713080860684) (lf 188431) (lf 188431)) (node (lf 1089990970954121427) (lf 1062964968028782640) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 8121147479) (lf 117659958689846)) (node (node (lf 128654538793098) (lf 9003001976861882023948) (lf 128654538793098) (lf 128654538793098)) (node (lf 138003407855771) (lf 8707908153360427843666) (lf 138003407855771) (lf 138003407855771)) (lf 141304224653501) (lf 891817738975625228)))) (node (node (node (node (lf 4630585349) (lf 1098983322371915796) (lf 4630585349) (lf 4630585349)) (node (lf 7315365925) (lf 828743699055116308) (lf 7315365925) (lf 7315365925)) (lf 123709890977949) (lf 2056439)) (node (node (lf 9731956871) (lf 891820491177246788) (lf 9731956871) (lf 9731956871)) (node (lf 466985) (lf 127550328537124) (lf 466985) (lf 466985)) (lf 2023655) (lf 3342667)) (node (node (lf 1269787) (lf 765686706665242632) (lf 1269787) (lf 1269787)) (node (lf 7047012421) (lf 7305793452179133595690) (lf 7047012421) (lf 7047012421)) (lf 1974385) (lf 117657408552976)) (node (node (lf 794657) (lf 1044912086343516172) (lf 794657) (lf 794657)) (node (lf 16443416787) (lf 8707709980683172020280) (lf 16443416787) (lf 16443416787)) (lf 16712130805) (lf 136353669906516))) (node (node (node (lf 13355786375) (lf 122610311200804) (lf 13355786375) (lf 13355786375)) (node (lf 7583703057) (lf 9002812830075578630164) (lf 7583703057) (lf 7583703057)) (lf 778319) (lf 17249050873)) (node (node (lf 9731940489) (lf 1099000918181838922) (lf 9731940489) (lf 9731940489)) (node (lf 138001394393259) (lf 1062950674377408548) (lf 138001394393259) (lf 138001394393259)) (lf 1117024664621465828) (lf 3375457)) (node (node (lf 51131384569877) (lf 1098953083654111240) (lf 51131384569877) (lf 51131384569877)) (node (lf 13893198023) (lf 909828284765110320) (lf 13893198023) (lf 13893198023)) (lf 7718199347) (lf 138548935098396)) (node (node (lf 126456052433064) (lf 891789696731316236) (lf 126456052433064) (lf 126456052433064)) (node (lf 14430134471) (lf 9003074058645175894072) (lf 14430134471) (lf 14430134471)) (lf 2056315) (lf 122605479125012))) (node (node (node (lf 756683911430455428) (lf 122608834625584) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4094058517) (lf 8117459186528457113620) (lf 4094058517) (lf 4094058517)) (lf 1925349) (lf 3375385)) (node (node (lf 14161240211) (lf 630578717843881992) (lf 14161240211) (lf 14161240211)) (node (lf 499741) (lf 1044943972181000228) (lf 499741) (lf 499741)) (lf 16040943787) (lf 3457393)) (node (node (lf 103914386137229) (lf 8707745983091911983112) (lf 103914386137229) (lf 103914386137229)) (node (lf 131956429406352) (lf 990899676335603760) (lf 131956429406352) (lf 131956429406352)) (lf 139104933028083) (lf 138549740404776)) (node (node (lf 15637881001) (lf 7305757406889440149516) (lf 15637881001) (lf 15637881001)) (node (lf 16644833494) (lf 8117513256112264724548) (lf 16644833494) (lf 16644833494)) (lf 114852675792889672658419772) (lf 1004418174752014344))) (node (node (node (lf 1155085) (lf 1004406083345154104) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 846770192460890148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6778560549) (lf 3391803)) (node (node (lf 450583) (lf 7748299118475156291592) (lf 450583) (lf 450583)) (node (lf 1613893) (lf 828755793683021866) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 3383707)) (node (node (lf 1319055) (lf 6936642381429482881036) (lf 1319055) (lf 1319055)) (node (lf 1089990970954113170) (lf 1098999263142838320) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16712130791) (lf 1523770)) (node (node (lf 4094042155) (lf 81367081975828) (lf 4094042155) (lf 4094042155)) (node (lf 9224371956933029675162) (lf 9003074085033454960744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104664395965) (lf 1099000914021089292))))) (node (node (node (node (node (lf 1106053) (lf 1004400583371014164) (lf 1106053) (lf 1106053)) (node (lf 7315218469) (lf 891794094777729044) (lf 7315218469) (lf 7315218469)) (lf 68725987057755) (lf 9445872513899808129212)) (node (node (lf 702640716170477700) (lf 1044957721445335096) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416639127) (lf 1044928579017981988) (lf 12416639127) (lf 12416639127)) (lf 15906676933) (lf 3178821)) (node (node (lf 14429642899) (lf 74770012209160) (lf 14429642899) (lf 14429642899)) (node (lf 15302434948) (lf 1044928579018031146) (lf 15302434948) (lf 15302434948)) (lf 7449731119) (lf 92368640737296)) (node (node (lf 1564827) (lf 9002677717688710758412) (lf 1564827) (lf 1564827)) (node (lf 64327135158341) (lf 9002839868166017318962) (lf 64327135158341) (lf 64327135158341)) (lf 16577781975) (lf 1736788))) (node (node (node (lf 4630683653) (lf 122607492284452) (lf 4630683653) (lf 4630683653)) (node (lf 11745452175) (lf 945837291111579668) (lf 11745452175) (lf 11745452175)) (lf 123709890928797) (lf 2023647)) (node (node (lf 11745222791) (lf 1098986074036666436) (lf 11745222791) (lf 11745222791)) (node (lf 136351858475176) (lf 882803388063301668) (lf 136351858475176) (lf 136351858475176)) (lf 66528037642281) (lf 3277139)) (node (node (lf 12550643867) (lf 8707628889501600137224) (lf 12550643867) (lf 12550643867)) (node (lf 58829979639883) (lf 8707908131370195288106) (lf 58829979639883) (lf 58829979639883)) (lf 132507192107241) (lf 6862945485923151052828)) (node (node (lf 123156108116112) (lf 6936741460621285212172) (lf 123156108116112) (lf 123156108116112)) (node (lf 14832803989) (lf 8560172056890246201400) (lf 14832803989) (lf 14832803989)) (lf 141303956283625) (lf 119860592590926))) (node (node (node (lf 1630343) (lf 134155384815652) (lf 1630343) (lf 1630343)) (node (lf 133603213631667) (lf 8560117993903508357140) (lf 133603213631667) (lf 133603213631667)) (lf 1843297) (lf 17248952545)) (node (node (lf 5570207763) (lf 1044957723861254236) (lf 5570207763) (lf 5570207763)) (node (lf 138001260044443) (lf 945859281344233508) (lf 138001260044443) (lf 138001260044443)) (lf 1117024664621449384) (lf 3514795)) (node (node (lf 103914386186389) (lf 8560117987306438590472) (lf 103914386186389) (lf 103914386186389)) (node (lf 16040714383) (lf 1098979471933243440) (lf 16040714383) (lf 16040714383)) (lf 16577880275) (lf 100066832859176)) (node (node (lf 26940786647049) (lf 1098955282677366796) (lf 26940786647049) (lf 26940786647049)) (node (lf 16577650839) (lf 8560181066288524214332) (lf 16577650839) (lf 16577650839)) (lf 16980598971) (lf 860280996443275272))) (node (node (node (lf 5033271307) (lf 1004403883919212594) (lf 5033271307) (lf 5033271307)) (node (lf 4094107685) (lf 8117513229723985657876) (lf 4094107685) (lf 4094107685)) (lf 133056612319460) (lf 3375389)) (node (node (lf 5704491029) (lf 8559919828922833928200) (lf 5704491029) (lf 5704491029)) (node (lf 16912982202) (lf 1062960569982205988) (lf 16912982202) (lf 16912982202)) (lf 1941613) (lf 3309941)) (node (node (lf 8117288054694580748428) (lf 8560235080896750436360) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12470512451469814947858) (lf 1044943972181000240) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 136905641205973) (lf 123156980039726)) (node (node (lf 3959808043) (lf 9002857861673805905932) (lf 3959808043) (lf 3959808043)) (node (lf 104576584825608357357961242) (lf 8707908145663846449220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067180253) (lf 122604942032908)))) (node (node (node (node (lf 1204359) (lf 891817739512496148) (lf 1204359) (lf 1204359)) (node (lf 4094042149) (lf 1044916484390027284) (lf 4094042149) (lf 4094042149)) (lf 53332555767837) (lf 974959)) (node (node (lf 85771370446980) (lf 882810542942093372) (lf 85771370446980) (lf 85771370446980)) (node (lf 16577388695) (lf 101158828245028) (lf 16577388695) (lf 16577388695)) (lf 16040927463) (lf 3342661)) (node (node (lf 963870385950048390) (lf 882780298319003656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5839118407) (lf 7231952432688632627242) (lf 5839118407) (lf 5839118407)) (lf 16175194287) (lf 100065222246416)) (node (node (lf 1564815) (lf 828739301008506892) (lf 1564815) (lf 1564815)) (node (lf 51132995510293) (lf 9002857882564526833714) (lf 51132995510293) (lf 51132995510293)) (lf 2039929) (lf 1966192))) (node (node (node (lf 13221568645) (lf 107764957872164) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260750) (lf 1098959680723877908) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1008927827197329564) (lf 9445859000902036996286)) (node (node (lf 1187857) (lf 990900782491205702) (lf 1187857) (lf 1187857)) (node (lf 16644513960) (lf 1044932977064558628) (lf 16644513960) (lf 16644513960)) (lf 136905372803303) (lf 3490135)) (node (node (lf 12550627467) (lf 846751500763267080) (lf 12550627467) (lf 12550627467)) (node (lf 1486246157188947978) (lf 882803388063301680) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 16175177961) (lf 100066027552796)) (node (node (lf 15503581353) (lf 8560054939110678544396) (lf 15503581353) (lf 15503581353)) (node (lf 134705007206549) (lf 8560181064089500958776) (lf 134705007206549) (lf 134705007206549)) (lf 136905641238713) (lf 138552693194836))) (node (node (node (lf 139273) (lf 1004403883382341674) (lf 139273) (lf 139273)) (node (lf 133053390676114) (lf 8707709960891962720276) (lf 133053390676114) (lf 133053390676114)) (lf 1585337444088922144) (lf 3318163)) (node (node (lf 10134659219) (lf 1062977070374420584) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 1098981670956531748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7449960523) (lf 3211625)) (node (node (lf 121508719730843) (lf 7305757404690416893960) (lf 121508719730843) (lf 121508719730843)) (node (lf 15101190289) (lf 945859281344233520) (lf 15101190289) (lf 15101190289)) (lf 16309182643) (lf 136350717116456)) (node (node (lf 57727112224777) (lf 6936804511016068513804) (lf 57727112224777) (lf 57727112224777)) (node (lf 16711868629) (lf 8707908141265799938108) (lf 16711868629) (lf 16711868629)) (lf 16846250171) (lf 860288693024784392))) (node (node (node (lf 13624254603) (lf 891817741525762098) (lf 13624254603) (lf 13624254603)) (node (lf 7852204069) (lf 9003001981259928535060) (lf 7852204069) (lf 7852204069)) (lf 7047258181) (lf 3424553)) (node (node (lf 117108525670533) (lf 6272559592575707807752) (lf 117108525670533) (lf 117108525670533)) (node (lf 16912982172) (lf 1062964968028782628) (lf 16912982172) (lf 16912982172)) (lf 139104396091621) (lf 3449251)) (node (node (lf 8117414157133615890572) (lf 8707908112678497615880) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120410819158163) (lf 1098989367538040880) (lf 120410819158163) (lf 120410819158163)) (lf 1117027414004498644) (lf 116559910174766)) (node (node (lf 129205167022219) (lf 8560181039900245147660) (lf 129205167022219) (lf 129205167022219)) (node (lf 138003542139083) (lf 9002956974950468698186) (lf 138003542139083) (lf 138003542139083)) (lf 141304224719069) (lf 1004403881369075724)))) (node (node (node (node (lf 872488965) (lf 1004418175557320724) (lf 872488965) (lf 872488965)) (node (lf 7315365937) (lf 6789167512429386874900) (lf 7315365937) (lf 7315365937)) (lf 12839492372788973043740) (lf 2105583)) (node (node (lf 5301739535) (lf 1044957721713770556) (lf 5301739535) (lf 5301739535)) (node (lf 8120639543) (lf 111055640854564) (lf 8120639543) (lf 8120639543)) (lf 16040911047) (lf 3244363)) (node (node (lf 1261038683465875464) (lf 1044909887320260616) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 126457663250566) (lf 8117414162626811232298) (lf 126457663250566) (lf 126457663250566)) (lf 16040911023) (lf 136349106503696)) (node (node (lf 2214830097) (lf 909804095509135372) (lf 2214830097) (lf 2214830097)) (node (lf 12544308438262509764628) (lf 9003001997752602951730) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 13872528070710259515448) (lf 117661971955796))) (node (node (node (lf 9597689991) (lf 111063492804644) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688721) (lf 7305712375291212873748) (lf 62125695688721) (lf 62125695688721)) (lf 794719) (lf 8658034801)) (node (node (lf 9731956877) (lf 1099000917913403462) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648923) (lf 882806686598234148) (lf 103916399648923) (lf 103916399648923)) (lf 132506789388457) (lf 3277149)) (node (node (lf 1286173) (lf 990866690986606600) (lf 1286173) (lf 1286173)) (node (lf 128657491845258) (lf 846777889042399280) (lf 128657491845258) (lf 128657491845258)) (lf 1990771) (lf 116558702215196)) (node (node (lf 12282355847) (lf 828739301008605196) (lf 12282355847) (lf 12282355847)) (node (lf 12618104422856248672326) (lf 9002956965054864048184) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17249018041) (lf 136355548954736))) (node (node (node (lf 92918464454789) (lf 1098983323848310826) (lf 92918464454789) (lf 92918464454789)) (node (lf 3825623061) (lf 8117450179329202356244) (lf 3825623061) (lf 3825623061)) (lf 942187) (lf 3440913)) (node (node (lf 12013723795) (lf 5460866824533992112136) (lf 12013723795) (lf 12013723795)) (node (lf 4094124061) (lf 1044942872669356068) (lf 4094124061) (lf 4094124061)) (lf 15906726091) (lf 3285391)) (node (node (lf 103914654638221) (lf 7748515291257270468616) (lf 103914654638221) (lf 103914654638221)) (node (lf 15034073232) (lf 1098981670956531760) (lf 15034073232) (lf 15034073232)) (lf 8389599349) (lf 123156577386536)) (node (node (lf 57728185999369) (lf 8707691942095406694412) (lf 57728185999369) (lf 57728185999369)) (node (lf 15034138836) (lf 8117459212916736180292) (lf 15034138836) (lf 15034138836)) (lf 70926889558109) (lf 891817738707189768))) (node (node (node (lf 13624369291) (lf 1044957721042681906) (lf 13624369291) (lf 13624369291)) (node (lf 7852236821) (lf 93461709930532) (lf 7852236821) (lf 7852236821)) (lf 7315693605) (lf 3424567)) (node (node (lf 954848892909928580) (lf 6936642379230459625480) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564859) (lf 1062977062656868388) (lf 1564859) (lf 1564859)) (lf 138554573168874) (lf 3391869)) (node (node (lf 86441664369572614215221262) (lf 6272559594774731063308) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981902380739747986) (lf 1098993765584617520) (lf 981902380739747986) (lf 981902380739747986)) (lf 8121147447) (lf 119858981978166)) (node (node (lf 128655344099466) (lf 8707908114877520871436) (lf 128655344099466) (lf 128655344099466)) (node (lf 138003407790235) (lf 9003056058540317540434) (lf 138003407790235) (lf 138003407790235)) (lf 141304224522429) (lf 1004411577950584844)))) (node (node (node (node (lf 1409392645) (lf 1099000914557960212) (lf 1409392645) (lf 1409392645)) (node (lf 7315169293) (lf 846758097833033748) (lf 7315169293) (lf 7315169293)) (lf 139103053766869) (lf 2056431)) (node (node (lf 11745239183) (lf 1004411581708681284) (lf 11745239183) (lf 11745239183)) (node (lf 991289) (lf 129749620228132) (lf 991289) (lf 991289)) (lf 1892551) (lf 3359055)) (node (node (lf 6107144219) (lf 6936741458422261956616) (lf 6107144219) (lf 6107144219)) (node (lf 4765294601) (lf 8560172049193664806954) (lf 4765294601) (lf 4765294601)) (lf 62129722695729) (lf 119856431841296)) (node (node (lf 6509830161) (lf 1062926485121433612) (lf 6509830161) (lf 6509830161)) (node (lf 14295916693) (lf 9002857885863061717048) (lf 14295916693) (lf 14295916693)) (lf 136905775554745) (lf 131955757547606))) (node (node (node (lf 1171591) (lf 127556167467044) (lf 1171591) (lf 1171591)) (node (lf 62125695639569) (lf 6936804515414115024916) (lf 62125695639569) (lf 62125695639569)) (lf 1843423) (lf 17249050865)) (node (node (lf 10805715085) (lf 1044950575089516626) (lf 10805715085) (lf 10805715085)) (node (lf 138001394393243) (lf 1098979471933243428) (lf 138001394393243) (lf 138001394393243)) (lf 9150666052579048063144) (lf 3408225)) (node (node (lf 51131384569869) (lf 9002812823478508863496) (lf 51131384569869) (lf 51131384569869)) (node (lf 16040714443) (lf 945857082320945200) (lf 16040714443) (lf 16040714443)) (lf 16577896691) (lf 116558702215196)) (node (node (lf 126455515512966) (lf 945832893065068556) (lf 126455515512966) (lf 126455515512966)) (node (lf 16577650899) (lf 7305793462074738245692) (lf 16577650899) (lf 16577650899)) (lf 8255135803) (lf 14965792804))) (node (node (node (lf 92368171745412) (lf 122610311200816) (lf 92368171745412) (lf 92368171745412)) (node (lf 7852236851) (lf 8560181044298291658772) (lf 7852236851) (lf 7852236851)) (lf 1990885) (lf 3408153)) (node (node (lf 14161436819) (lf 6936606350433440595976) (lf 14161436819) (lf 14161436819)) (node (lf 1024061) (lf 1062958370958917668) (lf 1024061) (lf 1024061)) (lf 16846250187) (lf 3482023)) (node (node (lf 121506572181645) (lf 9002893888271801679880) (lf 121506572181645) (lf 121506572181645)) (node (lf 16107962512) (lf 1044942872669356080) (lf 16107962512) (lf 16107962512)) (lf 136905641320661) (lf 100067235512366)) (node (node (lf 15637749897) (lf 7748479264659274694668) (lf 15637749897) (lf 15637749897)) (node (lf 16644833492) (lf 8560235113882099269700) (lf 16644833492) (lf 16644833492)) (lf 114852675792886373586534460) (lf 1044957718224109576))) (node (node (node (lf 1946296333) (lf 882810542673657912) (lf 1946296333) (lf 1946296333)) (node (lf 11437512784544570728470) (lf 882798990016725028) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 15906709733) (lf 3440955)) (node (node (lf 712727) (lf 8117233999950018412552) (lf 712727) (lf 712727)) (node (lf 1459221260487139332) (lf 846770192460939306) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 7584211051) (lf 3506559)) (node (node (lf 1564833) (lf 7453151215494289850380) (lf 1564833) (lf 1564833)) (node (lf 1744981) (lf 1062977062656868400) (lf 1744981) (lf 1744981)) (lf 16712130775) (lf 116560715481146)) (node (node (lf 3288686605) (lf 801722100888141844) (lf 3288686605) (lf 3288686605)) (lf 9224371956933029609626) (lf 139104127525053) (lf 105013292859412))))) (node (node (node (node (node (lf 1138821) (lf 1004403881905946644) (lf 1138821) (lf 1138821)) (node (lf 4093992973) (lf 909808493555646484) (lf 4093992973) (lf 4093992973)) (lf 53332555816989) (lf 9335178535360133824700)) (node (node (lf 702640716170477700) (lf 1062954527768805432) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16577405111) (lf 1062942977795899428) (lf 16577405111) (lf 16577405111)) (lf 16443547845) (lf 3195205)) (node (node (lf 12282159239) (lf 801715503818375176) (lf 12282159239) (lf 12282159239)) (node (lf 125358554259588) (lf 1062942977795948586) (lf 125358554259588) (lf 125358554259588)) (lf 16175194347) (lf 8855193839290336739344)) (node (node (lf 1826971) (lf 765688905285795852) (lf 1826971) (lf 1826971)) (node (lf 46734814781461) (lf 7231970451485188653106) (lf 46734814781461) (lf 46734814781461)) (lf 16577781943) (lf 1753174))) (node (node (node (lf 4630814725) (lf 122607894986788) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 990873288056373268) (lf 16040452267) (lf 16040452267)) (lf 139103322218653) (lf 2023615)) (node (node (lf 13892706439) (lf 1099000917779185732) (lf 13892706439) (lf 13892706439)) (node (lf 16644513974) (lf 891810587452260388) (lf 16644513974) (lf 16644513974)) (lf 7584161833) (lf 3424597)) (node (node (lf 14698127515) (lf 9002776794681489833992) (lf 14698127515) (lf 14698127515)) (node (lf 1486246157188972619) (lf 9003074050948594499626) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16175194349) (lf 92369446043676)) (node (node (lf 335909) (lf 7231889365801174908940) (lf 335909) (lf 335909)) (node (lf 16443416773) (lf 8707746009480191049784) (lf 16443416773) (lf 16443416773)) (lf 17249018101) (lf 119860995244116))) (node (node (node (lf 1122313) (lf 105014769352746) (lf 1122313) (lf 1122313)) (node (lf 102266796662930) (lf 9002839851673342902292) (lf 102266796662930) (lf 102266796662930)) (lf 1585320401457348640) (lf 3219847)) (node (node (lf 5570224147) (lf 1062972122370768988) (lf 5570224147) (lf 5570224147)) (node (lf 7010609527555859234970) (lf 990895278289027108) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1925227) (lf 3539297)) (node (node (lf 121506572230805) (lf 8707691939896383438856) (lf 121506572230805) (lf 121506572230805)) (node (lf 131405532717199) (lf 882808885621522480) (lf 131405532717199) (lf 131405532717199)) (lf 16577880243) (lf 1376296)) (node (node (lf 57727649128485) (lf 6936777489418304241676) (lf 57727649128485) (lf 57727649128485)) (node (lf 135804116066455) (lf 8707755018878469062716) (lf 135804116066455) (lf 135804116066455)) (lf 16846315739) (lf 1004396184519131144))) (node (node (node (lf 9597722763) (lf 1004406082942500914) (lf 9597722763) (lf 9597722763)) (node (lf 4094107669) (lf 8560235087493820203028) (lf 4094107669) (lf 4094107669)) (lf 1876069) (lf 3391773)) (node (node (lf 696341) (lf 8707493781512778776584) (lf 696341) (lf 696341)) (node (lf 138551150198940) (lf 1098989367538040868) (lf 138551150198940) (lf 138551150198940)) (lf 8389533805) (lf 3252619)) (node (node (lf 8117414157133615939732) (lf 9002956938666584981512) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12470512453668838203410) (lf 1062958370958917680) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 139104664461525) (lf 131953073193006)) (node (node (lf 102816082649227) (lf 7305793435686459179020) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510733439179) (lf 9003056050843736145988) (lf 121510733439179) (lf 121510733439179)) (lf 139105067180221) (lf 76970042195980)))) (node (node (node (node (lf 1204363) (lf 1004411578487455764) (lf 1204363) (lf 1204363)) (node (lf 3288637453) (lf 1062930883167944724) (lf 3288637453) (lf 3288637453)) (lf 68725987057693) (lf 115457138689183988937637950)) (node (node (lf 85771571798148) (lf 1004410481660166204) (lf 85771571798148) (lf 85771571798148)) (node (lf 9076653869361651925142) (lf 103358119936036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577798375) (lf 3424585)) (node (node (lf 3825377289) (lf 891787497707962376) (lf 3825377289) (lf 3825377289)) (node (lf 127008023109831) (lf 8707691958588081111082) (lf 127008023109831) (lf 127008023109831)) (lf 16040943823) (lf 1179664)) (node (node (lf 1826959) (lf 846753699786424332) (lf 1826959) (lf 1826959)) (node (lf 64327672045589) (lf 9002893911361545863218) (lf 64327672045589) (lf 64327672045589)) (lf 66528440393833) (lf 2031736))) (node (node (node (lf 10000375941) (lf 122608700391460) (lf 10000375941) (lf 10000375941)) (node (lf 3288719401) (lf 6789203541226405904404) (lf 3288719401) (lf 3288719401)) (lf 9298167940976811344028) (lf 8658067577)) (node (node (lf 26939175837705) (lf 1004423676470984774) (lf 26939175837705) (lf 26939175837705)) (node (lf 94905178124558541550665754) (lf 1062947375842476068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132506789404841) (lf 3539287)) (node (node (lf 14698111115) (lf 882780298319101960) (lf 14698111115) (lf 14698111115)) (node (lf 128657491869899) (lf 1044932977064558640) (lf 128657491869899) (lf 128657491869899)) (lf 17248952557) (lf 102265050841116)) (node (node (lf 12282306695) (lf 8707628891700623392780) (lf 12282306695) (lf 12282306695)) (node (lf 134704470204565) (lf 8707755016679445807160) (lf 134704470204565) (lf 134704470204565)) (lf 16712114361) (lf 119861129461846))) (node (node (node (lf 2751602697) (lf 860290894329774122) (lf 2751602697) (lf 2751602697)) (node (lf 1089973376620322962) (lf 9002857866071852417044) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1843421) (lf 3178765)) (node (node (lf 10403094675) (lf 1099005865245966440) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 891820483057057828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7181262891) (lf 3178861)) (node (node (lf 88521223348365) (lf 8560136001704948105224) (lf 88521223348365) (lf 88521223348365)) (node (lf 16174932113) (lf 990895278289027120) (lf 16174932113) (lf 16174932113)) (lf 9224480056519836713138) (lf 138549740404776)) (node (node (lf 31339370061833) (lf 7231952416195958210572) (lf 31339370061833) (lf 31339370061833)) (node (lf 16711950551) (lf 9003056046445689634876) (lf 16711950551) (lf 16711950551)) (lf 16846119099) (lf 1004406080123928584))) (node (node (node (lf 11476787339) (lf 1004411580500721714) (lf 11476787339) (lf 11476787339)) (node (lf 7852204053) (lf 8707908119275567382548) (lf 7852204053) (lf 7852204053)) (lf 7047258149) (lf 3359023)) (node (node (lf 85771907383428) (lf 666607514862911496) (lf 85771907383428) (lf 85771907383428)) (node (lf 516155) (lf 1098993765584617508) (lf 516155) (lf 516155)) (lf 1135039063399416036) (lf 3506553)) (node (node (lf 270359) (lf 9003056017858387312648) (lf 270359) (lf 270359)) (node (lf 133605361377491) (lf 990907372917112880) (lf 133605361377491) (lf 133605361377491)) (lf 1135041812513980628) (lf 1490998)) (node (node (lf 102266259726474) (lf 8707754992490189996044) (lf 102266259726474) (lf 102266259726474)) (node (lf 121510733373595) (lf 8560280157574954451026) (lf 121510733373595) (lf 121510733373595)) (lf 141304224719037) (lf 860290892316508172)))) (node (node (node (node (lf 1409359877) (lf 1004423673115541524) (lf 1409359877) (lf 1409359877)) (node (lf 7315267597) (lf 8707628896098669903892) (lf 7315267597) (lf 7315267597)) (lf 12839492374438441811996) (lf 2105567)) (node (node (lf 5301985295) (lf 1062954528037240892) (lf 5301985295) (lf 5301985295)) (node (lf 3825655849) (lf 115454224236580) (lf 3825655849) (lf 3825655849)) (lf 1958119) (lf 3260747)) (node (node (lf 1261038684136980488) (lf 1062924286098178056) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 126458200121478) (lf 8560136020396645777450) (lf 126458200121478) (lf 126458200121478)) (lf 16040714415) (lf 138548129792016)) (node (node (lf 6509830173) (lf 945832893064970252) (lf 6509830173) (lf 6509830173)) (node (lf 14832804051) (lf 9003056040948131495986) (lf 14832804051) (lf 14832804051)) (lf 13872528070710259417144) (lf 123159530176596))) (node (node (node (lf 10134560903) (lf 122609103093796) (lf 10134560903) (lf 10134560903)) (node (lf 3288670225) (lf 8560090972305744085012) (lf 3288670225) (lf 3288670225)) (lf 778331) (lf 8658034785)) (node (node (lf 9731956873) (lf 1004418179181199434) (lf 9731956873) (lf 9731956873)) (node (lf 138001394393267) (lf 891813885987192868) (lf 138001394393267) (lf 138001394393267)) (lf 136904835899561) (lf 3293533)) (node (node (lf 33537050976269) (lf 1044909887320358920) (lf 33537050976269) (lf 33537050976269)) (node (lf 1695823) (lf 882806686598234160) (lf 1695823) (lf 1695823)) (lf 7852679251) (lf 117658213859356)) (node (node (lf 15503646895) (lf 846753699786522636) (lf 15503646895) (lf 15503646895)) (node (lf 12617996332616565440534) (lf 9003002001051137835064) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16712016057) (lf 8265105228598277226574))) (node (node (node (lf 756683911430455428) (lf 105015708942384) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7852204083) (lf 8560172037099036901396) (lf 7852204083) (lf 7852204083)) (lf 1594336947366314084) (lf 3457297)) (node (node (lf 14161207443) (lf 630578717038575624) (lf 14161207443) (lf 14161207443)) (node (lf 8389107771) (lf 1062957271447273508) (lf 8389107771) (lf 8389107771)) (lf 15906726059) (lf 3375473)) (node (node (lf 121506840682637) (lf 8117450172732132589576) (lf 121506840682637) (lf 121506840682637)) (node (lf 16107815056) (lf 891820483057057840) (lf 16107815056) (lf 16107815056)) (lf 8389566549) (lf 131952670539816)) (node (node (lf 10920940896786848227336) (lf 9002839847275296391180) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 136354475983060) (lf 8707755023276515573828) (lf 136354475983060) (lf 136354475983060)) (lf 68727329366109) (lf 1004411577682149384))) (node (node (node (lf 13624500363) (lf 1099000916571226162) (lf 13624500363) (lf 13624500363)) (node (lf 7852040213) (lf 801734195516096548) (lf 7852040213) (lf 7852040213)) (lf 7852564549) (lf 3506487)) (node (node (lf 116558702747780) (lf 7231790284410349322248) (lf 116558702747780) (lf 116558702747780)) (node (lf 1564855) (lf 1099005860212703268) (lf 1564855) (lf 1564855)) (lf 138554371817700) (lf 3416479)) (node (node (lf 1319067) (lf 666609713886167052) (lf 1319067) (lf 1319067)) (node (lf 1089988771796639890) (lf 1044956066809086000) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7986667575) (lf 131953610063926)) (node (node (lf 1053944579064422538) (lf 9003074034455920082956) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 9224371956933029675210) (lf 8707908158857985982556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139104664527069) (lf 1004423672578670604)))) (node (node (node (node (lf 2483134469) (lf 105014769303588) (lf 2483134469) (lf 2483134469)) (node (lf 7315365901) (lf 882786895388868628) (lf 7315365901) (lf 7315365901)) (lf 121510733455517) (lf 2056415)) (node (node (lf 13892722831) (lf 1004423676336767044) (lf 13892722831) (lf 13892722831)) (node (lf 8120639529) (lf 134148203610148) (lf 8120639529) (lf 8120639529)) (lf 1908841) (lf 3440975)) (node (node (lf 6107389979) (lf 7231889363602151653384) (lf 6107389979) (lf 6107389979)) (node (lf 7047012361) (lf 8707746001783609655338) (lf 7047012361) (lf 7047012361)) (lf 13577380161132323242088) (lf 123154966773776)) (node (node (lf 10805813393) (lf 1098955282677268492) (lf 10805813393) (lf 10805813393)) (node (lf 134704470319253) (lf 7305793459875714990136) (lf 134704470319253) (lf 134704470319253)) (lf 16712130793) (lf 131956025983066))) (node (node (node (lf 13355835527) (lf 127558314950692) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 7231952420594004721684) (lf 1466419) (lf 1466419)) (lf 1827035) (lf 17249050849)) (node (node (lf 10805715081) (lf 1044957723190165586) (lf 10805715081) (lf 10805715081)) (node (lf 102816351084699) (lf 882808885621522468) (lf 102816351084699) (lf 102816351084699)) (lf 1080992019110461608) (lf 3440993)) (node (node (lf 85835946946058649289785356) (lf 7231952413996934955016) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13893197967) (lf 990893079265738800) (lf 13893197967) (lf 13893197967)) (lf 16846332147) (lf 119857237147676)) (node (node (lf 126456052383878) (lf 990868890009862156) (lf 126456052383878) (lf 126456052383878)) (node (lf 14430134423) (lf 8560172059089269456956) (lf 14430134423) (lf 14430134423)) (lf 16980599027) (lf 860268901815189512))) (node (node (node (lf 92368641532038) (lf 127556167467056) (lf 92368641532038) (lf 92368641532038)) (node (lf 3422855189) (lf 9002902902068126203924) (lf 3422855189) (lf 3422855189)) (lf 1925351) (lf 3424537)) (node (node (lf 7748434236364146507923) (lf 7231754255613330292744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107741) (lf 1098987168514752548) (lf 8389107741) (lf 8389107741)) (lf 16846250155) (lf 3506545)) (node (node (lf 121508719730837) (lf 8707754990291166740488) (lf 121508719730837) (lf 121508719730837)) (node (lf 1728595) (lf 1062957271447273520) (lf 1728595) (lf 1728595)) (lf 139104664576213) (lf 1425454)) (node (node (lf 128105521160329) (lf 8117414146134136815628) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794139) (lf 9002956971651933814852) (lf 1794139) (lf 1794139)) (lf 139105067245805) (lf 1062954524547579912))) (node (node (node (lf 9887580933094851559428) (lf 1004410481391730744) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416639155) (lf 891806189405683748) (lf 12416639155) (lf 12416639155)) (lf 16443580645) (lf 3522875)) (node (node (lf 5838659603) (lf 8559955857719852957704) (lf 5838659603) (lf 5838659603)) (node (lf 125908377182341) (lf 882798990016774186) (lf 125908377182341) (lf 125908377182341)) (lf 7584211047) (lf 85771570872336)) (node (node (lf 1826977) (lf 7748299120674179547148) (lf 1826977) (lf 1826977)) (node (lf 51132995625029) (lf 1099005860212703280) (lf 51132995625029) (lf 51132995625029)) (lf 16712130743) (lf 138550948364346)) (node (node (lf 7315267627) (lf 828743699055018004) (lf 7315267627) (lf 7315267627)) (lf 9224371956382669815962) (lf 9445872513900345131228) (lf 122605478903828))))) (node (node (node (node (node (lf 1204357) (lf 1004406080929234964) (lf 1204357) (lf 1204357)) (node (lf 7315365931) (lf 945837291111481364) (lf 7315365931) (lf 7315365931)) (lf 51133398294557) (lf 9445872510601273245884)) (node (node (lf 79174300680324) (lf 1062972119954849848) (lf 79174300680324) (lf 79174300680324)) (node (lf 12282388631) (lf 1098971775351734308) (lf 12282388631) (lf 12282388631)) (lf 1099008067021611204) (lf 3227973)) (node (node (lf 14429642887) (lf 828737101985251336) (lf 14429642887) (lf 14429642887)) (node (lf 125358554259588) (lf 1098971775351783466) (lf 125358554259588) (lf 125358554259588)) (lf 16175194343) (lf 95667175669776)) (node (node (lf 1237135) (lf 76969035464716) (lf 1237135) (lf 1237135)) (node (lf 64327135158293) (lf 8117414167024857743410) (lf 64327135158293) (lf 64327135158293)) (lf 16577650871) (lf 1785946))) (node (node (node (lf 9463472261) (lf 105015977410596) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971407) (lf 1044916484390125588) (lf 131403384971407) (lf 131403384971407)) (lf 139103053717661) (lf 1958111)) (node (node (lf 13892968591) (lf 1004413780866187334) (lf 13892968591) (lf 13892968591)) (node (lf 136351858475176) (lf 909824986230177828) (lf 136351858475176) (lf 136351858475176)) (lf 8121032745) (lf 3359063)) (node (node (lf 12550627475) (lf 801715503818473480) (lf 12550627475) (lf 12550627475)) (node (lf 1486237360290619402) (lf 828760191729549360) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16175194345) (lf 92369446043676)) (node (node (lf 12282355881) (lf 7305676342096147333132) (lf 12282355881) (lf 12282355881)) (node (lf 14295802005) (lf 9002893914660080746552) (lf 14295802005) (lf 14295802005)) (lf 141303956283577) (lf 131955623329876))) (node (node (node (lf 1140924423) (lf 860285396771553322) (lf 1140924423) (lf 1140924423)) (node (lf 133053390700723) (lf 7231970434992514236436) (lf 133053390700723) (lf 133053390700723)) (lf 12987084341976450695200) (lf 3227907)) (node (node (lf 5570256915) (lf 1099000919389798492) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029098) (lf 1044938474622779428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7315742795) (lf 3162467)) (node (node (lf 103914386186381) (lf 9002839845076273135624) (lf 103914386186381) (lf 103914386186381)) (node (lf 8781650092016033906830) (lf 891816085010481200) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846315731) (lf 123156577386536)) (node (node (lf 31338833158153) (lf 8707664920497642422284) (lf 31338833158153) (lf 31338833158153)) (node (lf 9076798001593970114710) (lf 9002956967253887303740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846315707) (lf 860285394489851912))) (node (node (node (lf 10403029131) (lf 882810542271004722) (lf 10403029131) (lf 10403029131)) (node (lf 7852236857) (lf 9002956945263654748180) (lf 7852236857) (lf 7852236857)) (lf 7315726437) (lf 3522845)) (node (node (lf 5704491029) (lf 9002641686692668473352) (lf 5704491029) (lf 5704491029)) (node (lf 138551150198940) (lf 990907372917112868) (lf 138551150198940) (lf 138551150198940)) (lf 13429788193594314408036) (lf 3375481)) (node (node (lf 8117414157133615939724) (lf 8560280116893024223240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 120410953392339) (lf 1098987168514752560) (lf 120410953392339) (lf 120410953392339)) (lf 1135043461982863588) (lf 136351119769646)) (node (node (lf 129205167055019) (lf 8560172032700990390284) (lf 129205167055019) (lf 129205167055019)) (node (lf 138003542139091) (lf 8707908146763358076998) (lf 138003542139091) (lf 138003542139091)) (lf 139105067049149) (lf 105012756086796)))) (node (node (node (node (lf 80273610948740) (lf 909832138022010900) (lf 80273610948740) (lf 80273610948740)) (node (lf 7315267621) (lf 1098959680723779604) (lf 7315267621) (lf 7315267621)) (lf 12839492374438441861204) (lf 2105595)) (node (node (lf 1171471) (lf 1004411581171810364) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 107756703318052) (lf 1515577) (lf 1515577)) (lf 15638257863) (lf 3457353)) (node (node (lf 1261025489326342152) (lf 909801896485879816) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 126458200178887) (lf 7231970447087142141994) (lf 126458200178887) (lf 126458200178887)) (lf 16040943791) (lf 116557896908816)) (node (node (lf 8191210140627507527822) (lf 882782497342259212) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327135043605) (lf 9002902918560800620594) (lf 64327135043605) (lf 64327135043605)) (lf 70926621122665) (lf 2064508))) (node (node (node (lf 13221601413) (lf 108864469516324) (lf 13221601413) (lf 13221601413)) (node (lf 3288719377) (lf 6936777493816350752788) (lf 3288719377) (lf 3288719377)) (lf 1135030266232471708) (lf 8658067569)) (node (node (lf 10035244966473436872712) (lf 1044957722384859206) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 94905178124558541550600218) (lf 1098976173398310948) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 136904835915945) (lf 3359067)) (node (node (lf 14698373275) (lf 891787497708060680) (lf 14698373275) (lf 14698373275)) (node (lf 119860593516682) (lf 1062947375842476080) (lf 119860593516682) (lf 119860593516682)) (lf 17248952553) (lf 1277980)) (node (node (lf 15503646889) (lf 9002776796880513089548) (lf 15503646889) (lf 15503646889)) (node (lf 9003002017000365523092) (lf 9002902921859335503928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249018089) (lf 123159932829786))) (node (node (node (lf 335881) (lf 1004423674591936554) (lf 335881) (lf 335881)) (node (lf 4094107699) (lf 7305793440084505690132) (lf 4094107699) (lf 4094107699)) (lf 2105569) (lf 3326221)) (node (node (lf 12013707411) (lf 1099005867393450088) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 945863679390810148) (lf 1548349) (lf 1548349)) (lf 16040960235) (lf 3244397)) (node (node (lf 103914654638229) (lf 8707709954294892953608) (lf 103914654638229) (lf 103914654638229)) (node (lf 16175079569) (lf 1044938474622779440) (lf 16175079569) (lf 16175079569)) (lf 2007157) (lf 116559507521576)) (node (node (lf 57728186064937) (lf 7305739392490930634764) (lf 57728186064937) (lf 57728186064937)) (node (lf 16711950549) (lf 9003074060844199149628) (lf 16711950549) (lf 16711950549)) (lf 9298289549712696230074) (lf 882810539452432392))) (node (node (node (lf 13624270987) (lf 909832140035276850) (lf 13624270987) (lf 13624270987)) (node (lf 4093943829) (lf 9003056024455457079316) (lf 4093943829) (lf 4093943829)) (lf 7852630117) (lf 3408175)) (node (node (lf 116558702747794) (lf 6567707497755597504520) (lf 116558702747794) (lf 116558702747794)) (node (lf 516151) (lf 1062970465587003428) (lf 516151) (lf 516151)) (lf 1135039063399416036) (lf 3539321)) (node (node (lf 221207) (lf 9003074032256896827400) (lf 221207) (lf 221207)) (node (lf 133605092909203) (lf 1044950569250865200) (lf 133605092909203) (lf 133605092909203)) (lf 1135043461982748884) (lf 116560447045686)) (node (node (lf 128655344124075) (lf 9002956940865608237068) (lf 128655344124075) (lf 128655344124075)) (node (lf 138003407855819) (lf 9003002015344788996178) (lf 138003407855819) (lf 138003407855819)) (lf 141304224653533) (lf 1004406080392364044)))) (node (node (node (node (lf 2483101701) (lf 1044957719029415956) (lf 2483101701) (lf 2483101701)) (node (lf 4093943821) (lf 801722100888240148) (lf 4093943821) (lf 4093943821)) (lf 139103322218715) (lf 2105535)) (node (node (lf 9731956875) (lf 1099000917242314812) (lf 9731956875) (lf 9731956875)) (node (lf 8120639543) (lf 120952453464100) (lf 8120639543) (lf 8120639543)) (lf 16577781959) (lf 3293515)) (node (node (lf 1261038684136964104) (lf 1098953083654012936) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 1035945575865442438) (lf 8707709972986590625834) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8855513644349823500462) (lf 116557896908816)) (node (node (lf 270353) (lf 990868890009763852) (lf 270353) (lf 270353)) (node (lf 14295916741) (lf 9003074055346641010738) (lf 14295916741) (lf 14295916741)) (lf 136905775554793) (lf 131955623329876))) (node (node (node (lf 1122439) (lf 122609640030244) (lf 1122439) (lf 1122439)) (node (lf 7583703081) (lf 8707664924895688933396) (lf 7583703081) (lf 7583703081)) (lf 778327) (lf 8657969249)) (node (node (lf 88520417976457) (lf 1044957722653294666) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916399583387) (lf 1044936275599491108) (lf 103916399583387) (lf 103916399583387)) (lf 136905372803241) (lf 3318163)) (node (node (lf 51129237020685) (lf 1062924286098276360) (lf 51129237020685) (lf 51129237020685)) (node (lf 12322920488879339913230) (lf 891813885987192880) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 7852679219) (lf 123155772080156)) (node (node (lf 100067236446342) (lf 882782497342357516) (lf 100067236446342) (lf 100067236446342)) (node (lf 12618104422856248573974) (lf 9003056044246666379320) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9445854497302812360888) (lf 8265123246295321624660))) (node (node (node (lf 79174032212100) (lf 122608700391472) (lf 79174032212100) (lf 79174032212100)) (node (lf 4094058533) (lf 9002893894868871446548) (lf 4094058533) (lf 4094058533)) (lf 1892581) (lf 3522833)) (node (node (lf 12013756563) (lf 6272523563778688778248) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 1098986069003108388) (lf 4094124061) (lf 4094124061)) (lf 16040943819) (lf 3441009)) (node (node (lf 121508719763613) (lf 8560172030501967134728) (lf 121508719763613) (lf 121508719763613)) (node (lf 131956429406352) (lf 945863679390810160) (lf 131956429406352) (lf 131956429406352)) (lf 112434676557187077582389332) (lf 136350717116456)) (node (node (lf 12416524425) (lf 7231970430594467725324) (lf 12416524425) (lf 12416524425)) (node (lf 16644751572) (lf 9002902928456405270596) (lf 16644751572) (lf 16644751572)) (lf 68727329235005) (lf 1004413776705437704))) (node (node (node (lf 7453250302387237781643) (lf 860290895269298232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437260579666835947542) (lf 828755793682972708) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7852564517) (lf 3522871)) (node (node (lf 1237015) (lf 7305577260705321746440) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 1099008059235991588) (lf 1564847) (lf 1564847)) (lf 138554573168868) (lf 3359103)) (node (node (lf 1319063) (lf 6567707499954620760076) (lf 1319063) (lf 1319063)) (node (lf 1089990970819895442) (lf 1062970465587003440) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 16712130803) (lf 136351656640566)) (node (node (lf 3288686629) (lf 765693303332306964) (lf 3288686629) (lf 3288686629)) (node (lf 8191345281055680184474) (lf 9003056064037875679324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139104664527037) (lf 1044957718492545036)))) (node (node (node (node (lf 4630618117) (lf 12818186276) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 891794094777827348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 139103053766813) (lf 2056383)) (node (node (lf 11745222795) (lf 1044957722250641476) (lf 11745222795) (lf 11745222795)) (node (lf 136901614297257) (lf 828760191729549348) (lf 136901614297257) (lf 136901614297257)) (lf 8121032807) (lf 3162451)) (node (node (lf 10537361555) (lf 7305676339897124077576) (lf 10537361555) (lf 10537361555)) (node (lf 7046995977) (lf 8560181056392919564330) (lf 7046995977) (lf 7046995977)) (lf 13577380161132323242032) (lf 136349106503696)) (node (node (lf 15100813469) (lf 765688905688498188) (lf 15100813469) (lf 15100813469)) (node (lf 14832804037) (lf 7748515317645549535288) (lf 14832804037) (lf 14832804037)) (lf 136905775456441) (lf 131956428636256))) (node (node (node (lf 1237127) (lf 129755190755364) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 7748461254658811691028) (lf 3959873587) (lf 3959873587)) (lf 1827031) (lf 17249018097)) (node (node (lf 720655664502898824) (lf 1099000918718709842) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001260109995) (lf 891816085010481188) (lf 138001260109995) (lf 138001260109995)) (lf 1117020816129425576) (lf 3473761)) (node (node (lf 85837127663781805736280084) (lf 7305739390291907379208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16040714439) (lf 1044936275599491120) (lf 16040714439) (lf 16040714439)) (lf 16443662547) (lf 7896134290838605381660)) (node (node (lf 126456052433030) (lf 1044912086343614476) (lf 126456052433030) (lf 126456052433030)) (node (lf 16577650887) (lf 8707746011679214305340) (lf 16577650887) (lf 16577650887)) (lf 16980599019) (lf 105012487553032))) (node (node (node (lf 92368641532036) (lf 127558314950704) (lf 92368641532036) (lf 92368641532036)) (node (lf 7852154917) (lf 7748542319452104507412) (lf 7852154917) (lf 7852154917)) (lf 1990887) (lf 3490073)) (node (node (lf 1220629) (lf 7305541231908302716936) (lf 1220629) (lf 1220629)) (node (lf 139100906021021) (lf 945866977925742628) (lf 139100906021021) (lf 139100906021021)) (lf 15772246187) (lf 3539313)) (node (node (lf 121508719730829) (lf 9002902895471056437256) (lf 121508719730829) (lf 121508719730829)) (node (lf 50033618231379) (lf 1098986069003108400) (lf 50033618231379) (lf 50033618231379)) (lf 139104933028069) (lf 113261375242286)) (node (node (lf 127555698237576) (lf 8560136003903971360780) (lf 127555698237576) (lf 127555698237576)) (node (lf 51133398278219) (lf 8560280149878373056580) (lf 51133398278219) (lf 51133398278219)) (lf 139105067245789) (lf 1098983321566609416))) (node (node (node (lf 86321394720907) (lf 891817741928415288) (lf 86321394720907) (lf 86321394720907)) (node (lf 101717107957911) (lf 945849385739436068) (lf 101717107957911) (lf 101717107957911)) (lf 15638241477) (lf 3350935)) (node (node (lf 5838921751) (lf 9002677715489687502856) (lf 5838921751) (lf 5838921751)) (node (lf 15302557893) (lf 891806189405732906) (lf 15302557893) (lf 15302557893)) (lf 7584211023) (lf 85771570872336)) (node (node (lf 1269911) (lf 8117234002149041668108) (lf 1269911) (lf 1269911)) (node (lf 64327672045651) (lf 1099008059235991600) (lf 64327672045651) (lf 64327672045651)) (lf 16577880279) (lf 116560715481146)) (node (node (lf 4093992997) (lf 846758097832935444) (lf 4093992997) (lf 4093992997)) (lf 1810525) (lf 9445872513900345131196) (lf 122605479002132))))))
set_option maxRecDepth 524288 in
private def p25969 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ba36cca8f08ea2a72369c38314391b2606d854b04951b1e17b8cd88d8700b462b46b78902321235ac211135910d614b86e686bf10d41af46818b7e31b233fc219195d0a56662829485df009c62a421f85e2087a13dc2ef04f509de177827684430bc4110467d8d0219f233bc6810ced198634086608caf1a0432b465f8d86197a327c67f0c9d1ace35b86b48d5f1b6c36c468f8db61a3a352c6eb0d491aa637586a88d1b1bac34646a78dea1bca33cc6f50cf105ce37c81728d3f1be4357469b8df21a9a349c6f90d3519c637c86708cd31b4c37046478da61aca306c6e50d2510de378843688ab1bc434f44398df6183221bc6c708a90bb6364845482e719a40b940018c8e0002157c2ed055d0ece21b83b2876b10dc1da43b7886e0eda19bc439066d111e2198446888b10cc2224ccf85e6333a07ac43d01e932ae1798caa9903126c6404c838a96320a677c03918b10ab617682ac99db00bc1814c3188fe30c2614c41f185130ce0188c32868f11041a343f5887a0fd2166c2f305990b1e17982c6858b0bcc1624c1b80da306a1e3c43f078d0a3617a828c87fb10f41fe43f9887a0fe21fbc43d07ed0fee21e83fa98a70bd46294ceb805e005a009c031002533a60888ce78d7a1976375865c99cb0344079466b8dd619aa355c6c30d5519ce375867299c700ec0c74ce18a1614c266fc3a301dd337624c84910b6d0c1e241830699b713a4275846299b318ac114818e862f010c24d83168147028c04f800e99af28945a681351379335611a82370e21334e2e0841f0c012f661c38bd899a30e3c1c38bda8ccf11ec25f43e3832a1b1409f86810ccd0d7e08e85bb06be0f8a667c5c3058d32a66548acf14020e04568444b8866112a666c02b0609332e24884be9993141c2828462998f1af4374c6eb0dd1331614e8cc3852e1d0a5f0ca6b17c20e145f74cc18c2218642fe4cbd8a9632f265fcb5f14560e145b94cbd81b60dd24edc9db12f20e144eb477789be118a164c2f30591015601b8054852b1d2c14a8776997703441bb4cb9996232d265bc43f08760f5265ac037037932ce21e843f06e132c624c84950c5532be109821d130d32b606883749957170c1644ca99952281c1be8a0899530e2c1c28ae698db18ec6364ca7891e0c4a652c49103710b2e17982ca99470bcc2e182ca9943048c0b34c9f89be01d40f94c9d884a0d6a64dcc9b135a268c0fe89e0935b2ff40fc89ac9937267c4da820713813266289850f08c5325e00f8c9588e20bea649c5ad055532462fc83a10ad125564b0896907062552647cc8f071a0e044b24c8f92c20e1c4b44c8d88ba117c2e74c8b88b2116c2e74c278936309a073c0e7027d322623d849118f1321e28082f10466024410f4449886618dc22445b198f218e4315459f8b3e16c43154c8588c615642764c8381b60de213cc2ef04f1320613e8c2698ff01ac1974c7d824a04841974c7b887e13dc007811f031d19b637c866c8ccb1bd43324c798b7e02362de846281130224002808c98ef01ac1984c758b82107c3014c7380d60cca360c6c30d8131c601686f7001d0ab62dd811d055931be17985cb18db14143154c6b887a0bcc2e6862a98d300c41814c678a96036c124416b8a76118c2bc856a82d305a40ba816a98cb0a543b64c63824e003a630c5c30c55317e31d85fc98bb1a9c37c865898b717ec2794c5988ae0c4a62bc083028205340c746cf856e063a343c6870dca1b3a62ac153016e020a629c58702120a32348c6910de21a0a628c009000a313e05c8056989b11d4011838f05f5312e29485230c5531262cb85a30c55311e07d8571022a31162ca86ed8cbe1b0c3764c43875203ba373c2ef01f215cc13d85950ce21be437340f58b820fe2077c0f5000e03ba02fc05f041e0834472405f91aa085448a405d80be000c02e4c41897230fe2ce85af0c5530f624881d918770a0c61cc03f037930de37b80ec986b137c03a83308def0334065818e84570bdc1154607888214541a346058c0a183c30346d589ee063a365c60d0a421bdc37c86d48d471bc434846498c921a8a322c6450d9530ce1d383008d2f131c19443ad8d261b943504013890a004a00bc47f0605004e1d683048023006400b8013002230bc181898e8c97192c34b4c31874e0c12617c98f08fe2662616c6bf0cab1b6c32a4c2b833a02040b144f78206041c00744f389ee11642794101820a04040074c298b8204941fc4c27808606f2612c0cf049115be0288053001d15a62b7845b0ad1308e14d82910eed308660f899f04362c1260fc20f041a07dc4d64c1d930e2a6c1048a729837088c0f64c1995ee2a7410a899c982f086c10789c28ef70b443bd4c15819e304e2a08248982305dc0bf8166981f04840928332981b05e40c0816698130e241be8bb2980709f41524b8388be090c0df424f849e2e0c60149c5938a263412f89e29707302456582511715093e5c18267049e098c5574c05980a099c1318a9c9817185c30781230591302612a826b1541301e546825f1651300e6018b839706096c1388a9e97072aec12b8b82980b2a2c1388b4298072ac45c0825f1735300601d803f031d2ffe0178306803b00b40794015802a0074009801712e1007600a88e9003a234a00ac0150036008446a4bfd843a084c103899e97f7081c109821914e5) (q (ReplayFast.packedGroup 6 0x16a425c481985ea2104134882f1031210617a8841105f16a461147bf905e0c6c3df482b8f962124135882a90930bd417b8ca503b6371c424831b04d620ba424c26b0f7d1f2e17a82f7194a076443d82f505ee32940ec81db0f96371c18d887e907714ac25c483387320dd2410c45d09e9203e17982f505ee07bc6e181ec8f7b1c643de47fb806e06fa3e9c45d09d91f0e05c8d468f7b1ef4179880b0fa620ac43387c304ae228c6c8888a8fa7371c3e987fb10751f7e29f80d1073a0dd23e9c2f30fbe1f4c12b8251101e20cc1718820908f000c00580f0906717dc410cd9d10ed203e6e388b1063223323e9c80b1b8e1f4c3e747df9016371c12f886b0fa70c6443847bd8f7a202c3e187d30fbe20ea3e9cdc70ff6202c6e3825f063221aa3e1c82b04be219a3dec7bd0fa61f0a405c2f305ea0bdc400c247048a117c3eec00b037d1f3e17982f50f9d1f4e17982f50fa6228c6d488668fa7371c17982f506321f3e4358da911611f0e17982f5119a36a443847bd8f7a20ec464820f10b91ef63de88010f861f3c6c781d704a221ea3e1c7c30fba363c0eb825111091f0e17987d304a2080c4058c9f1092075c3e147d39b8e363c18c87d29017187c179862905ea0bdc405845d09c206fc00481ec90170bcc17b820f040607bc42248019b8e20ac3fdc319105d1ef66e3831d063e226238cc719090a120c17b82f508ae06fc17984590012116c005824d00061ef418047df84be21c23dec2f305ee07d43de881d10a6097c42347bd8f7a210441083a704c21fea3dec7bd040623423dec25f074e09d440047198e3231a418182ff00560e943de87bf04ea1f7a3f8c00706091cf622e83308e331c646e382f30c52062c17a82f718d233b418182ff000600140038397073e37240df845d08be1244199824d068e203c405817b0306058c45588a90fe20f7c39e480b86160c743d188bb07be230238cc2ff008a371c0c4818b02f618941cb83c719da012c05f87188fe31fc440581371155203e407883304ba21ba6e4c61f03060e5c1cf83f89b8f0bd417b8dc58936010c0df4dc388ba00240df4dc189a631ca6dfc009010936f619c8c349b770ee46dcc039062936de24282fe9b6b11341e94db389a613b2618c031186136c63d082970ee936be389822f0ecd36b617982f71b3536ae17982f71a0936a62a082469b4f11342174da58756056c0774da3801a03c26d0c53f1b3f11f42b54d9d85ea16b4152401d82b600726cdc06903d9366624783149b2f14e406483629b2b03440784ccd890a0e946664d9380560c0a6c8c5f705c5363e17a82f7006e06da1b7c45f06260dbc1e34d8d8c7e12dc29845458a9215126c5c44d06a536262428cec9b0f15742b28c989b0b184431085309b0715c407d83b69b0304bc2e683f89aff025c04c800e8cf719cc33d4b6396c60c6c5ad4d7d838e2a62362c6c51afa2adc0e18b3e9afb07440e58a8a8d8b24a44a181c5120d19de2258d7b0cee1b12638c06918e135ee14b80f91af315cc13d4d779aee086c10a8a989aef26fc10789989aeb35d44d9820f131535d610d8215151535ce4e9820d157135c65798b7b041a27ca2edc4e50bb5036608483c681ab036406a818e9adf12941904d6d86ce0f62577c21515dd35ae1a383509ad3059c650812103e5359e002800900b5359631a8cfd833233f26b1c0030012022a6b0c2f30246063a690c04b1a4134765c18d1c9abf080440f4d5d951a26d41008afa84f303fc13c4d5b829e1bda6accc87049d355e0348d5589aa07c268cc2df1a31354e0918caa8b7710940cf8ca081cf046c20380e6898716ec0f144c18982115c2614d1b862a0d1a616ca2502b226f2057c19b185a02ba0c9c19301c2012c68d81169aa312042b34d4f935a0d526a6c04b0229352e26e81f29a93097c49c4d478052015a6a2c6e500ad340e08f80e902c50ab611f82ac990f033c122466f86f20eba0f1c1e3190e19bc157469d82e202ba13cc57504f1196e00580ec827b196c09e46799a061a72337c6790cdd350e0168082935b029c4d64d418c9e1a2a69fc61f0c0534f601783069a771bdc0784d0b85e6342a69cc0290dca003a69bc02b060134d602083c1092e0c52699c1250832059a698c0cf01e134be22c84610ad51aa635486bc9a5b10741ed4d2b836609040074d29823e04842b74d27810231ea692c11f0242003a691c3c7072a0f6a690c0f90229347e0698d1d850e092237ac4a5009a1bd268dccf9015d34660918ca29a2f047c07481649a2b112c67381169a27184430c86029a230ea40784d0f81a20e6c0784d0d8afe18aa685c5c7059215162a2862a843f140c10f4d09981e0d1a683c03900ad341626a81ee8d1f1a3c35f4d038d520eda680c04b015d33fe0cd804b19fb112c673811499f700bc1804cf98cba194a616cc2d08951a7e04a83368cc71a7c3314cf7806e06ea67ac48305fd33ce32d810e99e304941fd46dd89360c5228fc6dd0a3d336609785cd07f5331604d822a995f026c62a4c8588fa12fa636c06b0115315e2e083fa8cb7199432d46dd88961b0636086dc8dc31b840574c558a1608aa4d6c51504551bee2488cb48df311fc17f46f5815e1b8429046f38c921a22378c6a70d751bae61680ae8dcf2d0457c820913651b960198035031d12ee23d84ba8dc3195c36f46db8126) (ReplayFast.packedGroup 6 0xe9c44e846906f60bec34286451196162c40b843b08820d4428c84a9034a20e242fc01f074e2272183c031060d205e21f844109120c5c45647ff907a0ea43fe820d0ffd03261ef80c88fef15043edc0cf04951f3e2fb89768f6f1edc42f87f68f6f224c3db883d0752205c21d843f07b216b4441810d0f9e1f6a449c7b7107a0ea440b843b087e0f642d68883021a00dc3ed47b78f6e227c0c6c6270c2a10ec2208353031a0d42306c39f07a50006000860d0d2d20f621d843f07a51ede46787b706f634423dbc7b7004a20f2439c5b707b11ede46787b704ea20f2428ccc70b291ede40b88730f6e224c46183df10a222da449c8cf19be05744498271107921ce467843f087a21ca3dbc8cf087e10f43db8873917a320c4398b9719211ede467847505f61a24334868308aa14d41b083650186205c45788c317721edc2ab858b121d2ee630a8623051e16dc487c3a3196d1ede4618817087610f448783a30f6d243e07d81990c6233a422348af919e11d417d86890a6a1a0c22a836106ca030c40b80c101f6191c457804500522ee40768133121d29c614e8c46915f1f6c23a82fb0d06115429a8365018603041b080fb0d12191c5dc8a710ba6205c21f84411b961044099831b01da22bc00183109b970664088865d0d7a112a538c66908ea10ec21f8a710aad2e5e1cd8b969a230e3c1c18d11102d32ce0af85fe864b131c1ef83248fe30e5c21e843f06e632cc22d87f09b9316b465b48eb887e1104475482188ae20826e3c48319d936761d08d9c9b870e7c17f485f90be20f26cec43b087a10a26c8c541049534465cb88bc9923098440b4c8785620b82630c031189f0e9c07848cb887610fc1ec485f841a217a428c43d088231fc61a89250fee214410488ca843f025410f4bb984d620f20c6c531031a05f42418d9319da02fa360c6c10a412ede188830f0006115c1814b97887e10f45564ae58a7e32ca556c0d106e52a9e21d843f14e3162c1ec48f1874623c2492c43d08822446269832c91e310ec21e85fb085123ae01c83108fe70c5c3f946dd80861b72474c63b18c120ce06a8832875b00ac0188007000a0bb41bd89250a6a23c447588e9018623bc139826d1212241c1cf83ad154d243e20984110ba633f21d6c91106ba0ac46c089010666243c1ef84cd06ca0eb419548eb924a09d4492802b006223bc0028031005623c410b820111e629c447548f191e22492195c06306552416100892291e3001c018802b11e223be477825f04c223a2477c8ef04ea2412478c461049223c4474826d04fa241a478c27504d609f4478496f88a60d92492c0050056245c01888ff04ba24ec1378951043608044b7892509aa29c2553c27d048929c615881f285db0bb417f4a4387be1e924bbc4d509e9233626a84f0893f134c19842fd89be0cca176c02f005600c4242848305fa11fc1768005000e127c1c3897713ea0e1c4ce8459040608644d789e303e60ac44664977800e127c1c38977183128de0e88a9c930711341a84977800e127c10d8387041a2dfa468c5b30c55192e1ed88b10c7e18aa24fc45b093e192a464c429024a10ba1fec12507f922c61ed85398af60f4a24fc539093d1a8612f8a368a73086c10a89f885db001c00188b10a721a84176864b930225c44c1845b04e2097c4bc897704060f744b942ed88b60bb424fca71141a097c51b82170402292c50a83dd8562092a176c46508ae086c5078535063a280c189831511520cd41d88a05098e1a5c34a864b0cd219241768361093e0f741ef85570f5228242e883cd08511a8647488ff08b6097c13588ef118223c229cc45b000e000c29c86a104ea245446a827312120984482824b0562082448046a188b6232446882750a6a030c4ea826108ae290c350860d08ae0c74552831311520cd4553869780c61a5a521c36307620c5418e8aa493ab098455648d184ea116c139826d0492092c13e8ab9156208241588a769193234446449c984fa06f2468c27504da092413e898a9193098413a89888a73116c0038539133a2324466c25d139123264ce82691182275245dc34b062514e622d80070a722bdc1348bb904ba23045cb453988b6001c29c891704ba24ec134824904fa251a29cc45b08ae001c001821b01860c7456e8313062a0ce419a83b115ca018c26383290d2a19241b18539155e0924125827d1576099456582b104122a1a458c45b000e22ec4648af5000e097413488b1172a09f45db48c9800e116c13a826104da2aac55b88c184fa092245dca6f1416097c13588bb146a09f452148bb84be092451a48b184ba09245ca48ab8b0e0362454c45908ae0ce41898009066116ee16f85ba914700b40798899801a022a445c6f305f522161798d9090ff0034043487b8b5a3242438c5f710e10326064853906c921de240856c90e3120426984f48ad316b42b4486f8b6a12e2435ccdf0bf9219e34482fa90bb00240434853800e2126006808490771bcc1b1482b85e60b8a40cc47b1075202e17982f5190d1f3e0138c4e8f97009c05c8d0686570f7c19547c7845e1d923dfc0371a8d1ef629f83748e331c643de87cb1056206417a82f7194a076c6e387bf05ea0bdc65281db1b8e094440587cf06361f1a420c1590115206640c882b05ea0bdc24881bf0016000c68888a2903320ac40c87ca905f))) (q (q (ReplayFast.packedGroup 6 0xb44244de583ba29726f1c0f919f937860018dd49bbf16b42434ddd83b229726edc44d0bf937661cf8cfa9baf0cfc02183129bab019c0a3808a882300bc2084dd38a2a0d526e8caf31b1e2452519c0051465373e56a891506362b6c19f8043194d373618d8ab48d1f1a3c2254dcb856e07ca6c7c31d15b5214631a88509afb18a43138249048e0acc069818e9aef0c2c1db4d718c52189c0ac8c369a233444699c187017d2f5618e831f17a9348621085fc8823186c30981a7044a1b1c2fe815f05c2022c006806708211b1e112861b0c4e184c31082e305d6048c0a98d210d8d21260ac884901d9348649282cc9a3b057c0444d1581aa0de2428c8510895344622c84570c5225bc05f87d10136145a677c5ad07b5331e2b98594997300e46534c91846a1d22636c5151305311e272878e985308dc3a246af8d7e1abc28e4a5d8b6a1302521c459148629725ffc0b912112ee614d87a094bb116452e4b9784621d9a5c7c31915a92b9611285169487084c0fe88b9148629e252ecac9117207e45428a4380d208940f84a3580d2021a519c00900ad25be0ba8181017d2496069824891d302e4467c027010d230e0ce8160917b00e418948b99172084c108899a9173263410a8ac8916f0cfc67748ad88b2115c45647258e9a0b7439248b5813622be0ce80be915b08940dd88a7801207c2450c22503dd20ce22d845704fa2724005824c87c30f84419489f833234521d9c46f07651ed601187b4913b00fc68e489b9aee35c22edc62f0bb5224e0cb8d20911f363c65c47d781ae1f5a446c2f311d1220e00f82fa81b3161c06c4881833e34ca43ec43d185121b610581f7162921a6171885f85d6048c1664859805e31b242bc6c50382073c48940f38dee03ca41ec02901e1208e245848d0c55107620e8822906301a4032822a90470d9c1fcc12507f1205e310861b0a9a3322408c04106210dbe0bf817702c5040e005810306dd200e24983128fff00f40c741d3808a1b140e6c1cd03a635f23f9c19d0132063a3f8c389071e29a23f0c7e104be097452e47e1946609d45c747d98fb22e5413a8a348fb3097c12e8a6e8faf06140c187d58a8a092a3e8c441013a063a3e6c49b18f103661cc80d88f93038407287328f8b143423143ed80e60fb419947bb80d207ca3d7c6130c3617f239fc195027d1aae13a826110451a460ac80691a85175e2a088c08b1710ec21f849d0d22175c2c586ab11421204416826f111a17dc134825d10fa21a42d685410acd1aae2c585d7105a083c42b46918d22031a345c2b10519162e18c858a86570f7c4b7832a8b17162c07e45d7874a20f207ec43f088203f22c5c83d0bae162c3dd86ab093a0c7c3d783a704ea031a2ebc49d0f8a030406385d70752133439f868a8f8b09a43d6868a8f5f10fc22088828e7f00b413182510f5e1cfc0ac80cf01e51f062428bfe8f7723ac41887bb0172175c10688588f7710ec22083528f7305646a147b5870a0bea3d7c85f111d1cfe21f84410e7d1a1601586848f5b16b446547a382b610aa39fc31710d91aae21f8441062e1f52348c3a907a51a2e21f8441062e22022ebc43f08821fca2e9c1d71969163e230845b09e9163603481f0899b16b4266455786fa290a266c43b087e0ea41e844cb874a34f2254c15b091310ec21e8453874610aa21cc15d01dd10c61d4883c8823092416643e187322b921d9c5d50aad030606089250c4e185421d84410a620d42193c0cf01d9030606080c7074620f20c6c4d503e503f618b8830818f031c0c6880906321eda063c441087e0c9a060c7b70ffe030440a8811018e206c40a880900f205f40c2816301fa0ecc40d881510120e2421e835d075e1e921d9c43f087a204c64183239006097c3fe40fd88220e24234801f05f61a2433486830f7210fc218843d07be0f844098c83100614dc07e858d0b1e10dc265832308721aac22983190765114e21d843f08821ed4202873e882310fc2208489064f0c5c40640fd8a6e155c2e885d705d6201a063c43f087a11043f8881307be031c40687ad06161e8a063c43f08822eda060c0c1074e20f2060c4a90ffe1edc5cb87d108d6007c06080c7116a22e41be853505f61a0c21b843f0882122419340c78f6e11ac07e831f018d03f600f837d06561a4417d40c7972e031a060c7ff0fa21edc5cb80c1063e031e06387d881831ffc3e887b7018203f418f87d6864f0c5c45340fd8ffe03043e887b711d60c6445340c78c2a10ec21f8623018d03063ff87d10f6e185421d843f0c46030418f87e1018f0f6440b85b68183114c3ff84a90fa20df400f87b708d60bec341845507be0d941b080fd01821a8c03183270192133434486470cd21a2c32784c5018e174c55385570bae0c7c3e487cd0f8a1044158800503e5174e031843b087a011401484110b2235943d744118aae174c076813300fa10441068093015d031e22987ff09521f441be801f0f6e11ac17d868308aa0f7c1b280c706c203f406086a300c60c9c34486470cd21a2c32784310f8200a455385570ba603b4099807d0822024c0cd844b0d721eec0b947c18ffe1f443db831f0f81220e18b889a8fa31edc30a8623119616dc42f889b063a205c3e8485f887e110418b481780521a160eb8645806e016a2c5c43f08820c5c45944a98ffe20f43db88c710be) (ReplayFast.packedGroup 6 0x116422b834b0a2e11ec240851d0c2618840eb85b68a3b138c0d38c230a3a12843c6451d8a3a18cc3c6451d89f2147436b86e90eda331c3c644118f1201e4022808308f612043098621082216dc14f828f1bd618dc1188de30eb510462718deb082101e603c878a8cef0fec1fa812906e901e603c8c2884ef18d433b407984ee145403c83548cef066433b42298c6e112a09ec7d9141501e613b808308f606a428a88030902184c36381df0452069c112828f0906116c314861b0c4e13cc42b80791bd606841e783cd089a18043b48d7d0eda04f4040807f001e0354378870919521f6418e81168e131e4418587928de31f84501413d859e1f2417082cd023203e43978191027a0442363c08308f6077c648827684f709ec32c46af882e0fea342c44d0c0119ce0d385db854a077a21ac4a1086909de3b287c704ee115c04184590a2e11ec0ef834b0906138c19f878b051e13e411884110ec60a7c31b81990d5e19cc2a7c31f063a2b32208c2311c3a176c3b14277810611ec0ef845908ae145c1a584e30f160a3c27c82310ec606643578e1d053e09da0b6c02505f5020e208816d010607dc10788ad03ae0764112854e882322b40b6841103ba1c2422c8083041a083c10580b913c2307c0f782b1138e22dc242825f13e91046041820d03ee083c22c84570822153c2c68dd717cd153e22b892316460c742a7441188b2115c28b8083041a07dc107847f08b210442c688e513d20cfc709441192462c7418d833f164105b6208808303ee083c38488ad0d0a05b4384845908ae145c1a5879e8d0b1c2404181f7041e22b4342816d9c3e077c23f822502d91a1622186130e12020c10681f7041e082c45684570c421b1c02886f1037e02e44f08c1f0d0a04241ec83d30ac616da378c20d03ee083c23e84b50de22e5c4e946f188b21634586826b16491b1e22c845703be11fc0b6858d11ca27a46eb8e1282db115c0b6454f9bae2c82208c083115a1c2411886f10a9e389425a81f7041e082c22d86c7044a157c60f8b170822121a67ec6f702151da60168d708a9f1bc42a782310e1222b46488e248ec30af40c746f18a9e0a3c04188ad0de20a7c3b082768ce7227c67e80f901f61dc407283cb0edd09de0cc863704621d6c07c844b0d7a1974339811104ba09da378c6f101051d8628a844306a11bc6221820f0bb637ac70e45db833213e4357454f8462020c1058709115a116c22c84570c26188471084b50b6e153c2b1855f0d8e145c71182310ed218bc0cc85db0de2112a363c1f7041e082c11281a7183e1b1c58b45db8ec21da420485da9c4308c404181f7041e1c244568e211c4a08940d38c231619389622c84570a2e388e1a587629c43083c27c81990d5e12740ef8e1d1c3f089405c8c1e9c3b08c425087668d5f18dc357844a9c37035c0c74d6d9ada0f6a70cc12f024e0dda70bc29f037d1bb608a86ed0b25385646b89a7063a26aa21cc3a30871384e18d89ec886b18cc21a4e118016015a45bc8b71c1f27cc4f4831913d92f9e4f988e5063a27b24b5c96b17c60c6c5f34e098c36184c6ffc2df0c0537f601381a900ad377e0af87ae9923069c152427b8ce209ea5dcc0d71921215e42b80be948703541bb48ff861612845f348ef8b6a377a456c083034a1d56614875482db375c4918b1d06362c8208bc8ef11fe097449d4113822e05b4089413f82de04fa439c3cf01dd1a2e70080430a2a200a342c45908ae188401b822511421a2c0df40839772020c5218685115a1c2402881db10e537de1d883d890e7374422c84570c26188411288a10a2e06fc1588c53062a2e3c1a5848510e537ce1ed83d9072a0f1a6d8cdb10472373c149870a81072ee405c8a4301062ee2387c2390e1d373e11c87129a2307f453b4c2f824e15ba456cc2f115a3742617cbb901721c125dcc6851772115c68881df093a11fc02f8dd71c120c6c6178dce9a231c1468881a11bd61d925dcc68508b2115c6fb81df08fe375c5dc858d1be52ee622b8dd708fe08946f94b9797720a6c5cb47c78f8e37e611c870c9bef37fc23f8457115a375c6f9cdf71bfa0c6c7074de595e6245418f8ad49ba337cc6fc46859ba237943424c2f842a30ba342cdd103ae1a1256ec39f06012a9613089f694072b745018261154937f66fe8ad49c1f29f40fe8ada9a8b01ac04342ef9c162b52041ca33004e020c51986290c4e009c1778d449c1b00d41e34b8f9c12226c18c8b8f1c1708544c746858d0a0aaa704c99119ab085456d46859ba216b434284868e0b1c1466a82390e013816118875c9bfb07f453d4dd19bba37423b2c765046208dc3a04dd19c0a115c6eb84591bfa37442c682151136017c703c31d1321381622b8dd7044a37ea701c12f05991d963b287489c03010c0dd4dff88ae22b46fe4dd39416146c5064c458ae6311444947098e12374c3e34dfd9bae37ee6fb8dd103fa2a0c18e8a7c8e1308e41188dd30e1137e654281fb133537de48a8df583fa24026f9c21503fa26126f8c8ef122d348630d86131a41257e4af896d0632256a6f7c12f024a0ba26f6c04107820c52648c2b304951f1e3e387108ecb08b43b247059922335438247f194aa1fc45374deb8a2a0d4242bc1a106a1074e0e988569bd318d46f3c199089537365598dcd120d2e3e5798b8f15b5020e0a380829093)) (q (ReplayFast.packedGroup 6 0x7244814e219c4232fa711ca21144a28742ab8a229c430e1c1c78b569133001c44c4e1f926e2d8e481820312312d56245847b097924be1e383d2925b2d5449a892f063224b25aacb63063a0c7c5aa4e1d894e12943d94b2391ae080c46a490584022c8a472c8e5120a245270dc2250d49384e4c7831b132135c62a58d709c1f2cd459b831b12512c165ae8b65063624da178c2f107a52bee5828afa96f72a64581820316f52fee57e8203151d2bfe548820315fd2c165fd8b0503fe2a6a6fdc20517fa2c1257dcafb16a2080c54646c18c6e1b023f0c3db0fc20f626fcc9e1162e08045644a5385ae1de2521c0d506e51ab611484a10d81148625085208c4f18a43138a428cfb298c1c18a52855f0abc33e86ac8e7f046c202873e9be30f1c1ec4ccf937e16444e146858c36184c34246d38da6288a4f5c31b13d5147e31b851e9407333c5018caa9bc70fec1bc436b86d615ba196c4d706760cb26edc41b0bf9375e36488aa9ba7108430042d585a60b5439c4ce38f1e0b543bc49d38506077a3b1c4210ec6274c66446fd892a338a0c8c1910df91b5e0cd86d6970328ec5c0825d1561331e663800e99c718a43138be719c606fa6e8c1df1b7f009c3b44d7d90a619926b9c153034535c606d8376882f105c2fe4947928e0c6c5d34d33804e015a691c0031b7d274e30d861313a534860b383a302c133c618c86f099d30ebc1ed4ce7890213b2663c6290c4e034c70d4c2f825630ba614c1d705191a3e08483d886431a3c1904c1f81ae15ba5fcc10905492fd6202878697e3300c2ec49d58ad617f23cfc9d5141918d631a879e97cf00fc4fb4be388fe26825d4c00d04952e5e249830e971f05dc6994aab88ae2aaa592c29b0f191cde0c881990e6d25064a08ba106362ea2590c2770ed92b36314861b0c4e184c41189a11557116428b4a6d813a0d424fbc495037d248e0338065031d1b3e31486270a360e4c36747d980060014054403d807a0c4a225c06708951b1e3ec89148d4b13640f845939bf607dc1078b2316420c74491455180e2063a1aec141011508b626b8c768207040c352878a8207154411687450d8e0d3c29386c7020601e41ec859303be0a94141835c8b271414283850900a2075c2c981be86bb141c03c86211bae0f641ae8cc88dab0e841ca88168d8f040c117c75d045e1c32353c9f703fa2832352c2310aa3040c3ae451b89b207ba081c50b0f16142c03c85510d4a1f14353878d00f2142c2a88df90d4a1f144d081a10136144c28a861b0c26188464c851b084a180c3d783d70a7e040c36a883d117a02e41b783c68a37145428580790f8a30a404d86c70f0629b428d872f01c62b32536c72f01c6128453648ff80f21f122a8caab0a1601e422387890aa21e3c28589a109ca1e34289851507920c3c3c088ff0f0915463c7878d00f22aac3c4850b088e13944d082ff0f06154464c84a117f22f8c29f844d17e20df45fa4ad9971e08347074981841e08344c04acd94da083c6e9435d86ba0f1a555c4430d4928560fe8a788eb735d46b946bb841e07dc50a45938c4206b462981091006164c1e344458926375a0b7c48b097903fe20580e3032e012c222875b0d7605bc07f4a878c36184c2928dda9483117c2308516940704ac0f846c783421b1c016805310ad1b563148627017e02040a3807f0da9274e2ae85fc8ccb00b40764447899e13ba09fc4d90b1904460c884470d7a1aec32e8665027e04424e3c44d1481268624584b88f8b133c27847918a221f123adc40b01c61114374cce7021d1b1e314862701e51a9e6c38d208d4b142c6f5469f8a2a142c1ac45938a96118a225c149011504f609e81168867009c02d439195b20c6c569435d86d20f6a178c36d0855088603c84f082e7184c30d8dda812b02a40c740798eb601e4284861b0c260884275834f07220d742b285fd0f120ffc0cc8445033210cc213841b0d721a4c17884f90c421e043c3872f012a1a7c08d8309061605cc3c280f70796348a1aec0790eb60d3c3c48079044213ac30d86130eb60d74259834f089617f41ff81990c421e0c1ed85b7051e0a7c07286c701f21db2225c55f07b5102616f85fe872701b40f8435d86ba0e463c88078844308843c740ff8cca1cfa041c09501fe020a110c0790eb60d3c110435d845a1d12110c2210f1201e42848791033218c427c8781012a112c35e86b90d4a1a4c19b830906161e141e58783081203942aa839307220a441ae88ab0ed908863c481990c6201e4284850b09f21d743c687810896025435e86b90d761ba433686a705b60a6c2c981fd0441164e2a9859281070c2c2ba8082916f1d2c1168766915b08b43ae436787b20d9c1ed47e1872e0f1a1b3c36711551f660fb89228f27307c6e847918a161d723b4c03700ad1d8e2b28d208eb71d6c3864393833218c422586bd0d4a03942048555113e0c6c1c9475b80f2142c117875c8e83107c6784709856207ba383c50906a51b5e31a844a8d8f33a422246098c121b1c11687068d8f1c04304c235045e1d022ecc4110de20c7408b43e387c6111a0e8ca8703f6267209ec1d1038604f2208c7d9027b04f42088af4822f045c6f845938bb218242c946798cf2262c0fb89a08cf308340fd8a768a3b07ec4c7441184c209d455540838cf20cda03cc78b185237e420880790106) (ReplayFast.packedGroup 6 0x17401c84190dba309c08489d111d6126c345849700b600a401583b906420f2c1218c2118a6364431a81cf0382282c1368af48d7b18e435e8a00848726b417b81e7048610b60c787610586234442d424386960674121885b0b5a16cc3158c6b0b8610b43cb87b1995207143f8424384860afc231862b0c72169427984868c6b24d43cb43218f66243402e834b0f62243402e834b0c6a0114184819906413a9619c849e9d47399c1bb4ea187720eba24bc4970b0e36e2202c5e510410f8e0ca840507c50c8625383209d3f18e42db856107a53a7624b857b1b7138ee1f783ae9227142471d42ad92260ab274dc4cf09a218aa04ac92301291f4e22b87d29bf7326423184d504551d8614387609adf133c26a8cc483d307a42878cc499370a443ba4c5d8a7e0dda5fec5590abe118a1dac0fb022a31741da4b8b8b0e0a9a521c4dd05910bb617683008d1b13543dd42298d1a08a235ecc010abe16c2346c6bd0d1a35ba35ac63b19c119fe1678c9b0d6a37ea33dc2cf0cf6082c45c467b8cfe2a6c10b89c087db2cc412e8a2a855b2ff456b42798b960b3211fc23f055a19ec13c43e581aa0f941ca8a4317160ef423083ed031d3a6619c890c9d2f0bf44d6832e9d2b01bc19e832e994b06f4652803b045522a645483390606000c002873d06253a4e23f8dc297170f941bb4a2f84be09c413a8a2e947328e412e826f171528e652682571471375e6eb8c528e5b1164230856c85ab0b543964e918712220a686c43f1a193a3e22f845b097d09362a2824c9d1b0dec0778e349d1712042784e8998a6069c1554e87800a3982742c19d02c928fe1308a9c8aa307b40368550926b24d451f4d719ae222aa741c4d30665389e148876c9c0312bc25a846299fb33f40c74d418c320f1a642cd4100f92ff64898b8d04ba295a58ec46b1c4d231e22b8314918b117422c84b891230bdc321850b0c55216e2be828c909f34940b04841999214c241ccbfd163a2b5410089e8902b003400280ec8feb16a464245038dee20f2041c50301051f3e7008975027226d2331c839118a1fd4331848110b6082c3e788908cc7198c3fac84f03ee216a331c8c704ea198c40a885b041a1fd4034802d10812316462820f10b5198e448820b10b510664e880a71219101e092819f083205921afc9cf024632840b2802d1a61039e20380e70cc60d7a740c5630ab6118a73fc2f70a2618aa096c48f061d04a609681289ce3009c7384e7d88fa12e273dc12f0b9a0b22094c129001d311614b8c448b8b17142e48462860b00c41824e7980e60cca73bc48d0afe118a683c02b1a0d39d622e84f09ce7056c66f4e7180d6003a354c3a7060d0ede11486a9076d30062ac855f0f212c6e17a857d0c5529c60cb804914e10bf603a82fc96330d34486c043121928c625884ab08c528062bd85b683a3074410681f7135d21fe003887e923b30040df4913940209d412f8a309217371c61981628a9f2c6458d831d12390e46485854f0721243624d83129217244c4858319121939be15c8d4a940328041308aa29cdb117422c84be9cd715141234e69801206f272fcc351cbe0cc2733c5470a8618aa732c57f0c56151c1e34acf86fe2b3a731c38315cd398624183029cbf027c1154e5d892206f229ec53d0a7618aa72dc1d700b939660ec8cca8b2b170c16645798a42182c2ca45778af215dc2314e578c7e336c2bb85590b6d35360cb8d4c954b18e42fe498992e209844c44a75954a29d272ac19d118617ec0b146f58a02024437a4b97861e2e5c729c4970c552ebe41184b893ab116423089d4928f251c5d74cd186fa0e245f949d58b7e2752537c037001d1fc65378cd10fe1148631985209ca3124425c470f8e1e1e5a537ca6f17c9373e6e787a09c6b38d45ac8b79071e2892727c38b16ad39365ac8b6d070a2892725c0310601392626884ee9c8f109c3024e458c36183c2984e438c36183c71f85308d5b18cc3564e41896212ac63c4e3f895a12cc63c458b8b161eda715c48f0979122e245882e9c0304dc09d8a1a89db120c2764b03937e0804581489d81a6227260ec79318392b9626c8ae49aa714947154191832e064231ac6330c691abe2e086ae9143136445047418b821d024e8c49b1c01273e16f8d52939b27444e78319139938c659f8b3506322cda706c0391c191b0636082288d171254345483b8a6a030c41d4e259c3a1d3a6fcc33f10052d562918b54853b389414e878c8dd306643744c21800e002c02d421d843a37e260ecc1d1c62308410089c09c7b00ac56e4bfd97fa086c1048a7a97fb2694101898e843b2ff410e490595e624144f9421d843a263410189a2843b086c10e4e3b8072200a71cc47b09e138de2418d929c4300dc5d94a6f97e60e145374cbf87060e3c50346d39c421b4c65f4e359c6a28ac1c48a1c9c6b0e341c58b5e9c67026c05f41b9892a06e2572c49515c9330e6618756846f08dc3c54e31983a080c610421d8412087453c4b239646082410d89009c5f124c19f851691c72cfc59a831f1251237e46f831911c52fa618f831b17d1235e0ff88d692cb0e241be89649c5b08144804e2b89061f12714cae714120e1c5784e2788ea2bd2712c29b0ead28fe51e8a45070628fa5d9c49503751b6636c847708f22d7a49ac935071e0e145d94935974e0e1c5cf41c9926a)))) (q (q (ReplayFast.packedGroup 6 0x396200ec01d02fa198c21c823f064605f43318401018e030446585b50f6e0c64416839f05d903060be8663087610fc3068323061603043db8319018f10fc22080fd062e08fc40682751165030611f88a504ea202200ec01d02fa198c1d0801d1b920c8a00ec4311086225c13780c710ea206c067832302fa198c1d1801d121e1fe42da80c088630c8c0be8663087610fc21e882904ea201c218882904ea201c0be8663018239cc3f7443d82fa198c13882730ffa10f406084a90fc510f613882730ffa0c8c0be8663087610fc218c5b507460f521d5c46b0f690c8e229823f11120c8c43c827110490c8e2298431110e0eac425832304121faa191c453104a031c431823f111209d440280cf02fa0c8c331443188a605f4331823f1112209413a88f110090eae229823f1112209413a8805018e218c158817d0cc6057417043238746007211ec00d03e5031e11e825904ae114c12d8843104a05f433180c70b560e8465b40c782fa198c21d843d018e03041d587a30fc508f6229843104c208f443c87ad112d08f6218823d08a60984444817d0cc617e46ce423d8862037c11e817d0646198a218c23d08a605f4331843109122014191c87b06451336001865a886313342188828899b201c22984cd10f1114e0be8663087610f411f861d0b16210c133882902ba114a2c5c23f0c3a09ac1318897091305f4331815d091108fe0be86630b160e8411f461d8c3a210c13687fc8c3b09a4135881a86571a8c22a832a8c2b00a407644318862225c12b88748863097c1388864880310f421f832319061aac409430b887610fc2da83d8847f16a465b41858b6a0aaa0bec43b0f1205f421e8bf50e5d05f60be843d0eb105f60be8ec1164a0a3c311843d08020a642b08b230e8905f621e875907fe187430a817d030a08fc300843102c908fe5538ec107fe187430a843f0c4610f422082cf05be20dc3c287870f1a1de42b085fd12220c2c3a28b23053e08fc3b6430b887a1e1c21d843f0882069441a83df009e0c2a41bc43d08031e1c200878288071c84201871a8eb31e1c201878e8ea31d6420187508d5722fc13a883686471aac191881a8d571aac43a825d10853b0e230845b09e13b0621d844106a13afe24184f090bb000c42e4e3b86ee14fc2de860098b30c0417f800318b133fe1f58e3a8f3f18c467f46a18f3e09d43504ebd81860e141b146f9872e1be2516c27514593aee4c389b104be270a75ccb431516097c5934d49920635244934eb79456285c12f89f88adb11f42b647ff80821ffa75acd3902c53ace692816289bf01d426f81f09d0b048c16f8e849d63370419984db0c053abe56582611541394e052800e9b43358c05f439d873a36821aec06706b9375e4868dd69833188430985b68dc3118c34084b88a43065c02586e10a4127d624881db097926be2498e52931327d460c497392e609d44d743b593122672185c7890f0a1e040cc830b0769151e2a383e706f13ab6112879293d3083410789e893eb083410789f4947f28fc5444eab81ea0b92754c2a9052a19e2445c183111503261be80c8885b0b3c2164ddb8b82376a245c47d09153a9e11286ce9d2311d47484b1d88f22c721d2c3a51b6d224621d88909c5701a473746cf89b21b3a1f0c53f07c111c623884e6898704742614d77933e07fc4c34d4b8b2a0b82678c3cf0555285650a8ac8970f26340fd8a78934707dc10689a28d372f24562825f170d1a4e1df83148847067c2118162866f0c2c349869b066e182c6bb4cd787721b72628c2c9058a13742c647c38b32169431540338f8602e4628803500661b0a65cc5250a5a14f2654c02b00b131166038b52977b171c2e58a308f9f1f3c66b494d8212161c6f94949929a252418e8bbc929b0c6c18c894c973b0c745ce4bab855a33c420849438c7e338249fc93f0632250a4b3c31b063e2eaa4b1c52b1259255e4ab896306fa259a591c63f096e16da58fca0107a5239659188e4955f186c3004a87863e2c7a538c6190c0125a631989688e7f038439f4a39884e0eba505c319143919e633c8a0a945f2be454582031681282e57c8a8b040226ca4b4c4a1188923ae2e1860091af02741a3488b830a18aa064c02508f2222c06448d18a5613c23f8c6190bfd0f8e5178a38823718dc08d80e107c51ece46d88d711a9128e31984a314e113fe27f851e8f6327c44b480ad16f11e5e0bf817702c91e5605386068df718e454385308d7b115c22f84ab108118d611a870c8833106411541c183822c6402e41c18e0a27440e08e2b0982123c6dc8cb90df63a7405389ad0a2a359c22c81f311d60bdc08480bd0fa21d84161859f0519125e5258ac904ea2f3a216c32104e228e2190c321141e096c4fd432184b209cc55741c183821d12121c5ef0bc618aa114c4811bf5070602e8c211ace309c20c89d103821b74629890d135a0bdc47580bd0ec2092c0e7c46103e507060e082ab0dba243402e80390696016c01580291842011418483cb039e02f436e83b9121a0d2c6138109092e27444d6868b0936106417b88eb031e10b411487b10b5a364462942298796232431c85b10d7a18ac2f188ee839f1e540cc8228838323ac4e88419121a126c3458c27092e1b74084805d0072016c014802b07720c841e582431ace26b417b81c10b66352c31541c1921a) (q (ReplayFast.packedGroup 6 0x1fb452b8dad1aae04fc2c6894f08ba116426e8a6b19d62efc218834d121a0c6c5e24a6b8b22295c2c6845903d6083c3f68d57129e2f2c533c31f19da2efa52bc20d041e16440f589e1059207ac10687ed041e27842c88d55000a39844eb88db063e277a3f6c8f101720834107859103d627846aa84d5000a002403881ef0fda016c52b88cf8a46233a52bc20f03d608344f085910fda294623d88cc8fdb083c0f5820d13c207ac47885911aaa001403689df00e21fb405e8e61031e275c18c89d9147f126c6f649f38382276418c8e6113ad23c62c881eb11e218240ef89f3059222e403481ed0b1a24243e38ceb0a5e2af421c831b135e2afa4f9c2c9041e08344f0894f00d207b42c682c90f8e33ac2978bbf08720c6c5e289af877e1b72164c4911aaa135423d800900e207bc2318b830b8e0b22478c59112da23c42c8884d117123c62c888f112db009c51a48f183d61644107820d13c221365198d54903b09b4565459183d6164440e8a7903fa07ec564898d1b8e2af442681df121214ac248847b104e201418d89af157d2136426881d03d629e40fd80b91319213640e81eb14f207f45648591109a23c40ef484d903a07ac53c81fb1b7e263240ec1eb03ee083c4d18b17103a371c587896d123614ac248847b109a201418d8b11135f1114218496d92da07ac05c89a292db207410781eb03ee2c5c478c52b0f8d20760f589a30b22077c01b80b90f4334cc4d1459183d61d942c88a7903fa2b2429581eb03f626340fe8ac90c122b1c6e38abd063e2ffa2c8c76503d607dc1078b170a56083c0f581f7162e268c3048b151b8e2c3c120c31f0172246a0f5c20b03f2084c10881eb150a261412087a10b22207425b891c903b207448e847b095e13c426784d1086116460fc820b03d6084c5428591116f14ac23d8e7509711e860fc820b03d6084c54287650a561646120821103f2082c0f5898504262a1454180b91202371c18f8a7a887711ac0df42418f8e07e410581eb04262a14295860903f2082c0f582111ba22612118c6e5010d07ae0f58d551b561354004807103de1644118824108761e8425b81df017a13d44108681090215f4591443b8c7e170c2758577039a10ec2838e568f4313d422b81ba84831644118834d03d613540f78d5500e2082c1088d571b5623c40818241119e266448689910f4214b427a859f0b8611ac66d47a189061d9e18c898e8483040c108820b116e090427a863b0c56167c24c8cda846307ac26a81ef1aaa002411884f30b8618e4278845700f2198c0df423183d6355c26a821111e2082c118824109e108c63b382310f4116460f584d503de35540388dab0c121f1c4b681030b2218ec2e184eb0b3e266e235846292db12dc51981de8b2318243e381eb09aa07bc6aa80711aae0844478820b020636bc46789990b222674491c48109e9233e256847b0a52167c231424188f612044cc8591133907ae33d806903da163422e88f10416084c0f58241005a248a120c67b0482026401f80bb0c1a022a120c00f037e049c1208c5083d719ec03488cf0cf601a40f6858d08ba084c105883f11e224544b6810d141a350c016814118a220940f5868092db19ec0348213041620fc0bb81790952248e1328a0c923b02e40ef48f191e2082c0fc8213042229dc55c8d571315243e067800e91e32ac40fb820f041a2c245cc8d5713950fb61f68a3e88e711cc4cd8467133111ce236847313e5232e63c85fc917f09a41368a9c83d709040f5800e91672a7460b8b7e914b265c5778a96912f1794325488f8b8a0fd2446c071183d2226069810a87db09d41f6488795fe2d9243dca971602080c5bb48798eb635d45a0487581a6063a432c5450491218e138825717210fc61f8888a87f717141fd485f85e62ef40e6484b84de09c451548438c560baa095c12b18c520de32d8d62906b18fc25b8ce0905b217c1634829833a1832406c3e31d5e27fa0e2c4831bf5070e40681c3038a25b20b6c47902d9209601f803b031d036e06d854b1181208e29a8ebc8d170af40c744198d1610644e8481b8052100233ec67d1036299c1c48a5090370df41bf8a568cfb19f4535481380e2063a406ca9d16fa072c49c4809817616c2403c18f1a4a1002402c47b191239223ffc52f0399007600e87fe8ffb00744d747f9803a3ad2370c01d0dc100ce00e80328fe7007465c47c3803a1f0a3f7c01d1cd5025600e80948fd7007474d47e3803a3a8a121c01d04851d8600e87608fab007467e47b7803a34ea3dac01d187d154600e8550849b007412643e5803a0f923d6c01d1cfd140e00e85028f4700747324759803a1f5237bc01d175d1b9600e89228d870074733453d803a14f2355c01d172d1a0600e891c8cc7007458d40f3803a03ca32dc01d0fe5192e00e88228c5700744464623803a192a2a2c01d0a89187600e8d5a8c1b00746b045b1803a31c206ac01d01a916ae00e8d388b3f0074685458b803a1b92254c01d0d85122600e868088d700746584453803a223a220c01d0b3d10fe00e85b0887b0074624443b803a312a21cc01d18dd10c600e8c408803007461b43dd803a1bda0e6c01d0c55063e00e818e83930a3c0e681d303910c8e00e8e671a290c2e00e8141186d08fe00e87ff062505f62a083dc81fb117c22d84bc818f117c2b540c18b6a) (ReplayFast.packedGroup 6 0x24221d5c1f9158e26140f58225044622e426a82f70086126c36e83b10756295c55e848310da071463c84f10a5a34321d5c1f91172082c0fc88b9130a135424b84630a66351c6dd89ff15860eac3798ebc892f07e445c848109062b2c55e8d471b7627fc5618cbf10763132120c47b11a1082e71b8abc80ab009c0ed805483f30904107820b03ee07e458b81eb041a278411182f70176125c254c02d0951125e525849704d209745cc8b8904fa15041238249057a21d2254c80906ba2092120c20f041607e410689e103ee2c5c0f5822305ee022443f8241007f01a4254814d007e16c2120ca4b092e09a412e8b990bae2e22110c10b031d07e6120852b0442371c0f582f703f21354120822111e6088c105806911d2236c5e0894917762c6424d8ded095225e2479c481133613d246dc1f903d6088c105822100d223a412082f7129223c458c849b11b61fcc11448f197860c7c4a548db946a00b4479486f973609d451d422183d6090428581f909aa083410582f7044211ec294849108c614f44ed43e39ace07ca110c24103f21354106820b13be0f8c58c89d9044213ac18e831911b6364c4eb422189ea120443789cb044209f44e243e3841608344ef81eb0482142c0fc84d505ee23c431d899b07c606ac66d89db8a8a27121f1c24109d618ec0f5850b041a082c17b83e311b60c744ec86dd09361f346868cda9347033c432499b89d618ec3f985dd133523c6105820d13be07e40f584d510da275c47881a7044213d2437c4f5090221ba478c20d04160f8c478486d890613d21f1c20d041600dc0e08ca913b20c644eb424183f213540f5824108f60be641f84ee848309040fc868d03d60be404d84d505ee02e427980bb09e2115c240886d0352077c40483e292f309d452349519bda1a2a479c8f3063e2f3413a8a4891e723cc13a895087c73b0c1f1486d90da05fc61c8287195509060fc84d51c72090241fc2f7044a124441f4241841608344ef81eb03f2135412081a7044213c2437c26b13c509060fc84d5041a082c43788db063e0902437c20b041a07044ec83191c6e275a1f1c3e3057a063c06988c090db01a40f582f70c1a063c04582bd005a0f8a41fc4b9100b15dc21f42f985f207e434681eb0e0a069c279808910fe273c3d0cec304910be60fc820d041607ac17b822505f2277c23d8805092210c217cc1f909aa083410582f90481088622d848113c608844e242f983d61e840d582f9041a082c18c831f13b2236c36e87bf1b76276c413c70f07920d6a3d0c20d04160c6418f89d90382236a220c5e90a79090675f89d6844309d4612897883f307dc10581eb135a268c0fc890d16220884295886c8443371c18c8b0e83f307ac0fc8d4f03d507f66b784f083f335bc1108cc483d71e8412081eb088222e40fe81f904262a1441f89f283fb090422088b90f4207ac4138ac903fa27cc53c4441888214ac3d0444190de1e8412081eb1172299c0fc8213150a20fc2204a67848222e43d081eb104e2b240fe8a79088304fc2c6845d08b2137422084b890df1e840f5876503ba090423d8b6503f22c6c6ab8dc71202299c18d886f14f92d963d0847b03d61d940ee824112122c6c6ab8dc714ce0c6c55f886f891e21ba58dc2410f4211ec4668984954f38143c5496d805e28d23d0c2410f4222e44b68aa703f2084c542858d08b233b46f24aff94ae2af2553c2410f4222e456481fd14f2163422c896d14ae2a9a4b6c2410f4222e457f81f904262a1405c896c962b162c02b4aff84821e8445c80b904821e8445c8ac903fa25b453c4a6b837e1a040918d62909b07e41098a848f431e84120884d1aae371c5338a6b0f4209044268d571b8e295c53347a1909a02e43d0484d848222544c28d55000a2bfc730884d0422235418f898e909b213457fc241130a35540f581d71acd2bbe1e08310930b2e1c0fc821113091e8612087a11aae371c5338dbf14ae29ae0fc8a83063e24023d0c241112a1e8442681f90422261446a8d55063e0014730898e909b09044c6890903f60c7c53c8abd1d0e35523d0c2410f4209044c681fb109a29e2533cabd03f229ea44acac7042226623d0c1f9042221344c2424183d6082c0fb820f041a09043d08b17112a27844f9c13f0b1a116426e84411cb11e8612081eb03b21e82467c48f10311e86120852b0ec90906105820f04822f2c46787a10172253c0fb8b170b1a1164533424183ee082c4678d57162a371c58782410f43233c10781f704161e8458b8bcb0b1a01a422c8ced177e0c7c474894e8f4307dc1058d571b8e2c545878319063e2c4448d80390f41233e105820d041e27844d18d55000a39844eb89df119e23c618f88da919f082c4d1820f041a27846aa800503d6075c4f947ed8c1a358a2c8c1bb093218ac41042c984fa37120f5c1eb11e21fb44678909059229ac6758abd0b220d34486831b157d16463f681eb14d60b242c8858d09ba116422e813f104e10c2535c5910592163422c87ed03d629ac553cced15790b263f6859103d622e46aa80051cc22af41648a6b8fda07ac4678a5792120c7c56348cf91e202e42c887ed1172355426a8005001201c40f78a5708f6016c46784f094af16443f688b91aaa01c4036800503d6209c4788ac7017a39840c78abd147f0c6451f8abe8fdb23c42c881eb041e))) (q (q (ReplayFast.packedGroup 6 0xbbe4f482ee90d300fc66281ab034e174c30d8079193230642a0855910d128560b982110356069c2e98981139b308c3ad4981817205ca4b6c9ad121a164a49ac89b00be0c7c4f48e0b1bc9200e1c8820f11e11c46303835082e708443888ead0206143c112861b035206ac04d803f017637ac0b982e305d620b4040807f198d05ce5fe81728e23077c0d3809b05ee00fc4b688af05d60b8415285c31295197e4c08971042a28322ebc59b0b4e07321d5c1e710090c8619586828423197c71b83210bae200c0d481a70356197c1088d331429084610884d5044636fc1d58057046e00a438886dd07720f2c49a43218bae200c0d481a70356084401f809b1ade33141d584f30be2280419082e1033a277a190c65f10060844662803f056213cc16f81ab05ee175c6b783210906026c1d585f114021b7405e881b17551c46388820d13991c465598ab706322ad22ebc1a70bae08e66e78db10471175e2eb803f1006084466289cb0356026c6b783ab0cbe06a40d382f709e617942f885fb039a02f40c7871100a6026c17b81e51316276a401c1d70cbd1c461e189de8cbf06a40d581df0ce6197c24187c505ee0c84268894a8cbf0bdc01f865f0e2110d64d6890d08691c4627986758bca252a32fc2250a2a200c21ac39103ee153a208c2ad022e0c7c2084239847210d46bd80f90e2219d432f8d4c942b08dc33c49f389aa118a4f0cd0d07b1277e17b8223139606340c78775801a042a385ca8303f62662089c0e5022508e638582390ee925ce0fb820d12e5276e0c783d70faa042c06a83ae93b30f0c1ec498b85ee07cc27b898a93af18740a781430441272e15b89c580e206324c5c2b7031d26160c783c3021525b60d381df05ee00fc662896b9c5625624aec5e50be207324acc2a5129716842d981cc926b24d438749499c7e180a490c17f185e154248fc56f1afe01da48ac6170c5214c247fc155033e0f6475083da902313dc40848f192d62f544ac831912b9153e2a788f1150e247a478c31906362482046c08d09e923ae2bb85b6918725244788bba904f25bc46145138e1a08e43c542118a2608423b3cc191b191d5611b8d8d1845125e31d853100f2040c664855918310c8640284ee846f326c11c82910e15084e38c854505121fac231420b846e1d520fcc06b0662022c22e8c7d03d71c640c781010d01015631c85fe807f082c190876711d625b40fc81eb05ee088c01f849704262b2455e8023104e124402a890906362afc66b8ded1d3224345618ac1066a0e1464a86830d460c9456288090111209e0fc820b06421d9c475896d04262af46df8a5684270c840f582f7041623ac3b38223007e125c112896d03f2084c56a88ff0922015448a831b15b6335c36e8aeb077e0e14413852f039a022426e87bb0246167c15f846308fa10b247fc1f90642082c3b388eb12da36fc6f248eb841602e40f5809b06421d9c03481f905ee23ac58c894b0426242447f8abf19d60c6c55e494b817224544a58adb19d60c6c56a497988fa332a4a8c1bd1a4a04040c748eb841602ec05c81eb01360c843b3806903f20bdc475890911fe33ac55e831b157e37740218ab10b62043424b48ff8172242405d8ac714ae0c7455e8abf005e23fa475c20b017602e40f5809b06421d9c03481f905ee084c48a894b19d62b5418d8adb1bba010c475494b8172245405d8af31bca0c740178adb11ff022c36e80431a4d23ae2d88ab904ca125a46dc00b14dd234673681f291730f2c36e4321841607ac45c8321004e02e44748a3500ca20c462a88fe917311ec29582f90f8a26b466283548643082c6e381f906422bfa44ac18102f20592190c20b03d60c8428588310a5a371c0fc82f7112a021c0168391121a26b426a868d11e624344d686dd0a160bdc21682bf109922566e38b1907210c861058dc703f207ac47f8831112a0c8457f489589e60d6c1aa80870112067c21289ad014e00b43cb860d0d190c8610581eb11fe371c0fc82f7013635bc66280bb095213c4346845709020e444a881f9064121361df81cc9077186430785b6901305540a4818e8ecf07e44268a148de718ac63584288baf35bc75f44a9817612a2299c09b05ee020409189cf0c1a34ac41284f71111125e0fc8a0d042627fa01fc069007e350a108c6210c2601e408184cf088e2ff42db420b83f222e41058497163214ac44a8211132214cc18e88d48a6707e445c84970a56225410582111632264471b8766842307e445c84970a5622541058b1904222afc2998e37063a2422299c1f91172125c295889504162c641088abf06322af224bc1eb03f222e44c284d505f2225475f8533131e125c18f88d4892f07e445c898509aa3afc299898f03d6082c04d82f9112a0bdc05e83191322070436e83c1092e063a299c1f91172261426a8ebf03d60be444a821115fe07e410888b91c6e2af410580bd03d6026c4c282f7063228fc55f818f0382125e0388c2f0319082e0fc88b9130a1354120820b042207e445c898509aa266424b88d5063e263c2418e6110da0e9417f84f1000a0e7c29688eb03190eae17b83aa892f07e41058211133222e471b898f0632264401c8d4712e2396c132898a87571204114844109dd082e0fc8985117207ac105852b05f311ec26a82f8841707e445c8ac707562afc18e83190416) (ReplayFast.packedGroup 6 0x77c38c803f05d6179427584e90a9a11ac4c8c8050549263e01f8d6310860b824c5c5310c760baa421c80300ae00fc0ef8843050a0a7c17581030c55210e0df89f70932210a4c0c01d062925b671582b70e2504c60d286e5026124d61068cd4920306740b148df8e3217942f88dd50e25200e02b8aa68a9b153401f47ad8f5a164a3eec0570722200c0fb8d570a9d1eb62c6802f08b20c0a2a6c5e50be21532389c46b0d011b1e3ee82488a9b1c64142829f0206073221ac6c7041e37d2166c5e70f59069605d80b3031d0166407896f115e06741c9845d0d01015e01f8057086a1c4c0d28caf0a9a0164013879311be00a462a8179030226b416682ea91bf18ec46f85e508a510d60d28935135a243421a8dc7083b107410681fb0e16027c18e8900926b06944b648df8a160bdc3a3c4e90c7613ac2f28743847207322a6c0090a991a9e55d8a9f04c227f22c1c7430a3b147446f831f13d509de1e6801d06210856040895083a72b6410a820f0b05069602b827700ba088c02b8277034a1c4c670863f03a618d431d864305ee00fc05e83d902121a9c0c7463585520a543ad427780ae09dc31a46a7856e0b8a31ac6350e8909de0e98713034a338431d803f013622bc17541d3807e1c4c0d28ce10c761a9c03488e903a609dc04481530e26069467086430c7e0bdc111868f031d09de47482f701362c6405d818f020200bc40141d380ae1c4c0d28ce10c7e0aa432181d304ee1d1a46ec3d905623a2246dc23503991d0e10682151136363c02f47158c72198a0d2c057007e06942f885e50e2613ac26a82f70a16073411c860705561fe43a1471380ae082a311c8990cc9174e17b85d2846b161c1ec41a5807e272c26a805705c60bac15c84f309ea208428584810c461d0c11a8715034a0a6446d82ab0e26154c55d48db8c7e198c15087f988a6074a3a1c0570e89188e28582f7013606740c78825037a0a2c29681cc8c0f142c17b863f0aee073213bc74b04ee1d0a2edc46b0379174e0e6846b047206f22c1c98b131d14764f289e7063a23720b9c51d14f5027e4c881fb14f9015e0b9809f19c2015c3218caf03cf26b41a9409f82e6015c0d381ab0b06174c0f38c55013e00fc1718e5711d2165661186788b07079c0b981a7035600fc17184e912d6176a1c5c38b0cf90e3e33e838f17c1107670a81f70e16381c46a42cd9b16058a0f3c17300ae06ac62a81810a160bdc0f3863b0b2a33842a28cda83cf079c0b98057034e31540c08ce10c1e0b3463386430c22142c6c68187135a24346f841e782e6015c0f38c550076027c0bc8181195e26b417b803f083a0baa0f3c17300ae069c0ef82a50c7e168421c886d086907962e3846280af05cc0f3863b19c213ac26a850b05ee00fc2f281cd047226040f28c1b035606a46fd8d0d031a001402b80bd13bd079601f81e702e618ec67085f70bf617944e5898103ca153431d8ce109d6364c27584d50c76142c17b81cd0aee08e40d5822319b6343450a89da8a9b000c46d44239a1a160c231441d9a66015c0038d8b0ff1079e01f82e305720adc0f281e705620bac2a6898102e6142c0d581a70352174c6998057005200ac524862309ea120420e8b231d3a2eaa20ec1730a16069c4c081ab0ba606a46998a49090226040d48d3300ae00a4211802b044606ac0b9803f07b2107417e8353126a181a524c7550eb5188e02b80071a6600fc17582f70c46067c22687f88c47142c17b86229317264418c89988a9b26040b9850b034e06ac2e9854d1b1a02e44e6454d813600fc1758981033a014c17181e703ca262c36e82f714de187415884f50a9a12045d54a47963e0f6a51fc8b1075e0eec1ec4a3b863e0c745e88bd706fe2f4a50ac45107b127a615c82e2926b142c17b862319ae24d41d74981807e077c0d38173054a06ac28582f71b1a13544b582e30572252a4b5c50b05ee13ac402493585ee055c0c783531bda181a2a6c48312ed0da62a680d506d2042a47ec451089a0f244ed48f787ae11441e1818e91eb1b0c1d7488d97fa306243ac6c310d303541ba47ad8be6073235dc78d0eda09dc3c446a7856e051c17345858b0a0e2c1c68ba68b0b2e841c78bb48b031ff4189441b8836295447e831b14b5106e20d831f063223da20dc8f5063a293a1d5c2e105d617c44328594847316142c08462846f0eec1e1818f056e0ba40988c9f08360fd2108c6bb0d4d05ce0b9821104720eac3ad81a7046d1c4631c859b0f5a2ff211cc23902e637f2350c87f010e042c372465f89b607321d5c1d70473084417b803f03be069c1d587931d5a08e449a85b30b5a252c4c482b91cde1fbc002800d189e197c3508275042a0ed211cc1a702e608e21d5c1a703be084417b803f12da08944b54173875605cc02880530136084417b89810f26075c0d581a7044a273405e88691a52063c38883dd01e20f2c3ea48698f260bdc01f82eb05c2206c31c85c303ce197c0e68bfd0f920e7c66046e98dd2379a388cadd06dd121e4c583d8875705cc028809b05ee285443481a707560674694818f090e003403a810b07820f343884487875606740b98a1510d20894028805301360bdc01f856f1cde31ec30e88750dba1f0c5d543ab842205cc50a8869044a06ac01f83ab03ca0b821d5c2f71cde1f0c24382eb07560b8243ac88d10e9)) (q (ReplayFast.packedGroup 6 0x20944a8407988660bdc0e08057007e172c260807911ee331203cc07902dd172e17b8caf0a1638ac03484911ac606f429781cd0cc60a2c7368dcb034915be255885f087e0b9a219c03f086610d60ac8622886710cc02b847b03821d942918529007e1c643c984ab086a201427a4435807e015c0e087650a521e4c29184d10f6910ce01f856f028e067402b81c1007e1c64219858d086a39b2219c5c70b1610ca2b7c56f00ae11ec0e087650a4614a401f87190f2612ac2e584e91009172e23d852305ce13d42e587b48f2711ec73684bf112e13d22b7cd6303821d9402b84330b1a366c09f845d08b214bc0f2859d097d10ce21985c6816302c41ee856e8def11f42f086f68de311f429e8566855b01ac1a341178de20ab418d81168d77124434042e983ca0ba22a6c1e505c508461c48a3c83fb1fac27841c18422015c23d81c103fa1e4a1aec02d06b9084602b81db0422015c0e0879301360bdc01f88af0d76215c28a854c8d7708443c9809b017e06840d386ba8423015c0ed8210886b36b43fc42118382015c01f879305ee1fec2da882b06a20f3c47b8435114e043410848f79c5601a470d87b490570bdc4d68515100738ac3da47fb8f26026c17b81c100ae00fc0818cc50356069c0d48e2b0ff633ac46284b90f7611f415b844f11fa23dc0e647fb807e1e4c0818cc51c5606a402b81ab01360bdc0e08ceb017610c425488c507b20f6c23e87bb056e06944ec83bd10560b341d747f99c5604fc3da479383822a9a108c21102b2228a2e3c435114e0434108454d896a1674257843f0f6a0b9c21cc5c70b96380211bc7af087d070602b84b7007e070411b834f07b2107638c814700fe020427b81a4846f015c2958057096e0d3c1ec8057096e040c1a783db0382226425984ad007e0b84179852f069a02ec059823703ca18644ec8e7709c206940978c7e83cb0bcc0e6843903c908de7158069046e0732177c6190a99070602b84b70a5607040d381d91399070602b81c10a5e12dc081817b007e14ac3c98581039a0d3c1ec8587054a27320e9c2ef063624d4177831b1c26083c4f641d1974a251418d8bac8383076c02b409f8a56015e02b81d10c12027c05c841c813f10740e88d6700ae027c3c981f108b207046c981d28df735544e58dab012e063a04fc1d100ae10740e08d671aaa027a2bfc4cd1a8d0db631d857f03990da662987fa83a3015c117841d01720744081841d00a6200c01f83690c7614c42fb85fb0bca398437d8719069e14c40298e61016a07341b68a3f019a185237dc1030c760d3c20e80b5007e14c42f285fb0bee1c640e6836d028628fa1b4c05706d21e4c20e8803122a02f4490803f0b0207441a783d9016a063c084810312b2107440180b5017a24543c980571242063c08481d113990da60e88103083a200c02b803f06d216046aa89cb1b56025c1a7852d06db073405e89d9031d0da601f82eb100614b4401819d069a0744081841d00a6014401f80b5069e0f6438c8d2918f6063c03b89d9122231ac17141d1883a02e40e889230b4216b414f88030c7e10740288057007e244c2c0891f122a363462f86fb017a02d424480790d9e146c3528cc90ff21c2400683690856205c1b6810a923f200c02b841d00a618fc49185a103a2244c1a6803f0b5a13ac6aa84e91b56341400683030e12062c16f80ed1755244e20e803f0f26179438c81cd1226027a0e8c9230b4216b414f88030c7e10740288057007e0b8c175819d0ff202e40e847f988720bcc2c081f105620e4c0e6800d0c1a01e43fc41d1883a00fc401892305c60bcc175819d069a1e4c09185a10b5a0a7c31f8053016a14944ac8c6b056a244448f83dd03a1062e31f80510315027e3c9841d1c6e027a491c8030c7e10740288057007e25cc49185f7092d248e4018057083a014431f89730b3200fc17182eb185e10e40ce80b912460d3c38c858107261c4c235860d0212277e74083d29247248c3c949a79a52058a4b9ccdd0b6e15f40df482b85d620ac2e6c07f1a4d160626e85808a9b138411c43b582020a92106c18f03f7034c43241738b9a380a04fc54d02e60c6404f41f78fd6173a0e8c1d112e60ed40fd8a74813f027c0fb820d134d2696084818e931f18ec29848a7914e2c340fb8ab8914f083c68846a182a61a82421c6e50115204629e8d508ff3042c1de88168eeb00243ba47dd877e0f622bfc7fd062a15fc66d47ad9042134427a868105770aec6f78c8a8e17314c36e417382e607dc10689a48b030ae40f7441d80ae1074117454d8e1607dc10689aa883b15342c088af171e200c20e834f033a0d3402b803f0f260e4c367845d0a6200f4308863f0b0725bc5c787dc8b03015c401854d083a01fc040803f028e24540d2834d0b0220443d6441d807e200c2a6834d0b0605ec296896f171e196c0c58057115e025c6aa841c8fbb0f646f983db078e164e1cd89008b07200c2a6834d007e01fc04081471b8e1c640d2858190221f722a6c80300ae00fc2a6898b00f214142c0879303e2001400483031bf2160a2c0c03f1006262c02b813f1ac637e42c9454d8a9a200c292852d007e0bac17085e509d613a4315857704720a8c3fc874483171604202831282f705ec0c580be8a9b00fc4c7854d05c2200c01f898b0a0a015c3c988a710851536401852d0a4a) (ReplayFast.packedGroup 6 0xfc49644a983b218240ef852b0c120ba40ef8ceb069a243401f805915f61c6405984a90daa00fc58282190df7240c548831b151d1b56599892b021a286a174c60900b200fc0bd80b706d20d34292852b09aa243436a82e9125a120c4368e61100a00140d58d548dab0d34486852d0a56149401f81af031621b4496467b969e2d1c18e892a8c1302e40eb8059045e02dc1b484d5075600fc4798c050b01171e54c8a9106322a3a2c0ca8d04d62d4a270c03f151607fc57c441d85b20b6c39c42e9854a0ba21b4c03f06d2107410b820514e5107601f8d7685d3016417443ab9b561bea1b4c03f1ab90ba6611822f807e2ccc4d982171515062e27484eb18f21d0a05bc03f0cf62a344da821b16a1017e2f284d109e9016602f84b703161c640ef829f00b202dc1a680b30176371c486841d09aa12a417488f3022d062e05c8058816f18fc25b80b91c8a33840ef80bb053e036202cc05f0c7e12dc1b48059195e1bec05b8b8f12de077c292829f080a002c32d83aa816f014402c86fb195e0da402f863f096e0d3429280bd1c6e02d40c5822f053e19d417182eb0c1a07ec0b989110b5a02dc4eb8baa845f18fc25b89730b321fac479405986d236ac02f84b70a4a08bc0ef829f0cea0bac45a8058845f075c11744298af6042a117c369139602d46d580bd031e38dc02f834d0316014426a863f096e08bc47981a7140222243ea8baa84c32d0c50c8261164d0ff65138a0b143d0da602f863f096e30746c68ce10a0e1a9400483691c2e077a1b4c05f096e363460e834f09b218fc670851b0e121a9400282f1069a00240068c351c8a02f47538369053e0bac08583cb01e2269c21483bd07f90da66c685070c7e12dc670876706d2277a178c5071c8a18fc5fe8c5f05be306456e88ef1082205c36a82f0883b1c6465780b303f214b406c85e50f5907e672280d90c2618ec4c582e30c1a227441640d98e3210ec6f0871280bf160402f8caf069e02cc05d80d90a5a14940fc882109c20baa0fcc7190b8d03660fc834d121a160405d834f00be32bc1ec83db01b2107417540d98c7614c406c89f71bc21bf206cc0d9129a1eba105c03f17f507e625684b30b02017c657852b069a0d3c05980bb0a4e14bc1ec81f90416138603f8147010207aa0fcc719039a39dc2c384e10876000c0fc4593807e28ba2c0c5810c1214b41a7834d0a5605ec29281df07b6171c1ec890d12de0a94175894d0b2622aa2e3c5e508d6171a304c1d70c111bee01f88451abe1f9a304c0b5017a1604292852d069e0d34028805f195e243438c8405035e0f641b481090b0e1e8c4558213031e073466d8d6d185e322a202c719037e101421d458180be3072081c03f0dcd02de02980511a5201dc63d405f80be16041a780b7020607646e385cb807e121a2c1c78d1b061e12243cb19125902de6ab809b00d2135402980b7090d160602f81030b0632442c045c793c2336a2c0c52d0a4a13546d585810726073445782a505d613ac11c458383ae040a2a6c02313f1040e08181df0a9a026c0d3850b00be13544e58dab007e14b405e88f3031e308c0fd8eb88a9b014402f822f8b0236ac2968525017a10ec0e6828b0df5040e02f84ad1031017e02f8c91020602e40ef805f034e12cc08180b9007e308c6768b191c1d040e02f81a7054a017c0d38c2310f1017e02f8103122a08bc6cd80b9017602cc15b818f0a27274c152422f82060d3c6c2891500be0d342c083d907b60a9408481d3056230a44868df30b06036411741d383de05be24482e28207076402fc05f123a017c1a7891503be21e405a80bd1242063c1ec8109184502c605b80b080bf017c04fcb2510f1017e25684b30a5e203c09f8d9b056e079405d81a5051625b201fc05f007e144a03cc545146100fe04f803e80af01c46e5403f82de0bdc03c805f00ae00fc382850b020612c4255863f0b3a10fc2a64103820601e4155410383a6015c08185b502de0bdc081805700f2017c01f87050a16017441887b91006171a107cb8b07b1040e03c82ab007e017c02b807900ba040c30488310f72171c71582f70e0a39b474787bb056e0ac41078c5307b20f5c321864b19d60d2422687f5075e21fc72f8de2841f01e402f8295041e10ce025804f0e0105be03c816e85d30ac412384610f7501e603c805f0a25074e592875a80f3015c0ec807900ae074c25b810300be1d6c0d3875480f3074c02f80790c86015c25b81031062021c0d38089007e000c0a3815310fe0ba43aa88a685d30bdc7158223130a0732107c907041e251203cc05703b2074c0d3807900ae12dc081805f1491079e29e88f480f301e402b84b703a6017c0f3803f028e017c6b9810305ee015c7158223031e27643ff422f98be0baa105c4b3095a186471f82e883a7017c11741c1805e0eba03cc08900bf017c0e0820a80bf015c29585cb0c7e015c21984910a1632bc0e0803f00be32d46b38e6f0cc5017e21985cb1632070402b863f0962142c04d82f700f200fc457856f0afa397402f80030606074a31ac07103e5172e02b8433069e32bc03c81c1007e39b42e586351ace23740f947939d120f622e5c07900ae12440e084bf08fe017c58c81d2886707040b7c8ad0e8901e603c81c1055601e42da805680f310cc04d82f70382015c01f8079033a01fc0a380810922))))) (q (q (q (ReplayFast.packedGroup 6 0x13c3a247ed9ace171419947e789d618ec66d8c791a191af625b87e70c7624546c286bd0ece12245fe47e78e3218ec27584e9133623aa3dcc0bd016a063a304c63b0e321822211c42303990fb606f83ec8f5b0e4420d826f11850ad615a8246865f01cc19747a3800620942258dd50c091e4e41281ba8ec301fc040800e8eab0ad43ac46cf85ea109c0a589a507a507de09281f68d8b0bac41482e28d1f041c2e6467585d62cca2e9c53d1b3d16462e184a8890f186c30141f78306222c09181f688d7352c175434f8b0e0f421a6c71908d50bc61b780eb00ed0b564e888aa843b1ff44c040d995fa0c7c48c405b900a199a02cc05b0a56016402d803f01b2371c24340d98172016606c805b007e0da410e852b05aa13ac58c8059031a0014181892c80b3016c16a84eb043a14ac1a780d906d2135429280590c56170c2bb82390d9d0b5602d821d0a5603641b484d5007e21b4243421d843a016c275863b01b20da426a80590a4a00dc16a85c30ba6164216acd670319087602d852b00b603641b484d5075601641a7852d0a4a02f405a84f5104212046b381f3196a08741ec8663058620ec61d818e8597059c0b480291a4904a609483f6858f080448d4205932e081454041ff842e07fc4d4407782fe01dc08042bb99fe3702093c2cb024e21941634295962627741008ac482df003424f40d982de016c06c8821052a18fc178803f05aa0d342928dc70e320aec33a85b7039a120402f46758af60c3c49642bb80b603640b787190a4a0a5431f80590b4220840e6805f057630ec0d245cb890222142e542d5817205ba154c2a916e905be06c816f05aa016c06c882100b202fc04c868e8b97017c2eb42218b16088216ac05b01b2208414a863f05e201641a685251c6e02f46b38c21117a0eac16a87eb039a13d424082eb05c6048c15a85ab17550b5602c82950c7e18642be845281b30b5402d84eb052a179427486070c7e149405d871501b10b5602d84eb09d217dc14a863f05e214941d5867511d507260e486c4852b0d3c02d82d50906017c14a852500b60bd429688da85ab0b5417885ca855324cc18e8b60852b016414a82d505e20aa401f8b3f12520c746138b368d9f0aa431d8059052a016c01f8929167e21541ec831d166e0efc29281cc81932cd459c8b3d164e2cec0648a8a8d4b270c54e8201160d0b5605c805b0a4a02f405a805b0a5a0eac02c8d670d4a115c22c82d50d9e32bc67b46cf80ae39bc0c7828b03991a9602d80590a5a0d3c1d5805f039a1a944bb83d90b0e3aa2352c4e90472114a33fca8f16be097c595456f85e6063a178c52b00b50b765848ab104062e6216bc203043626aa15bcb0d03fe2e62105c03f041506e626e81ee836713740e6416f833a0baa02dc34d02de18fc0dc81b300b60adc2988507017602e417a803f0efa2bec5bd867f063a221a15bcc1d00b706cc0b7863f00b601a467086a50a61016e0d9816f0c7e016467085310d4a0014004805b05e106ce0b781b90afa0bd401f85270366307457d856f00fe02040a38101034906ce0dc816f0c7e149c331805909ba2ef43dd81ef03e606cc002805b05ba02da0dcc16f0c7e016415b8ce1037214c215bc2b7017602e40b7834d007e33ac25582d715f61d54367875a8e4b2ccc5458219168115be258863f0add0b5e0b782b70a4e0b5a33fc67f1bf11b3e653867f9bc208fa16bc59d0c7e36b442f87b509ba1eea15bcc1d05ae0adc178420d85e60af4106467b890a0c0a178c16f0c7e0d3c05b8b8f19c214c428286cf0d4a146c384819d000a0bc417542b780b205bc31f86bd016e19fc15b867a8d1726641048a828cff39a4737467b8a4e1ed2306c01d15de063a1f1c83b14021aaa16bc16f0c7e1af416ac05919690ade01f87e710c2086c40f42a3977e253c18f8bca843b0bd40848587031e0b0c0e641f985ea04243458c5283a72d3c495831f168905ee33f821c82df05bc65783e302f602cc05d834f069a01643c9803f03f22bea0b7c3e302f6074c02c803f16320a8c155816e842b0b5c16a416f9b0a2c640348915016602ec02c803f0ec207240b7867b042a0adc39280810202183215bcd850c7618ac67086a4842b01a402c8d9b0f7606d40d98489042a1c920b7c069122a36140b782b7034a040470d8081131505be0b787ba85470a8c3b081c919851d864948b37063a2cfa1f1c17b069e0d3402c876107c61e4e3aa803f15f60f64155810918a6375c15981a48ec3016473680b301760d3c6d6858d0f761e8c3b087928f47124472e8c390fd9082e1058b5c8efb00fc70f475b807e221c582820b06362d8a3aac03f108a2184101881e891b12342c443e3852a0aa42c9417b83a601640bd896f171e02dc60e83e308ba1364736898b115e196c347c09b03750f8e0e9834f00b20f6460e80b705560b7443c82b118a6308a16ec2e1116a07ba0e9c0bd016a02e41a78059016e30740e982f3056e063c15583e310f1074e05c8c1d016e016416e8d85122a0b8c35a81d287c71a3c14a42dd9cda0f8a16bc2dd05ae1df2304c1af031512a631d85fe85d326fc4db83191371016617484a900b2371c30485ca8e7324344964701943609d45a940598c120ba402c803f069a2bec05980bb121a01a470d85310daa33b40178459011616343dd81a90c1a302c069800e8dab) (q (ReplayFast.packedGroup 6 0x2c4e4495199a225424a9cacf15ad25465ed837f17c9253e5788e6315a125365fb8bdf07062fb24a4c96512a60dfc4ad48298c2220a24a2c5c30fdd20a630c862108451a6e414869a90c7095c431827106fa2e3249fc38906fa2bb2414c82915e2095c5c946258c32188431284228f33134c73c456f8ade0922217cac513fe04dc4c64231829610ba0aac14d046105260aa814901291dbe4af8be917ae0c745f244dd89ba0afc11e824c85271dbc1498798927b294c397493780ca0d1a49ac341047d0f861f087f4926716342a4492998f217fa48cc63b1291204e0368812911b033c3ac474d8e9a259c49f42dd8712175416e47279c7e317a381c7070a61141e2f087c28a0b1414283888c8d43022404380090d41173e15f85ce80f71c9c03d87029227135c63948ef8796079c33748db937e0c7c46c42ad80ca0ab216ec2dd192906ce6d681b30f751d365d18b9d127901de0c380768d9f01bc0c742db85b61d32343c5c305c10b763438470856f0adc36782dc919315742b2846291731b0c1b8477780060c52182c47f0609167e3bb859f193d225e46c83ad1261221e39d807b0e2d173e26e85ce90f70d343c944e189c22cca437c15b011120660698248901b34d41a347ed80b20d4a2c0ca7f132a08245754547980a16042a3474f85f6063a39ec64b08c51cb62488ca48e4b24dc481821b11b11b3e103821914ed1ade4128760856f0adc55c467d988e1e2a2b6c5a30b2e10fc29e856c809f013c494451f8a02147a322c26b0b4b0954544456390de2ac22adc0d30495152e01f87248a8f301459944ef8afa3264277447988f20c52277c1b5087d0ace13f82b3031d136e26d827104ae2e3226dcad704b62a8a216c42d101911e664687fc88a717a42ee874287e305fc43d414b82ae052c0c7401b80ba02e400d43e18bc2192a1c7c153028e063a177c62105dd0e2e48989f881a7034c40c438583fa13ca1b3c283100d0a661c7867d071a0e2a0c2c6250c2e16da00dc03f0035008e14c8744803f12043f585dd09dd006e6b3801b0052191200dc01b0056191200dc01f003606142d68022830b007c0c2801b00ba02f405a82f50b5a30841b383d307c20d2c226889711de0e1446d8e4d04d20fa650e837d14450d9e17a810918a61ee46c8854b057a1064455401f830a007c1b387830da6319c415826086cf0a8400fc01f030a006c02e888906ce0f962268e350f050d9e2d9857d05ea02f405a83d302121ee43c186d31c6a0bec1f488c90c3610ac36785fe803f006c00f85a5030a225c39685dd08a61cb42ee85a7069a1ada00fc889003e0a8217dc3f10ff5007e44b801f08f627d200fc01b112e007c41d8c190e2a13ca00fc2f51842006c02e80bd016a225c2d9801f0da638d42a3898307ca1e547108346803f061444b874f003e1e9a0c2c18500ba006c1e583cf0b5a0bec2b1855b016a225c1a880230dba1e4417a87c3068e136c3f681b511b90bee2b18561016a225c1a887d31b66111c6dc8346830b0bec0c2888886430a8444442fb85f622e400d42fb917a20b418c82a7943e24645b340239842304c415891a8037006c69b801b112e13041ed844d00460bec240856b0a821d244434023898238d4011401b8e7a333439e801b1842304c153829d1235006e44b84c100360bee3a4889a80371cf41cc83a100360dec44b84c100ba0d9c3a48b5b137e2a645138b6916ea2dbc23c82fb01860c8245fcc130a8215be06b80d30ade091a444c8bf11111cf644b84c112650d9e39e8e8306ce127a499c8bd0e9338743a4492389ae0cca48fc26f123d248660e82b1016d247e12e8b28923b18e42db491b9516286412e8b268cbf290429e44d789ae197a011ce251179007e25288bc8037006c011801f12e922fe45f89f904d628aa48cc2751521245654982751441244e1398a9c920f306441d8715105522f645e8a988e5b1cb467348f78cc6176a380c701151922f6513827516f9169e17a857d0fd5166e2d3859a8e970fb475b47498e961d221b3c34b06cd1cf619c873d117923d631c86008e870bd43a148ef86a20f3c3c148eb935a327c3ca48a7804a229a25ec45d08b212f20fac12303e9151e71a85470da5237626f8c1c8a8f36ec3fe83b90a8d0e1659a8a19070a2cea46dca8f152a0e144fc48b3875625741b448ad88f612f422e8e38803726dc00d8a1c914f007c4c3474b894a12843a541fd890217a40fe489d88ae39d244bc05900b9221e5138a9904ba2cb22cdc59b0fd63a0243dc17702c11d9e25b876690af2624459429b807e21ea0eec03f110d06160ee818483f713a44b54189831207ea089c29b0225152601f8afa856b152415a435f85be0d7a37ac05906a10b4e02c885681cf0b4c073423b84761bd2444ca19151609d45a1488584de09c452248618152063a42fca8f16ba086c4db4855807e27e4514821b12e9211650e8a8f04ba2caa416cb5f151e09d450e482b98ca1d12414c27104b62aa240fc1010519106e20d872e87170e041c58bdc80f318fc29180788a97152c70c86c889630a6c3cc44ab896212ac2ce87190a4e10fa40cc0d7031d1ed638c87b4902f1e342a9878e901f18fc2db480383921d123dbc7190f6d1ffe0ce8eb283eb01c40fa438f97c20e3c5ec867c81071db43ae878501061e0220dc0e108351fee06a87e28ff3) (ReplayFast.packedGroup 6 0x6844d5827d085916ce1a58dc7121a1eb2222c0db00b2083476181a10136069c2b7842c841b036c02c834b09e617c42f2889d03420834719805912de145c1428680841b036c02c834b09e617c42f2820d0a2e0ae614285a10549083606d80b300b23b0c0d081a70ade290a0e7cc5907922eda0e0c27f039e063a06dc0db017602cc0e0834b121a083414f8641088a02041e78301057206a43b080d3022d0ae60408301069602ec05982b8888b0d2c48684450b6611341e7860519f6107446145b380b20bac5268a4a888b19041a580bb016601643b7892f08590ae602c876f022d08360e0834b121a2fc20e0c0db05720a7c0e0849b1bda27242228a0b0349070615c85b3053e070406d80bb0166016437a8351041a01fc05d87a30f5a33b422b845b0d96247a3d1c0bb0f451bd615c85b3053e070406d80bb016601641a886f5041b26b44758225041a158a37acd6300b227dc4dc88590f590ae615c81c181b602ec05986f50086111436e85cd05c20bac2e183c1077e0ee44a58843059a07041ed46f581b6253c14f85a10b6620e4526894b0a2a1bd2526c61b1c563312525c94b18da2a9241cc0bb0166016441c82e30d8a1b2c5f3845d137231ac6394839817624bc03f87a38f4620e2521c03f0e9520e602c81bf13ee10ec22e8839137124be1708d6305d6170c21d40db81b602da15ccc030859036e15c80db013622bc15ac92105c1036e15c827d056a300c4b780db0342190438940db8572300c13e80db056a266401f8b8f12de24bc2d9871302f21b14552839f125924be2d0892e857325bc4a78a43013622bc170846b05722926112894a9487253c4cc85d8929f00fc4a74a3f889a38d251ec2990ef6155a51bc4f707a528c61de88688fbb252c3ee45cf8a8a173c0e64a2f81c21cba2ffc6130c3617fa513c393148615424e2c0b7138a0da2510c7fd0629071e47381c7127d0fce1a3807307e6222a50fc09d0de9285e6b88c52942b1aec0ef455796962d345a2855716910b0e161888a941736b42d085b312960b0e16181b291cb11ac16246878bfa1a1c30243f387e60cca063c457018d20e62e08332857b300428341cf80e20af40e7855a878f18941e3476f81a61dba40cc6dd1349185e30b8d3e854719f4151476f903229041c4468b88ba37b22a7c3910a9e080428e45c98e9a0e44135876e88db016434542d790720b5c18f88e4803f1864307801e88d33604755446788da11a42338af687eb360464f81f30b920fd2482c48309e21f1444e8e6109a6000c68d468b94da02fa16bc9050d160b5c4824a0383ca2232500cb03153127fe367836884af095c50b4955890225524a9c1a70f8d136e26d8952929f300c3a5491f85c6253a432c87f01e1140e50d891f15190e26281886482ab0224016815486fb0e241be8b7293fb0df45e349f5828603b24aacec30ad5159e240858f0acd1c8e4aa83ae85a30b641688722900320041a345178fd6145a206c40d0e4103c601680f093db0d340df40778afa01da201c4030e3925260788d95129125465b6838316f125364a8894c81eb03d4741485f807e217a0c5c2f5031520de41b885c82eb060c0ba48fd9ab2098a3aac63d1ba513ee30784fa844f136411346f7879e23f202dcb5500b50bc60c382f0826302ec098453380fe14ca365c2f314d50f8e0c283e2831718ec0c5430b8bda1bda0bac175061513f60358eb089f7186c3aa443789f613f421b43fb8c661b2a14ac3fb08b632b2102c263184a093a0ffc1ff040a0a52484ce2d121127ae692816692bf25940908d2092b703ac074800e92ab059408f812506f1252606583c6910b30245d3407780ee0a3240ec93f12b6257c4a846cf89aa280c6824563934a39ec475424789ba073206bc249048e035c6514227844e0e4a133c7990d9e3a0a12dc25b151107fe0ff829484cb326411542638ac6098c132881d13fd09961338265141d158e2b18885157609cc4fe46258c221892131c26904c609ac52648e79292255246ac0d304891c6e1ef871a91a72354469827511cd279e1e782fe93cb2ee40b148ed91da289c18e8a1e870f2db4512838716f10fee556812507f51f4e4ae87d293c3001c708447788ee2c7456b846915a51d3e14c86ed877a0eec3a745738ae603e4376450385e609120b0c50302c1277e0eb801a91b7236c4db49dd869624324e6c743054127264b98dc492d725ac461466f879219ba4dcc0b31ad5070e0e18af5146e245a09ec13d0e9526a64d48a24935725bc34049a991f602b44bf49a796ae2d7c1bf8b58934b26b417e8794933739341c08e4e9277311449d8a8904b62a724ccc29f1b8926364b2842c900302940df466584fa200212cc259123e2a22066c665019a35f232fc65f0ad50336066898b819606924c4c285054926164d6809b05a50fee6568aad08be0fea430c825050621824b9c9ad1219028e051822a893f01bc24f42c184fe0a04160888b031d145e28b81cc81430284729496d8fd638bc0e646778c262aba1b8c61114e105be1b8837502de19da4b5c76f04e20e424b3c151028a063a4b2c0051b45145e1a685168977192c25d4953957a2e1412f8bc08583063c160855a929f091c2164477963a11dc2368be4927f24fc4a7493b84ae09c449d81cb172924fe49f895292bf072c4a4495b92aa253c0e5894c92b3))) (q (q (ReplayFast.packedGroup 6 0x59c0168865010e21741e483670ee9047645b817f084a1c64228815905560a9432889d2819f02a40bf8077023a033c152411d88a210940b3860507522192067c0a902120f5c0548109059e01dc0ac827f139e033c0c387410c7a10941d482f106aa17f43d781e10b720d1c18487790f0e160c08e82ae819f02a403b863d084a0a9408483d7075217f47218cf08153109403b871908a218f405480eb01d20ea406786050bfa050c678818f0142076448f40cf81520f3c03b80cf19e206bc15240cf81520f3c45b83a901d203ac1e4845106f601dc0c280cf084a30cc38c84430ba204cc16b8ec306aa1f6c0508807031e00240a1818d0cee0d1c6dc8477042e07fc20a84db0c8e006443342d78a4a062c15240a980ee1c6405485ad018e0b5c4aa87f319b50b5e03b8965019e02a42d68d2f03e61fdc42381850e32114431e83d702f6050c2f082a5031e3a241278860815301dc4b28185019e02a42df81f3183a186c30c88b28153211c4b280cf084a1c64228863d0c0217f40a1818d031e093c1aa80a90a4a13a427587470c0e0a92127c9ad06861f4a0c2c15910ca05541d4861f0ea9033e17981550b7501de03b863d05ae149427484eb030a033c1c482f50e86170c446418585ae016403b84eb09d21494228863d084a13640c283a90bee17740b5888b02cd061631e8077030a0b5c29284eb09d2093c2f28743184600fc75c44d982b221941d4824e85af01dc0c2863d084a136416b81590c52180430f85c3111a093a26cc3a912a90b5e03b8ec30b761f6c0c288b705ae314c01f86dd18662c9471842d78b7601dc0c288b71866308c16b83c912ca063433c42d79846227401f8e311b72238a0c2c0770c7a0614120859d056f1c643f5418580ee0adc2f285f702860f3c2288847079a30cc31e85b7030a15f43ea8a21030e24242e442b7884a18f416b87190fd609042db8481056d0b5e2cc8370856f16dc3f581fd0a4a239a03bc4510c7a109415b83cf12ca0d7c49c89450b32157c16b80770c2e05ec078c35d01e2262c43242d783e607b422e84d905ee10fa03bc4250c7a0adc49c8945186605641e7845106be1fdc0818e2705ae00a403b4945907617f249cc2b7079e259431e84250b5218142fe863102b216fc2de8e010046040a15bc2b7125f056404f42b78c7a10943028603090e185c1d485c30b7e22341eb8c5312ca308c0f982b68d1f1a3c60846298c4218a433b81fd090d249e48688aa923f39141aa4909907a1ee44f048e78752177421187c307ad0cbe63f832f02c5239643f8162901b061c40648e18e32020a3f6c96f0f3f34a400d46518b16351c0b142c1858215ba291c45b08ae256446044418c7611f42ee84e90a46110439e46318c0a39bc55244298cc610a21a8c7ed06a1148617b863b039a06ac63c40af8c621e7c0b880ae8a0303ec6a64233812214041198520866f024c36d83370ca1237e2698e8a82eb02cc0ba81a4847b3074490823d04892366384874a918f0f744fa87d4913706643c4486b80b21e2a42cc1db0035121e30984868cbf2aac32f48518a4e10f42e9470780b21c1a41cc4d50a12108c3e88d55072600241b683468fa31b743ca43798d86108c1bc47b3889a1fb44c1404187820102349c85d09020d54279889d03fa1f1434983468f471e541a3818102f2061c6a0871283972cb449381cb15111dbe4b083ad11c10b1e4c388d9039626fa10bc7b31212085c16346b791ce28ec4a645b388a2209437b45178dba0d1a266cb8f017e026c2a8420d8132368206bcb5f12720c7c5be40cd92920f4a041c0d7076a020c02c80cd041a0674719829f113a26aa106c3b501ae133440a808300b20834066829f1d86309402c84f3113a0a7c4b78cab037e06344c240cd816602ec066814107ba1ada106c05901ae0ed4041829f0ede083444e819d0f45083606b8083076a1dbc02c82e1053e3b0c61284f30bca20544b7820d11c9020e1da85b501050a8e67188c281070a8c0ce85171c660ed414f846d06960f3404145178546067406b802d016605d403f83dd104a003a151c0d70a2e016466f8c330c0a1074151451781ae0ed417582e10c72170c43543b583b220e402c84f3076a0a942d98851033a069c02c896f171e059c3e882850bde178c28b485181ae205441c82a5034e35542d983b506d116ce152883900b213cc2f285f1034e06b414285b30fa520e61da80d718660a9413e803f1a9219fc18f889a8fa70734142843a8f4738cc4d543b581ae00b405980bb019a05d40c7807f07691dbe0ac80cc8deb0e2421646cb8ab610b2363c66f07ad035e0ec80d68c17182c42844458c7217fc4a28054848f231c181420d9c36252a020c0410215036e0178ced19f6375422b83c91301035e222827d088a036c02c80d71d86227436340d781b6083422282a500b213cc761863901ae08942d08246888b10b4106c0db00b2083427985f10bca1114142895d0b6725b46a986d4888b036c02c8ec318b616cc4b78901041a1114004800b1aaa230423545b3841a036c02c80bb09e616cc14f894e8b67111400188de841b083406d81a7054a016427985e514922612106c1a901b601640d3820d06a2026c02c84f301763b0c2b789ad0a2a272c346895d034a273c1528899085111164fb81bf09321f4a106c0db041a11142d98059113a) (ReplayFast.packedGroup 6 0x48c20380db069604ca0b7c7a70ed61ea4119871682671f1c711855713361dea035c0db00d603c40a382bd004e0c2c099803f067e24b2099c0db00d60d2c15e830b028e009c43f85e110ba03c4228863d039a04cc0b78185073221f40e88e95071e0a2c08541d18f2a1f1c496418580d6178431e81cd02de036c15e83d682df18f422880db028e01ac2f08133057a0c2c01380f1077622ac1528c230e9904ce1df821c80d7036c078834b00c200f431e84250c0a1ebc2fe82df0e3217042de887f0cde1d643f1806a81e30d2c030863d084a0e9467d802f0f5e33042fe83c91bb6021c42e861f048e244c49b40db80c200f4228863d084a03c40b782df030a17f430f85bd026633ac0a380db06aa009c059855b0bb104ce212803d08a204ca0c2c3a501e105be030803d084a05a46c4860482db00f422884250f7605ba078c03d08a2109407881650c7a0184689848702d20b0c2a4412d854a06b415540f186aa04b422880f1028e1c640d280b3017218340b68283054905b62da86d481e300f4228842501e2058a099c1ff02c504b616f8061007a11442128185042e058c38c812d121a009c3a681d1061623146e689470f7609d41018a12804f114401380b9162904b601e842508a2085c0b18719030a0b7c030863d0886174409983cd025a08fc00d81d10e9a25046e685a9097a08443dd84150c8e1a240b68203161508fe31e84250e320f34096818500c208fc2d484b5095e167411b423f807e38c2096c12d0d5617841f14217828e07fe1aa80f1830203c20c2c355030a0f3c592418585be00f42128783030a05fc092811f164a0f341b982991b2216641468e26830b018401e84510c7a10940b18c2b016602e403f8719034a183436a84f702020f5c4158a150b5229342fe40618e3207fc0c285e50c7a018423d864b0f8a10c2030c03f00c105be02b816280c3061438c81ff0bca01dc228863d00c21ff4355823f077e272c4b9896c80c3109401e821703fe06142fb85e505be01dc030874102dd08462c289c7042229120b7c71908a23b0c1aa8267079e0f340b782af0166388c2ad83ec855f3b0c0b18bb91755099e1aa871908a2099c1e482af02c6047c1bb829911560a4c1528e30855f1c64059855b0e95099e22883d70d8e0ebc68180b301a9085e0ff818500ee1144212890b1c6e051c4b7835483ff06142f284510c7a109429284e909d61d0c0ff8dc7121633d44e583cf054a16520ffc71909d606142f285250c7a13a42fb80610e8200f4228842512ba108c2bb821702c6060419181fe842f06142f2863d09d214942758059084625742bb85f700c21d0401e887f06f207fe51c83d6830b00f4228842502ca06040c18123030a13a447984510c7a18042de86ca830b109401e816908a20594091811f0306060403087410c7a3b0c3148dc7030a0dc433782fb03c300fc51e4185884a00f40b48dc708a20594314889d1d860484474818300ee18f424085dd0f8610c42b583c90d561eb203bc03d08a2109403b81650246060c0c0816906960d240308ec30d261b2a03bc34b069201843a0803d0c7a109416782df0bca17dc76180770302060c08f80e9030a0f24482866e830b3b0c67a837705321e9c38b877f0f4a130c3b540e98f2a145442686dc80ef3b0c1a5845102c6242c43f866f04960ddc035c2990e1e1d2a030c03d08a210942698c0f02c605944858dc100d60b7c438887d1d4a09043648baa807b00f403b84d300c21144074849f066200143db40e980ee0d2476180e8823b1c6421140e9807a0cf438c803d00ee134c607806108a2063c518887d12ca0cca03bcc33007a01dc067c63d05fa31d416f8c9e80ef00fc0308077019e1f7c06883b9079a0e7441e892c819f00f431e842510fa30740ac84fc80ef346403080df0c7a109422185d10c0a1ebc2fe81590b72187c2e085bd111a32ec03b80a9934e0df44a84077826601dc20a86b10c8e1acc34486d10dc602a40678b5d04122bf2067cc971d222dfa054c45513861f944db89b10fd226ec4cf89c108ea14dc6cb84c908e20ecc2b8843709420fea03bcb7716020824616406181d2109401e83a9073621f4030863d015217f430f8cc100ee050c07583cf0792114474a8923031e00240858367125d02a601e842507520e6c43e806100ee050c1d383cf079211447418911065a3a540048349113a02a417b82f5037d02a6741800913b62574145826680ef114421286050f32059a030cdc102b2181201ec7410c7a01dc05480cf023a05640a1834b08a20a9417a82ab00b230cc099803d007e01840c2805301d638cc32f83b480c30bd4055806112ca025c1bd83a9031e1b6413f867f1d76229c6428882807b0a9417a82ab007a0614004809706cd00f617a800700a603ac1da80bf07ae1f8c01e418585ea343c080818f0cb61ee44ad83b507ae00f6063803d1155047608e802d00fe0a9417a810102e904761a58451084a059c60680f18f3e0b4a067c0a900ee114431e8425079e16b442380cf0c02187c0788167059625ba067c0a906960f3403b83cf108e0c44228842506be25942da8c3302b2033c0c6811d0a9e00a405a83ab118d04762da829f0036153a067c5ad0c623072054c07708a21c64054817f030e033c1e783cd108e0a0c3ea40cf8152061c0bf842500ee1c6422880cf023a)) (q (ReplayFast.packedGroup 6 0x3062177c4f31b560bbc17882f30bca17c416f818d0012176a179c4f3033a13541798d6885e30bc40ce82f38a661a32178c09b1b56067426a8e331ad21e7c028818f1202275c1e1822512b90bbe04d84f31b56009c0ce82d709aa17ec2138e3905de08fc02980511a520f4c0c785cd18f6257c1f842ef89e63b0c2fd809b1b560bbc34680811012112c4928caa85df006c45a42d789022332162c47b107d0aee3c5862f0f1d01de279835506b601dc04441b9892206e2128c25103c507ee01f8a2a83cf20842c784f513e6134c4e489ad1001049e09384eb1b2614ac292860909d21c6447981df0606001c634863b0712079c0d581fb0549079e6e285d8824f14940f384210bc617ec15d84eb09d218ec02c874306a604bc16282f3024e137c41c42c59a0a0da2160c57707b1079e292871903ce13ac2748609132213a438c852b0c7623cc0eb834d093617944b541e78a4a079c2f285dd0b86182447e41e78a4a18ec295805903be0d3438c8cdb0f7e079a15dc7190a4a0164044842709d613a431d82c108c60aec24c895c85770aec02c863b0112109c1608dc70066217427584e902ca2254091868d18aa0b1422985dd08750b162138165112a009c51c83710e460ee41f983528577371c02c80330112109c43f863b02a60aec2b08cd311dd0aee02c808902f213a4275863b1b8e00cc01383d90846177415d88ff068e0d4a161c4b707b50b066e3803303cd084e1098c5282530ea467780ef004e15a2019c02d1a8a0b04161803307b20b5c0448719029a2fe437240338e320b5c42482c300ce01940168d4507460e6c004812900d200cc1d483a70792113c22886f70dca09fc1628089004e338c23c82ef118614ac2a442ef89e6152216bc849075200fc2a342c3805a021a160c3cb079e1c640aa835b06a2061c2848516857b0af44428bb4857b0af45d8838317410af6604837f173d0abe0ad860482db184430c862102d90a4e38c87b8850b00fc45289bd04362dda140c3a71a6d099e3a88752848f020c15540f58736205407a423f8106077a110c0d3049a04ac11042338a8a0b0210ec5f91239085e3ba88128423184414083888407120404687c2825f0bdc27484eb0a4a148441486dd0a5a26b440c87d111d606ac097859f05be336c2fd854308d1052642e814901110236268808c83ff11f441741e3807e2cc20e8c57d123906e62da8666830b054c49a838e83071c04425838a82df248c00687e282db07343e18d2f02d504962ff898e8233391c06dc02707b5033e2ac8e00818f18443f8406b804e0d6a030c5eb0bbe14f439e40278c7a01840358027018e16a42af85591081031e030806b084a18f42fe8027007b39047224027804e0aac030806b084a031c31e8e430bf9009e2128451007a01ac02c811900c2031c31e85fd0b7a036c660802706de0a3406781b91846164a013c42508a200f403580590232018406386050c7a17f42de80db02da0d2430f85c10f5e033c42e8147004e02540c3860d024a33ac2ec41258cde1f8c14c81250d760a4c3a6412582121b1a063c12500d6016442e816f07ae1094228803d02da033c1a480610c7a031c4ea831318ee1d0462e88ab037d04960b7806b07ae1094228803d00b205b40678119069201840b1836f030604942a88c5d0206249c1524103964a040a0b7c42508a200f403580cf0232018431e83c90ec615740b781d102d2058c1b785e1030615444458185091a14c20e8c06b00b20f2406783a502320d24030885d1b3634cc188875a830b01ac1a4803d084a11441cc887d065e159403087630c7a0bbc0e681af18f105be035856500c21d8c31e8ccb0a61033e035863d019e01840c28e4302dd0616067806b0a16018431e89790a6105be448850b05ee14f40d3853110a20f24246416d800e002c43f8eb281b7036c090c87f04950466030863d084a03c62e18dfe81b727940b440cf80d6142c02c8061007a114431e84250c0a17f416f85bd019e092c3eb88e4819f018406784250c0a0b7c03582f7198212240b6803d0692243428582f708a208ac0c08163004e045a067c061084a01ac31e85fd1c86142c298847f199501ae030803d08a218f421280db069601ac0b481630b76048406783a50f5e17f43eb8e6f135a1f1c3a540e985fe0c0422b8776819f00f4212845100d6058c08f81250242060c08c8169059e16ec06d834b00c218f406783cf079a0af41b98cc112461f4407840cf807a1094228806b02c6047c092818302d2036c1a580610c7a033c1e489d5181e1e0c0c285e102de03a43e34185830606043d7874e82df178462e80e91c46266c0b741338e1a1d743c682330f15033e01e842508a201ac0b180db0c7a04cc592818508ba118428685bf1116162401e842508a201ac0b1818101b60d2c03086dd050a0d1c06789ad0f8e1b9a0c2c03d084a11440358163023e04940b485bb01b60d2c030816d181e1f443e386e7054a0aac0d7863d1192232c22d866e826700f4212806b02d216ec030863d13aa05b460e40f18bfa0a642dc87a70efe1dac0f1871680d71c64030842500d6121c31e803d08a2059406d840709fa06041a380f107921b72078c42500c201ac24380db007a18f422881651a260b0c4d680db069621fc01e806b080e109431e80610c0616f41bb84fd01e200f4228842502ca) (ReplayFast.packedGroup 6 0x36fc1f0834d10fe00fc3a582650305045e02c85250a56371c6df863f10620f9c1a1824904c2045a1a1c0590a4a20c41a1423384661d2a1a1c85d011206ec4e88821055a0d0a1f0c83b0c7e077c261424987c221fc1248389853e0e22124c5b70afa09221f3c03310c90e6e23e83f308c506160a38184870303440168ce5028205343b08d7f020e063a19cc52b048311ec120889d0f8a13441cd4073823a0fac2e283e7093615ba037cea5067201bc039838106a115be455856e878f05a46088cbb078d043e025836f19f2043a1f8c82b10b60a72188c03f1111007600e830f07e2048c646401d803a0c422cfc01d194d0e1e1c38e2282c3067469480b902c1166e2d6807088ef13dc6da438781c21cea05fc7b7005200b405f438188a211da1bfc3870702288c1bf81fa8b2b2b9c09b8a068b171a9c2c581fb04ba078a2c5c25f145902f664781fb017a23ea1c6c5891cdd0e061c38381071a2dca038c71900e1091638c824481e71c6407942fb8e320bea17ac71905e905b638c816c842f1c6410b423f8e3208fa123c719048d061638c818482931c640a445898e32204a13bc71904ed05d638c817488831c64220424f8e32093a0b7c71902dd161638c868e888b1c6422245838e3228820e0c719038108ce38c823285671c64159456f8e321e8a2b6c7190fa515ae38c8a268ad31c643ee455b8e32173a11bc719046d155e38c8a148aa31c6446a454f8e321e4a2a2c7191405150e38c87468a7b1c6435045378e321bb225dc7190975058638c816084631c6411845338e32259a290c7191119141e38c85068a2f1c6445c44fb8e32174a12cc71904b113be38c880883eb1c640fa44dd8e3221ea16bc71905ad136638c855a81a71c64069414b8e32052a00fc719003d135e38c8868871f1c641c744cd8e32135a261c71911ed0e1638c8384893f1c643fd40798e3201e2246c7190fcd122638c895c88f31c642cd405b8e32016a23bc7190c190b3638c82cc86171c6418541318e3204c223ac719102111c638c8842834b1c640d2436d8e320db2234c7190e25117638c85d688a71c64479444b8e32201221fc719104910f638c8836803b1c6400e443b8e321b8221bc7190fe510c638c87c2884b1c643f740958e320252121c7190485108e38c87d4882f1c642a8424d8e320932203c7190eb1100638c86e487f71c6436143f38e3214f21f8c7190d550fb638c868087c71c6432543e18e3215121eec7190c39035638c80d487771c642d543b58e32162a1d5c719087d0e7638c843c87371c64218438b8e3210021c1c71907b9073638c81cc831f1c640c7433d80b20cf441a437d8e3221d21bcc03f11c50dd61ba871914821b0a1b7c1971a0107f638c81fc86d7116423d8933016d02c6058801a86cf1ab4250860a84071c64101880e869f0a941a6c71912950d0e0138352867b04bc1a940618e3212b4295863b09120182198c59111a10cbe01f8a1a83db07b411281b2865b1c1c1ad400180c60002191c3cb05490bee2408cc90f850bd629785270de109fe17a85870911018617b84b300c224a2122c17f02ee061c069827f19460912058c71901610be640589a282ab1c640aa41f58c1e07d217bc52b12310bce38c85b081eb18f407a42118c420842178c6211019099630f84fa80af016402b41b7837a117c22b8265036d0bbe17a886085af11f42b642c585ea13ba02dc47b00b509864cc81de84b317b41f0422191663072106c2cf04b107d630d84dc838b120422940f58b82105a079c1f3187a204a05ec37f11f1020e7148083141e0e04576408386fe0e34503407181060a8202bc4f3017a0684038809b05ee07d416b863d113a3b0c0e28057003602fc106844d11761a342d885c30c020ac408b4057817a01c416b82f709aa38e411f805100a6227404d8ec3038a18f40d081f5044a277c0d388bb040a015c4ae87b90b660f0c0798221175502f601f84f301ea006c4ef8071034e089405e8e3701360bdc0fa82d710363b0c1a8856f04c217ec12189af0ac5098600d885905ee09846118639123a15ec5238819042e0dac1d740f589e603d4162807083f31d2459f40f580e20be426a8ebf09e607e4112896f013607d416b82d301ea0bbc3ca802311c61d14640893a85df36f449640f585ee17ec170895d056222c44d788d701ea1d2a0fcc4f300e207d416b80bb0172083444e82f701721354120823f0d1a170c05d809b044a06f438a83d9055607e2162c2f705ae135404182c503bd01c603884f283e339440ef4071919a0bc426a81f11ace075c17982f109aa07c417782d7001a07d4038861504c501c6241845b09aa07c403884df18ae34142e1800d001236ac2f887090c2a10ec62986c707b10bce17884d503e20bbc16b8d050b8600340fa88f50e12185452142f185ae0bbc26a81f103ea20541788a5105e636ac11f42f38eca2222178c2d71a0a170c6d584d501061d9415588d911e90bbe0fa82ef19be17ec17a82d705e2006c0eb826285e3135416b8241047e1d940c142c18c4a0b02177c4d503e200342fd87a10d9d07d626a819d09e60bbc6ab81f503e2341472a82df19420e8c4b242ef89e636ac01382ef05e2178c213822504861c541a742f185de026c2798dab004e067416b84d505e6179402b82df031e1a3408483d90e2a133442c801b053e)))) (q (q (ReplayFast.packedGroup 6 0x13ea01bc503041a095c4fc4035807e00dc02d815d006a151a030c9ff016d016e007806100b61f1c01a888880b700d402d86bd006e109c06d403780c200d402d80c700d600c431d806d03be00dc05284050a4a150a052c11902d101ae007805b0f5e181466080a500d5031e007806b006a016c007806d0f7e077a036c52b0e4d0186030800f004e1a7a030c06100b600c40368e4318bd01b601a803100b61af40138127035612341ea406180c2016c0078027193a0d440978e430951018600780270d3e0b340ab85e70be6107c0138351135a269440c83c5020100d6007806b00c201b401a84eb09d2032411c82a4806b016c01a81d91b0900d603082df006a016c052803f0a1619943a540a5859a1c9c4c7406180b602942ff80c701e6018409240f3801e00d4036805b01e6060a052c0a5006a05a40078c9d014a00d40b485ef0bc6109c036802709d613a408e40a5814a00c2079c95305490296036803500b6009c31d80a509d613a409380f30232179408ec525023a0f4208cc0a500b6049c69e800f10fe18ec1b8867719a613f471d862b03c103ce052800f10ba13a4275863b004e107c2f18c730a4a04743a183530fa227b2052c63b00b602943938e3f1965029631d81251bbe14c2036c03f001e009c1ad80a500da168401a811702d203262928488814b01b401a85fb030501b601f805b053e00d4052874b0c7201b421284450f5e143c0af823c814b18e40368665006a1d2a036c5c3081100d602d81d7006a0ab403680a51c8e01544b285c30b7e07cc0bd40a580b600d4036815d0f5e3634018406d806a046401a805b02ba01b4393806d006a053c16f82ad183a2314079406d80b600d415682df029e0a943398283082e307201ac05b001e009c03680a5029e050c2f885e5031e00d406488b70a25032614f8469067a0d6a01ac0351a8d029602d806d014a003c01382a5050606bc299867703160d6a052c05b001e01b4013829f01920294275835a81930dc42bd842702a205144238422814b18e46698027056e13c41f38127067a211c1e98dc5037e27dc22f8243078d01b6007818700b6009c0aa80310c760cb41a9812f014a18242b684050bc6303202dc1610192016c0b382df029e050c2f885e5091201b40c783c302c60634145821682c708ac26e406d82ce0b7c02d80c902c217c4290815902c6061c03683f10cf101b6036818c82cf0584064800f02ea059c0c3815506d21354111839282eb050409189c482cf03240078167005a053401987b682cf058c064805b02c208bc0b3815106e220ac14e891d19121c520b3c02702ce0e0c0c78d210bc617bc12183c3108e10a41ea405b8192003c02d867710de05441b4895f1c35016e0b084cf0c36184c310816301920b7c0ac88a10cf20a7448e83e300b5058e0b1800f004e0cb20b1c16101920a84155857d0c721c5424485c30a4200c40c58117036a27fa0b0c0c9055a05840b1814f02ba1ebc60e82a105561c54141838c82c705841558605001e015401e8c9c82c30324156802310f1040616f8589044606340a585fc819300fc06480cd8e9609f444440c9807e0c8204cca25152e09d45bc4097807e1382018c00f00d5004e4cd83e91c99003e0188097075200c404b8561001e02cc0ce8099054a0aac009818f023e06b43b040138062025c2b0809905560a940078013017201643cb830b13a5026600780b3033a00c404b855d00263a1426c85650ac2026414e803f1235026605c805903e1025e04b8013001e02cc03f80810c0a0e3c04c80b9020201c204cc00f0166025c0098605071e0b7c1568cc100fe02040ce809908be116c11b8101184615442c54099812e004c30282df001e0ab466080b300fe02040ce84d9103e0264415858a8133003c03f80970026330404080b3033a181416f84d9103e0e3c0a387af0172009c2ab84f7045618c41ec4097801e02cc0ce805900ae3b0c68c84d9012e290c03f8081017205640ba810100e2081204bc00f0166067402b8d1900b23b0c26c80310026009c2b0856519da01641c2823500b2237c1528c23073200fc06440318026003c059819d00b2009c05f835f00623b0c26c8a43070a14e44aa4031801e004c0ce835f00fe009c1ed86390062051c68981ed0a9100c6007808100fe009c51b81a48027003c213808100fe02cc23b84ee801f0674013800f0026109c69b846c8027003c0ce802702c222bc4b7809b0132025c0b1895b060e004c1828031198208fc4e880cc82c302d400d805100a6003c0b0819d1d660f746304161833a099400784271a6e30cc413400f833a009c236800f03d20574213801b016a0582132cc0d02ce1e7c45741e9807e07a44578027143d07a60138859003601440ce82cb016a003c0a1818f13be0f741dd82df06a2099460e8c9f05e221e41578b25035607a45fe891c84cb0b7c02c80571d8617dc13242af983a237428d81ef0d16235a007c00f0fda2402007c427083e0674013846d0036014c02880b5109e052c2fc800f001a00fc3c186d3077a0dca007c5f9007e1e0c00780d50da50ab60ac82ae84cb22243ed81591d72191401f86a484c30e643de4117822e120467681170b5a045c130801b04ca106429580230e99099626a845284c314ac08b80590b5a3742124c2ad06a1045e02c8117010e00b4292852b10ba) (q (ReplayFast.packedGroup 6 0x4be2f481cc824b07fc00887f4824300fc50c411984e2096a086c597099a0e6a075c19d1a2e1d840b480eb13d5042607d819700960cda080c3ef02dd037e2bb8242817f2c9470740a581de067405f406d80b2122c052805900da0d2c42c80df159a08943be820b121a0c6c0ee40df814a01640368859089a0f3c1e680df0166089c60e40df807e0d2c169822d0f0628fc0548295114502b63c184d70151029602c8be308fe279a036c6130c420adc71c40218022077a00cc05900da0222008c52b03b6004400c81d910aa04040868878803312dc00c82f500b2029200cc0210a56016401f8019050a0a6c54b8b7716f208645a6869104ea289200cc4ad0a5612cc00c852f0a4e02b401f805901be1d2c444887f0422079420340df80b20f9a056c03f10ae09d412f8855015a2cbc10d8eba815b0be41448544803300fc2958021015a076c25984ad0a32240c54d8a9d00320b7426284c70992118c5498a7309be142c03a852f07f60fd474b40ad821202b42958059007e217c105887f151e2d7410c8b4501be20b40be8844821302b401f80111439008608480590a560e8c010803f10aa34740354021804204241d083a30a56016401f82750306347442b4021889a14ac056810907420e541d1837b096e00fc0108a8f153627e454e8a95192a1a0c22a8df71045042622682c2820f28a45bf8275153502b661881db096614ac2568059002e33ac37c8e93074a1c9c05681090096041c01f872116e617545b8410780b23074083888f10ae1c6c08c8ae304ea2982083c059186a0bf41a485c5020d04764be899504ea27ba08cc5d50e41042646983ad007e24c2056c6f91d260e9400b8ceb03b61dbc29580590e4e30c425b80ad007e1c7c390855316f102b63d889a904ea265c0568a96820f100c1fc86ff081a1c72051c8ab0549004625b84b31cb2076c02c8011005a00cc1ed83d70a4e1144083835d10fe28d40518556802300fc25b801107b60d244868643096639641eb8c3103b612b470785271846161c50b85c50399004661884b7096639640ed852b093a0ea41d1803f0a3221e4080885f050a215c008826b15361bec16e8e99098e2a4a083c02d035a04246298401121d040601f872481e7383469940d58abe156464c87148193070445f400f81aa03242a08bb9001e0a1c0d240f1945228441048974801f17dc49080d5001e0b8206dc013070d03562fb80a5004a0ad2064c5411b5224945dc85f70192069449040c98bee02946d482b11839031e22881a2814b00940444097851212640de800b049900d619f830e804b01b40128035001e009c649809705be029406380c906b2033c6008506819f0a740fc40c98d6a263c28d8505053a164a063c035004a096404b40a58e0a096424b4097806a0094649806d012e0a742a54097806a0094649801b0b52200a036c0350bee17742f485f5004a01b40b4809705420aac38a85a70ac21c444238bb2812f00d42fb85f500da05a424085dd075205b404b855905f607f204bc0350bee01b4012829d045d01b6012801b006a025c052806d053a132c1bc40a5806a12042ee81170f8a10c204bc025006a12042f482a10556169c08b84f080db17742f48441097501ae4fc8a2904320cba012c035004a12042fb85f500da05a41b484d500d6150460a89f3092a0712035c02509aa00d42fb85dd0bd2273c36781f300d607346c3896480d7120429d806a80db003c013835b00da00d401285f7022e025c01284e9006a14940e24097854a308c04b406d806a00942408d570d1a273c2a0806b835627ca018cb2f153609745144025804a00c202dc5ed0bc20732012c0250c7600d44c784ad073601ac2b0802700b601b4152405b806a01ac2b08025131e15742b284ad087618ec1cd805b01e20bdc01380a510f2164c0a38153183627640c740a5804e308c036c27f07b101ae012803500d618ec6c684fb131d01ae06d806b00b6009401a800f0c72157c078806d0bc231e40b481ab0f8e029414f8425006d02962df80cf0abe31e40ef81b11a6501b601a8025086101ae0358129006901ae01a8025001e211c6a381df09220b5c73e405b806a01ac01280350bd6177c0e68427001e217402d8d3303be11744c44025804a003c013806d0a4e0d5a036c035004a11f46008509134100960078035004a30040368c0303be02945198e1a814b00d42a0800f1a322784125406d80da009428a89cf0a363072036c025006a031c22d8485019201b406a815901490356064806d02a6051c01a85110a1a2324600851501e60e3c31380d509ae1d0408481071ce20a942ab40f3806a003c288850d11920d143a0887f18b9032628a813f1a32003c09040a5806a144428688c9180200fc013806d02be004c05240c7806a144428688c9180200fc01387910a7e1504036815f02b2031c3e08012818f150401f80a5896233bc48d406d807e121c0ad8036804b003c03680251ba101b60368e0911423072012c0a51c1200940078027183a1a7c28d40a5804a01b601a806b8bf202da012c03f006a003c01380250bf2369434f813f0292091401b40258c3600d40078487028e054c012850f0e2201ac3394025890e054c0a3800f00da009437e406d801e121c0a3815300d70ed4699402593a610041774021804215345474021804a008450e405b873a) (ReplayFast.packedGroup 6 0x1f844e981890e950376296852500b200fc2288349079e10cc01086730fb208ca03ec3a50906370c3548001001a011c71b807d047e25bc480872f007e1d1447682a9026e0b1a03ec6a90906370c00680db007e0c0c17f83971c6e0e9444b8003008e0d6c1aa844f079210cc0ef807d135a0374276844709a215b206ec35509060c0c00185e5049e241206dc03f0f9e04fa065c2e3004a0b82062c05902ad030e13c8173066502de2488125007e02da060ca8f12060c7c54c40b9812a1e0a05bceb902ba169454e40b58afa12d41d540ab804a1cba052c5af028a16740d940a388fa054204fc32f170209a41298aa0812b0dec71a8cbb0151021e2ee812e810b03bc3e4812080a3107433a404580b21e2c00d808700a2277c01f80451682226c3c48e2700d7147c029c1a70eb9011602c867d004a00fc42c801b00a60114435872f0f12038431b86e9113e389c07b8b2503a2216c193800f00d501464ef80b50172021400d808700a2014c43c8b25079a0f3c0528db50ffd021604282eb083a006c02981a1012a027c050ca2f065d027e193838b01da032c0c0809b0ad50256042808701720254175817a8133038419740958172006c0288053016a0254052844d0ffd025605c83cf010e040a042c0b9010e009400d8053012a0214397803f01c203c204ac0950036014c0128085190e290c04c8d370036014c0288025012a0b84095834b186a1abc31e8085034201642fc803f15ca02d424f80da813302e404383cf013d025605c80b7010f006c028805700a601642798ec3004a021c05c8368810f015c170812b0526347c2354085834202d41c5408389e615f41c281d080cf124409240658286053c0c7404788fe31a402383a50621018e3da83e302a1017e31c8dda808f11fc060402f8b6a0044155400d801a02e46df800d801a33ac00bc1c903be1d1200ac907053900366ec8015005e19ec00688e119d600046198ced19f60e5c6c088330bb10056017867b001a238400a8047055500566e3802f0cf60034470805919d600046198ced1bb2116463989b90f5e005401f8098802b099c291813c801b00bc043806319d60054017867b00be05dc006853d007e05540c1400d99d60054031806500be05dc0068017005e19ec13e81a318c20e3c2164063800233ec1cb83cb0145005e017804715ba005a02fc40113a61dd2023c3cf19f5005e00a802f19d6005c42980851a46019c0328cfb0792011c4e9810a802f005c67d8ceb002a054c0a3843f02b200bc1cb8ced08ae017c4e981a704fa0e3c06e80a10129017e0a981470ce60fb200bc089033e00bc6198165025a349200accfb19e233ec1cb8dc71bb200bc6758001002a005c042835b0e06184c124401799da116422b8dc706b6054c0a38e4507f20d4463987950a9d00566e38dd9186633ac00080890f2e0d6c6c287030c7e1f82000c01519da115c6e3802f186600041d281670682018c02f801704e209cc506405f95ee07ec1378bce802f052419740158002005400b839f05da33d401f8b70802f020c24183030006005c02f85f10bca160c1df8df90911017e00b808309060c0c001805f09e6163c4108cc9062a0efc29681cc80fb13544bb812709e1005e61983a5002e02ac06183a51866005c0558169065e09d403e89e2815705a4055842f0e5d02ae055897102761cba00bc169002e265c5628a09026a1cba061c26f04e207ea055c1390e5d020e6198001074a00fc083407d826e1cba00ac3b9072e03a2000c03f0002341c71e803900560a041d284e30f961ffc0b0872e8003138c0008cfb016e0e940008cfb05da316417f84570602000c18a83b9002a0efc6f6800508b2392c27180ab132a0d0419f807d01061654573872f0baa1eac2c082df03e502ae1d2800119f60bb417f84570602000c18a83b91c96086c08e407d889a0b34118401595da086c4f74001874a0054000803f153900061cf801500fa0e9c504800104e62b12000c167068200046768457005e018a03ec8a9000200bc676845700fa059c1a0806280fb0e5c000801500fa33b423283a706f60c240b38335018a28141398ac080fb00fc54a4015800233b422b802f02ce0d0400a80639baa37b40c28047834a031c0c74015874a0e9c00a81fb007e09bc5a94017802a07ec1378bc8802b09c413a832e800302ac1d38015002e0e7c1bd83a51152059c19a815f02c605b40fd80c3026e05bc031832b043619340008917008e01f20b7c03f16d505b601f837b061211bc062891482c7138c184847302c6264c062899c82c700fc4e184e308e60c24062827502c503162ea8535098e0f7c19286950d4619a432486470d9a0ecc1b28361081e104c2738571018a06541db415f82be25fc4f88275132d057e10d8a0915e22b8406185350d2e1a54324836307621b72055c39f074e0e5c1d280ab14c62fbc13a8ae681570e941cb83a7015622a456f8beb04ea297a055c3a506f60e5c1d3839f002e057c08e8063098e138c233801504362bb42ca85d502ce0cd419486990d2a1a8c32786470d9a01f420a80ab08860d6c28c84e682cf073c1a84163915225ea0b0c85510ae0a1409b8275130d057e5748a6504ea2fca00bc47f091e005c0a88003079636620aec26b04a1055e01284f282a312fc00884b8829309d4564414588721ed209fc1690e5d))) (q (q (ReplayFast.packedGroup 6 0xf3c056402d80b2000c260834b008a00fc0068738800702cc0d0806500e601b40168003007e331424881a905e602940518888805b01cc02c8240800701cc0368065092201a4001802d010206fc0388641096a02d433184390b8a085407482e7050e027a038c073092201a401680650146098c0398491014601a4040834b05d618f43d9868680d301cc24881a100d211642c680711ac611c40df817f050e11ac1b5407180d201cc23e849100ca02cc0d0807f03d60d746ea826280d301cc248806d00ca02cc0d080591ca21904034807f03d60d74692811f024606b4126806700e101a624888991ac611c4045810b00d231e421c82e70a9101ce02281df00cb011447080671b120d2c486803f008a24b2005c04b001501764e0800901b9004e009878280af00240ef403b85221caa017c55919320eaa00fc11d0922049402384ab0022149c00f852b0076015c01783310b222ea2017c2b1005d015e008803f0a4e18ec39682890c561484444403b823a02da017c63b012e148436482cd05320ebc3c1401f88be118422d844b1d1d00666198db70179002e0cd8de700ee1ba2004c02f004a163c410801f0032120c664808d001614b4004856c803300ec01780250b1e208402e8009007e002c00c801f002201940c188bd105a0c6402b82a680cb004402c8d47125a035c0df828306260b2408c834100c9015e6f68313062a0d241a083b9029633a201dc019005e0094410800b053e00240df400b801601cc00f801903ae243400886d4801726b426a80190356069c00f834900e6142c01780250b1e0174296803b069a168402b81f50ac61b741dc800b00fa26340f9407d8de61e0c01f80a880e700bc012807c8077324400c400b834e0c8c36e4009803e002400c81a9035a00bc01288210b1e14b42928351033e0fb415c81f68013002400c801f017206a46aa81ad008600ec005802f004a163c46080110a12079c1a384590906303c06180cb05450076440801c80bb354423c8876805f00fc00f805d0032049c3c1801f00ba13ac2748019024e33d4292802f01de28fc0398e8c80bb021c02e801f00b20bac292852d0112278430a86f48113007c21b85ad1aa1021e03e801f083a0bac00c8011020901f600f852d10da0ae415b405d803e14942968019053e11d401f801f00b210741758019002203b42bf8182805f05ac043401f803e00bc1ad405793d20d3a00fc05d090200bc1a8809d11be007c1c287c5020e0d1a017c05709e6009c24080950c7a113430080c5005e0f3c03e402f80ae13cc01380890902025431e844d0c020314017807c812b015c27980890902120c22d85fb018200fc06583550676145466c80950f060f3c09940c189e60ae424440b983ae0062044c0570902017202bc05709e618f43e280df113a02344c481cc80af015c02ec05d0031015e2798027119a015c044836880af03ac00c805700bb0114470405781d613cc27884d30bf6009c4668ec306aa0b844d68cd90f8e015c67a80b880af13c4279863d079e262415b402f8eaa170c26884210cee0dc4013801901120a940d381ef044100661558019079e0064060802700ae03bc044805d005e0f342d6844d01b22274456803f0251036667a88ad00f6221c40e8cbd08210306279802f805e006c00c8349055624341e78cf50da9006600c805706b5006615581b900360064095803f0a4a14b42d682a104fa03042a180250205030600d803f0396070c15b886d04be030200cc52d0a4a015c09581cd056e006c0dc801910da0aac08b803f05b603644f480ec825716841074019807e13a42758019004a0b0403d862b09120b444da40df803e1172062c93d0b86107202bc0c500b2015a062c0c500b2037a06cc01b01b1015e456801b00ae00fc44e8985037627440018e611259037e02b84f30166358c761889d01be358c05984f300ae10d42fb803f019a06da06fc1bb135a08a4115868506a101ce29683511b4e10ac27584e901be01cc1e84129879a0f3c67a88db1b720ba206fc4eb09d2037a082c03f03a5040e295852509d213ac31d80ed127a170c4e640f783023422076c92b169e074c18e8001168d03ae2fb84f5099e17dc2e5856681b3040c46d80c104020362074c899026102c634e8d6481370a5c2b9407782e21baa038c58b01d209ac07640338066026c1eb80710b5a0ab401680331a6205640ad800d1a1e1e3c3c1869b09b6155449f886313f901c6019809b00e2031403b4071822e0f5a019c033075205640ad814101d601fc058843d020a01c204dc12901360f2c019807f0162091a04dc12902b2056c0a0814d10ca03dc1c0807f0162063c470809b05aa01c208ec02f1bb9046608c8c06812f184404b40f782ee03da02fc56100bd00d62498034821710a40e641078c4215a2081c03f140103de0c3858481e314dc1be40ed84aa09b44fd40e983f6078c129858a81bb333c4d9407d80fa1cba04cc1a7184501f6077809880430e946198310800b011c71b8483007e003400086a91b860bfc18183a5072e001403e889701ba0d4401089ad07ea2692010ce3709060bfc18183a500fa00fc1cb800d112e01642198e370d52120c18183a500fa00fc2968525000e000c010856d0c3203a41c4874a81d3011c03e8e3709060bfc3548303074a00fc1cb800d112e037429685250002) (ReplayFast.packedGroup 6 0xd401f800101320022007c0050f0a002c01a803f069204243c04007806a00fc007876d000e1d74048836f0ca619747138892800f002c01a803f000a1e1408487810c82145436e8795000e18641e7844d020200a44d64007806a00fc002878502121e0436e8515014e002c1a4878b00061e3c32084e5000e0f3c2268451069a10c43da878301e20084478803b0531003e0298035001600fc002878501f6024402c83cf0055001600583cd000a00443c580130f1a0a74007401180160f3400580350e8a1e3400883490f010046253829d009a00fc049836f0ca619ac0ea4005802200140d380008023002c00887830f1a00d40cb803f06921e0402586db0ca61974089400f806a00fc004400580160f3401a800b000a012c0cb80270f1e1db43c6862d102e026a002c0110f061cbc01a80050eba02443b6803f01f2038c02c40058016003c002878b0eda00d400989690f19004e1e6800a800b190c00240118792002a007c76d105603e401a81970ff2045432c867100160f346bc878c8017004400783510a1200cc005400f806a1e243c686d70d7e19540cd803f0016012c016836f18460244029400b806a1e240cd803f0ff2002c3c6829d0059002e01a8789007e000c3c7802300ad0026250863300121b7c37785788013195c330836f02e23532001c03f004a004c31c8003079a0f3c021844d00121cd408480fb0e621ccc07787c900b2023c04887290a2a03c41bf4009800600941e783cd007e004c07080ef00120a44005805901f603343b8400b81221d743b681a7004500260018025079e11341e680390026021400480f5154a170c3bc87830f0a039c3c340038f1200fc2218789009602ac0128737009e004c001801f00160a3c00e80148017007c007800a802b0a3c00a400b832602443ae400380060b3c07f80e1001618dc3c183cb00be1e6c3ce80fb19e61cfa001c03f0026009400183cf01de060a001c013009e015400180108027019c00985ad002d004e0098025006e10c42e085c30abe166428385ad00ce15642b0863900823a7c2038377005e011403040378ab2157c3c88cc9002600da001c00300790016001800480b3065c0874057809602ba028c5a30219013e0018010805f1564162802f035620ac042403185ca08540184001800204ca022c00101e5010e00080c6808300044f0403b80021efa01cc001032100de0008356806b0004386402b81ca1e0a014c07507ea0bf2009c001079a278413083cf089a00d40158029007e004a01ac0010ed100ce0018d8c806300fc495402d9bd21afc32a80b0803b000c3b3401180020d6a007c0031285001e00184f2800b00446704003800a001c01f800312c5001e29580091c6e000c02c803f0b8e38c43df826907f9000e486803f00061b741df852d056e016401c8d470012114c44440038006004402b40038a12000c004847b0a52018c46784d100f21c2c613400393a20d24284800300b2002427189af12e61b7426a83c107720c34613828d0a5a01bc0e682130ab60afc2408635036600fc10181c907ee1d5c02e8d2d00f5000e275890d0a12010c3e6836c8003000c3c4801d004a00dc00e8639005a00041ff86870e5e102c019400190d600dc0188199007e007401684490d7219b400082cf018a0b6402a87151802035439880070e52081c10f400190d618dc01880370afa066401f801d005a00042e0805f0e2a03bc3e484f9065e1b0424e800f043a1cbc1478110800306644358031006e15f401f801d0002000c022800f19be028416684f90d8212742158cdf079600d420d400f8afa007431c802d008a1a1c2b08067188616b43e48a69065e23ec007805b063a314c600831714b100de02c878b033200fc59283670f1900c60188b210f1900ce2b08782806301142cd80331c4e00c400e4033803a00b402f803300b20094148803b19361dcc16c811a806700742b08639005a00943438cdf145e0482018c0250109007601f8003003a1e2400180591c4e226c011867d00d61e2a00ec0010006011400e8b8f08da05e40ce86c500a2107408e81d2803b00b402c801d0cfa2d0200ec0bb016600b40008045006600dc17186c5003a00c458280d30566010201bc0370a9100ce0198622806f00dc0648182805b0ce4004804503be002402c803f005a033c041882a805b0114004803f0002238a00ec0590cf9001e28f84ff0ebd000601083a518660004023804511c20a8413e85d880070074016806d00060f3425a84af0c82011c01f844d00ce1ed41e785c50f06145c0544003800601144b781a1069600b42cf8047000e00fc05f402d808a007400381de803b008c0038045007e013c3a24007808a001c47083a500ce002400189dd11e2147410d8390800f0aac320802d0696016422683cd079e16b400e8c330602001c1ba803f06fe1e0a00ec2ab0b5a0f3c226802d0696011400e8065007e0f92032c5b50b5a0f3c1e6864103420164077814304ee01a435b8782803b0aac1e783cd089a1904016800303420d2c022805900ca0074034c0d106e900761e78783001216b430285b5079a1904439801d0d6d019600180da805b000c0d080451c6500360e382bc800700fc016800300b2297402289dd001a24b2016c34b008a00fc01680210e7100b601f802d000602cc0d0805901fa011c22683cd00ce)) (q (ReplayFast.packedGroup 3 0x43a280070f1a000c15d823b0eba145405384a50016190400d804900120f3c226845101e21e0c00c8956801300d401f80050f0a04243c08197001e1e2c0008745000e1e3400182bb04761d7428a80a70f2a002c02380fd097a00240cf83cf01ee063c26b87830036124461e80511b6a0032004c001001e00d401f80050f0a04243c081970f161d14003878d00060aec11d875d0a2a002c3208011001215f46358818801300143c280fb000200d43b6882b0aea0022008c001006a1d14024801b000e1e340018030801309ec2804007806a00fc002878502121e0400087450016128c1a4878a8003001c3c6800f0f16) (ReplayFast.packedGroup 0 0x286dd006a00fc002878502121e040cb800f0f16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25969 : (runProg 6 (evenMask 217) (s25969,get4 s25969 0) p25969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h83 h86 h88 h90 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u12 := (R (R (R (R (R Z5003 u32 32) u38 38) u76 76) u96 96) u102 102)
  have u22 := (R (R (R (R (R Z5364 u32 32) u38 38) u86 86) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5708 u32 32) u38 38) u96 96) u100 100) u102 102)
  have good : Claims4 f s25969 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6118,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u22 Z1082 22),(R Z7043 u82 82),(R u22 Z1082 22),(R u22 Z1082 22)⟩,Z2349,Z3226⟩,⟨⟨Z284,Z6460,Z284,Z284⟩,⟨Z1371,(R Z7198 u82 82),Z1371,Z1371⟩,(R u113 Z2572 113),Z3620⟩,⟨⟨(R u79 Z550 79),(R Z6749 u82 82),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z7407 u88 88),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,(R u63 Z2815 63),(R (R Z4773 u32 32) u96 96)⟩,⟨⟨(R u79 Z748 79),Z6899,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2143,Z7567,Z2143,Z2143⟩,(R u127 Z3057 127),(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6182 u82 82),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1155 u19 19),(R Z7087 u88 88),(R Z1155 u19 19),(R Z1155 u19 19)⟩,Z2386,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z341 79),Z6564,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z7216 u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u36 Z2664 36),Z3701⟩,⟨⟨(R u79 Z646 79),Z6790,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z7459,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,(R Z2884 u40 40),(R (R Z4875 u38 38) u102 102)⟩,⟨⟨(R u79 Z793 79),Z6934,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 Z2174 108),Z7648,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u108 Z3107 108),(R (R Z5750 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6230 u82 82),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1273,Z7114,Z1273,Z1273⟩,(R u127 (R u79 Z2447 79) 127),(R u127 Z3296 127)⟩,⟨⟨Z406,Z6690,Z406,Z406⟩,⟨Z1492,(R Z7240 u82 82),Z1492,Z1492⟩,(R Z2698 u100 100),Z3762⟩,⟨⟨Z702,Z6825,Z702,Z702⟩,⟨(R u104 Z2010 104),(R Z7510 u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u113 Z2947 113),(R (R Z5211 u32 32) u96 96)⟩,⟨⟨Z981,(R Z6957 u88 88),Z981,Z981⟩,⟨(R u108 Z2224 108),Z7696,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3153 127),(R Z5964 u82 82)⟩⟩,⟨⟨⟨Z194,(R Z6394 u88 88),Z194,Z194⟩,⟨(R u26 Z1298 26),Z7150,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u113 Z2534 113),Z3439⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z6727,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z7268 u82 82),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,Z2750,Z3847⟩,⟨⟨Z718,Z6870,Z718,Z718⟩,⟨(R Z2104 u33 33),(R Z7535 u88 88),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3003,(R (R Z5457 u32 32) u96 96)⟩,⟨⟨Z1023,Z6990,Z1023,Z1023⟩,⟨Z2303,Z7765,Z2303,Z2303⟩,Z3210,Z6028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6132,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1086 22),(R Z7049 u82 82),(R u22 Z1086 22),(R u22 Z1086 22)⟩,Z2360,(R u63 Z3237 63)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z6492,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u83 Z1382 83),(R (R Z7202 u82 82) u88 88),(R u83 Z1382 83),(R u83 Z1382 83)⟩,(R u49 Z2597 49),Z3637⟩,⟨⟨(R u79 Z557 79),(R Z6753 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,Z7423,Z1765,Z1765⟩,(R u127 Z2840 127),(R (R Z4804 u38 38) u102 102)⟩,⟨⟨(R u79 Z752 79),(R Z6904 u82 82),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2153,Z7586,Z2153,Z2153⟩,Z3068,(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6192 u82 82),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u83 Z1174 83),(R Z7093 u88 88),(R u83 Z1174 83),(R u83 Z1174 83)⟩,(R Z2395 u102 102),(R u127 Z3261 127)⟩,⟨⟨Z349,Z6578,Z349,Z349⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z7223 u82 82),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,Z2669,Z3719⟩,⟨⟨(R u79 Z657 79),(R Z6794 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7490 u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,Z2896,(R (R Z5091 u32 32) u96 96)⟩,⟨⟨(R u83 Z949 83),Z6942,(R u83 Z949 83),(R u83 Z949 83)⟩,⟨(R u108 Z2178 108),Z7656,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u108 Z3111 108),(R (R Z5800 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z6302,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1285 u81 81) u90 90),Z7125,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R Z2478 u40 40),Z3324⟩,⟨⟨(R u1 Z426 1),Z6702,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,(R Z7246 u82 82),Z1496,Z1496⟩,(R u49 Z2707 49),Z3773⟩,⟨⟨Z706,Z6829,Z706,Z706⟩,⟨(R u104 Z2064 104),(R Z7514 u88 88),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u113 Z2956 113),(R (R Z5265 u32 32) u96 96)⟩,⟨⟨Z985,Z6970,Z985,Z985⟩,⟨(R u108 Z2269 108),Z7729,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u127 Z3164 127),Z5980⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6412,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1302 26),Z7167,(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u49 Z2543 49),Z3460⟩,⟨⟨Z492,(R Z6731 u82 82),Z492,Z492⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z7280 u82 82),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,Z2781,Z3860⟩,⟨⟨Z722,Z6880,Z722,Z722⟩,⟨Z2112,(R Z7543 u88 88),Z2112,Z2112⟩,(R Z3014 u90 90),(R (R Z5463 u32 32) u96 96)⟩,⟨⟨Z1065,Z6999,Z1065,Z1065⟩,⟨Z2328,Z7795,Z2328,Z2328⟩,Z3214,(R Z6047 u88 88)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6140,Z35,Z35⟩,⟨(R u22 Z1090 22),(R Z7068 u88 88),(R u22 Z1090 22),(R u22 Z1090 22)⟩,(R Z2370 u38 38),(R u127 Z3249 127)⟩,⟨⟨(R u15 Z308 15),Z6520,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 (R u12 Z1397 12) 26),(R (R Z7206 u82 82) u88 88),(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,(R u113 (R u83 Z2624 83) 113),Z3661⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R Z6760 u82 82),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R (R Z1813 u97 97) u100 100),Z7435,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u127 Z2849 127),(R (R Z4856 u32 32) u96 96)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z6908 u82 82),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z2159 u44 44),Z7622,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3086,(R (R Z5725 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6200 u82 82),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1186 22),Z7097,(R u22 Z1186 22),(R u22 Z1186 22)⟩,Z2401,(R u63 Z3267 63)⟩,⟨⟨Z380,Z6598,Z380,Z380⟩,⟨Z1478,(R Z7227 u82 82),Z1478,Z1478⟩,Z2684,Z3742⟩,⟨⟨Z669,(R Z6800 u88 88),Z669,Z669⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7500 u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R Z2907 u88 88),(R (R Z5140 u32 32) u96 96)⟩,⟨⟨(R u83 Z953 83),(R Z6946 u88 88),(R u83 Z953 83),(R u83 Z953 83)⟩,⟨Z2189,Z7674,Z2189,Z2189⟩,Z3115,(R (R Z5811 u38 38) u102 102)⟩⟩,⟨⟨⟨Z173,Z6340,Z173,Z173⟩,⟨(R u26 Z1290 26),Z7131,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u108 (R u104 Z2498 104) 108),Z3392⟩,⟨⟨(R u65 Z441 65),Z6710,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 (R u22 Z1505 22) 26),(R Z7253 u82 82),(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,(R u113 Z2731 113),Z3814⟩,⟨⟨Z710,Z6838,Z710,Z710⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z7520 u88 88),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,Z2977,(R (R Z5280 u38 38) u102 102)⟩,⟨⟨Z989,Z6979,Z989,Z989⟩,⟨(R u108 (R Z2289 u100 100) 108),Z7735,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3177,Z5992⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6438,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1306 26),Z7172,(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R u49 Z2547 49),Z3572⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6736,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7289 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2802 u86 86) u102 102),Z3866⟩,⟨⟨(R u15 Z735 15),(R Z6884 u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2130 u97 97),(R Z7555 u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u63 Z3024 63),(R (R Z5602 u32 32) u96 96)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z7033,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2340,Z7840,Z2340,Z2340⟩,Z3218,Z6066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6166,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1094 22),(R Z7083 u88 88),(R u22 Z1094 22),(R u22 Z1094 22)⟩,Z2378,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z331 79),Z6534,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 (R u12 Z1408 12) 26),(R (R Z7212 u82 82) u88 88),(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,(R u113 (R u83 Z2635 83) 113),Z3670⟩,⟨⟨Z618,(R Z6779 u88 88),Z618,Z618⟩,⟨(R u36 Z1821 36),Z7444,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2859,(R (R Z4870 u38 38) u102 102)⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z6914 u82 82),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u108 Z2165 108),Z7641,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u108 Z3100 108),(R (R Z5736 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6220 u82 82),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1198 22),Z7106,(R u22 Z1198 22),(R u22 Z1198 22)⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3291 127)⟩,⟨⟨(R u104 Z392 104),Z6628,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1482,(R Z7236 u82 82),Z1482,Z1482⟩,(R Z2694 u100 100),Z3758⟩,⟨⟨Z690,(R Z6805 u88 88),Z690,Z690⟩,⟨(R u104 Z2004 104),(R Z7504 u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u49 Z2932 49),(R (R Z5147 u32 32) u96 96)⟩,⟨⟨(R u83 (R Z965 u81 81) 83),(R Z6950 u88 88),(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨(R u108 Z2217 108),Z7687,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3124,Z5882⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z6368 u88 88),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u26 Z1294 26),Z7141,(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u113 Z2526 113),Z3432⟩,⟨⟨(R u65 Z450 65),(R Z6717 u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 (R u22 Z1517 22) 26),(R Z7262 u82 82),(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,(R u113 Z2739 113),Z3829⟩,⟨⟨Z714,Z6846,Z714,Z714⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z7527 u88 88),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z2992,(R (R Z5284 u38 38) u102 102)⟩,⟨⟨(R u83 Z1005 83),Z6983,(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z7755,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3199,Z6008⟩⟩,⟨⟨⟨Z247,Z6452,Z247,Z247⟩,⟨Z1364,(R Z7191 u82 82),Z1364,Z1364⟩,(R u49 Z2551 49),Z3591⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6742,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1712,(R Z7399 u88 88),Z1712,Z1712⟩,Z2806,Z3881⟩,⟨⟨(R u79 Z744 79),Z6890,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2135 u97 97),(R Z7563 u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3049 127),(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨(R u22 Z1078 22),(R (R Z7039 u82 82) u88 88),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2344,Z7852,Z2344,Z2344⟩,Z3222,Z6100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6120,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1083 22),(R Z7044 u82 82),(R u22 Z1083 22),(R u22 Z1083 22)⟩,Z2351,Z3227⟩,⟨⟨(R Z294 u86 86),Z6484,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u83 Z1375 83),(R Z7199 u82 82),(R u83 Z1375 83),(R u83 Z1375 83)⟩,(R u113 Z2573 113),Z3632⟩,⟨⟨(R u79 Z551 79),(R (R Z6750 u82 82) u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z7408 u88 88),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,(R u63 Z2826 63),(R (R Z4775 u38 38) u102 102)⟩,⟨⟨(R u79 Z749 79),Z6900,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2144,Z7577,Z2144,Z2144⟩,(R u127 Z3061 127),(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6184 u82 82),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u83 Z1167 83),(R Z7089 u88 88),(R u83 Z1167 83),(R u83 Z1167 83)⟩,Z2387,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z343 79),Z6566,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z7217 u82 82),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,Z2665,Z3703⟩,⟨⟨(R u79 Z647 79),Z6791,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1885,Z7486,Z1885,Z1885⟩,Z2886,Z5061⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6935,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u108 Z2175 108),Z7649,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3108,(R (R Z5791 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z6232 u82 82),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1274,Z7115,Z1274,Z1274⟩,Z2454,(R u127 Z3298 127)⟩,⟨⟨(R u1 Z415 1),Z6692,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1493,(R Z7242 u82 82),Z1493,Z1493⟩,(R Z2699 u100 100),Z3763⟩,⟨⟨Z703,Z6826,Z703,Z703⟩,⟨(R u104 Z2013 104),(R Z7511 u88 88),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u113 Z2952 113),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨Z982,(R Z6958 u88 88),Z982,Z982⟩,⟨(R u108 Z2225 108),Z7702,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3154 127),Z5970⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6404,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1299 26),Z7159,(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3451⟩,⟨⟨(R u12 Z472 12),Z6728,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z7270 u82 82),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,Z2753,Z3848⟩,⟨⟨Z719,Z6871,Z719,Z719⟩,⟨(R Z2107 u33 33),(R Z7536 u88 88),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3005,(R (R Z5460 u32 32) u96 96)⟩,⟨⟨(R u22 Z1025 22),Z6991,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2318,Z7766,Z2318,Z2318⟩,Z3211,(R Z6036 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6134,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1087 22),(R Z7050 u82 82),(R u22 Z1087 22),(R u22 Z1087 22)⟩,Z2361,(R u63 Z3241 63)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z6494,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u83 Z1387 83),(R (R Z7203 u82 82) u88 88),(R u83 Z1387 83),(R u83 Z1387 83)⟩,(R u113 Z2621 113),Z3641⟩,⟨⟨(R Z562 u76 76),(R Z6754 u82 82),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u36 Z1770 36),Z7424,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u127 Z2841 127),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u79 Z754 79),(R Z6905 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2154,Z7587,Z2154,Z2154⟩,Z3071,(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6194 u82 82),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1179 u88 88),(R Z7094 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2396 u102 102),(R u127 Z3263 127)⟩,⟨⟨Z353,Z6586,Z353,Z353⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z7224 u82 82),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,Z2678,Z3722⟩,⟨⟨(R u79 Z658 79),(R Z6795 u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7491 u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u104 Z2897 104),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R u83 Z950 83),Z6943,(R u83 Z950 83),(R u83 Z950 83)⟩,⟨Z2181,Z7657,Z2181,Z2181⟩,Z3112,(R (R Z5801 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z6304,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R Z1286 u81 81) u90 90),Z7126,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R (R Z2479 u40 40) u44 44),Z3326⟩,⟨⟨(R u65 Z434 65),Z6704,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,(R Z7247 u82 82),Z1497,Z1497⟩,(R u49 Z2712 49),Z3794⟩,⟨⟨Z707,Z6830,Z707,Z707⟩,⟨(R u104 Z2065 104),(R Z7516 u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u113 Z2958 113),(R (R Z5266 u32 32) u96 96)⟩,⟨⟨Z986,Z6971,Z986,Z986⟩,⟨(R u108 Z2271 108),Z7730,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3165 127),Z5982⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6414,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1303 26),Z7169,(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u49 Z2544 49),Z3510⟩,⟨⟨Z503,Z6733,Z503,Z503⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z7281 u82 82),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,Z2790,Z3861⟩,⟨⟨Z723,Z6881,Z723,Z723⟩,⟨Z2116,(R Z7545 u88 88),Z2116,Z2116⟩,(R Z3015 u90 90),(R (R Z5474 u38 38) u102 102)⟩,⟨⟨Z1069,Z7006,Z1069,Z1069⟩,⟨Z2329,Z7807,Z2329,Z2329⟩,Z3215,Z6056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6148,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1091 22),Z7070,(R u22 Z1091 22),(R u22 Z1091 22)⟩,(R Z2373 u38 38),(R u127 Z3250 127)⟩,⟨⟨(R u15 Z309 15),Z6524,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1398 26),(R (R Z7207 u82 82) u88 88),(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u113 Z2632 113),Z3665⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R Z6761 u82 82),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7440,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u127 Z2850 127),(R (R Z4857 u32 32) u96 96)⟩,⟨⟨(R u15 Z760 15),(R Z6909 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2162 u44 44),Z7629,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R Z3094 u44 44),(R (R Z5732 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6202 u82 82),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1192,Z7098,Z1192,Z1192⟩,(R u63 (R u15 Z2411 15) 63),(R u63 Z3269 63)⟩,⟨⟨(R u104 Z383 104),Z6600,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1479,(R Z7228 u82 82),Z1479,Z1479⟩,Z2686,Z3746⟩,⟨⟨Z671,(R Z6802 u88 88),Z671,Z671⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z7501 u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z2912,(R (R Z5141 u32 32) u96 96)⟩,⟨⟨(R u83 Z960 83),(R Z6947 u88 88),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨(R Z2210 u44 44),Z7677,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u108 Z3116 108),(R (R Z5814 u38 38) u102 102)⟩⟩,⟨⟨⟨Z179,Z6346,Z179,Z179⟩,⟨(R u26 Z1291 26),Z7133,(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R u49 Z2518 49),Z3394⟩,⟨⟨(R u65 Z446 65),Z6713,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1506 26),(R Z7254 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2732 113),Z3823⟩,⟨⟨Z711,Z6842,Z711,Z711⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z7521 u88 88),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,(R u26 Z2978 26),(R (R Z5281 u38 38) u102 102)⟩,⟨⟨Z990,Z6980,Z990,Z990⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7737,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3189,Z5994⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6440,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1307 26),(R (R Z7188 u82 82) u88 88),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u49 Z2548 49),Z3575⟩,⟨⟨(R Z510 u90 90),Z6737,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7290 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2803 u86 86) u102 102),Z3874⟩,⟨⟨(R u15 Z741 15),Z6886,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2131 u97 97),(R Z7556 u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u63 Z3025 63),(R (R Z5603 u32 32) u96 96)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z7034,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2341,Z7841,Z2341,Z2341⟩,Z3219,Z6068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6168,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1095 22),(R Z7084 u88 88),(R u22 Z1095 22),(R u22 Z1095 22)⟩,Z2380,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z334 79),Z6536,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 (R u12 Z1410 12) 26),(R (R Z7213 u82 82) u88 88),(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,(R u113 (R u83 Z2636 83) 113),Z3680⟩,⟨⟨(R u15 Z622 15),Z6782,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1822 36),Z7450,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2872,(R (R Z4871 u38 38) u102 102)⟩,⟨⟨(R u15 Z767 15),(R Z6915 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2166 108),Z7642,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3101,(R (R Z5740 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R Z6222 u82 82),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1201,Z7107,Z1201,Z1201⟩,(R u127 (R u79 Z2437 79) 127),(R u127 Z3292 127)⟩,⟨⟨(R u104 Z394 104),Z6662,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1483,(R Z7237 u82 82),Z1483,Z1483⟩,Z2695,Z3759⟩,⟨⟨Z691,Z6817,Z691,Z691⟩,⟨(R u104 Z2006 104),(R Z7506 u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u113 Z2940 113),(R (R Z5158 u38 38) u102 102)⟩,⟨⟨(R u83 (R Z966 u81 81) 83),(R Z6953 u88 88),(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨(R u108 Z2218 108),Z7688,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3140 63),(R Z5886 u82 82)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z6388 u88 88),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 Z1295 26),Z7142,(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u113 Z2527 113),Z3433⟩,⟨⟨(R u65 Z452 65),Z6720,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 (R u22 Z1518 22) 26),(R Z7263 u82 82),(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,(R u113 Z2743 113),Z3830⟩,⟨⟨Z715,Z6847,Z715,Z715⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z7528 u88 88),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,Z2994,(R (R Z5432 u32 32) u96 96)⟩,⟨⟨(R u83 Z1006 83),Z6986,(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7756,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3203,Z6020⟩⟩,⟨⟨⟨(R u22 Z261 22),Z6454,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1366 u19 19),(R Z7192 u82 82),(R Z1366 u19 19),(R Z1366 u19 19)⟩,(R u113 Z2568 113),Z3593⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6744,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z7400 u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R u63 Z2808 63),Z3885⟩,⟨⟨(R u79 Z745 79),Z6893,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2136,(R Z7564 u88 88),Z2136,Z2136⟩,(R u127 Z3050 127),(R (R Z5656 u32 32) u96 96)⟩,⟨⟨(R u22 Z1079 22),(R Z7040 u82 82),(R u22 Z1079 22),(R u22 Z1079 22)⟩,Z2345,Z3223,(R Z6102 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6124,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1084 22),(R Z7045 u82 82),(R u22 Z1084 22),(R u22 Z1084 22)⟩,Z2352,Z3228⟩,⟨⟨(R Z295 u102 102),Z6486,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u83 Z1376 83),(R Z7200 u82 82),(R u83 Z1376 83),(R u83 Z1376 83)⟩,(R u113 Z2575 113),Z3633⟩,⟨⟨(R u79 Z555 79),(R Z6751 u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z7409 u88 88),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R u127 Z2834 127),Z4781⟩,⟨⟨(R u79 Z750 79),(R Z6902 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2145,Z7578,Z2145,Z2145⟩,(R u127 Z3062 127),(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6188 u82 82),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z1168 83),(R Z7091 u88 88),(R u83 Z1168 83),(R u83 Z1168 83)⟩,Z2390,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z344 79),Z6568,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z7218 u82 82),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u36 Z2666 36),Z3710⟩,⟨⟨(R u79 Z648 79),Z6792,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z7488,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u104 Z2888 104),(R (R Z5062 u32 32) u96 96)⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z6936,(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨(R u108 Z2176 108),Z7650,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u108 Z3109 108),(R (R Z5797 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,(R Z6294 u88 88),Z141,Z141⟩,⟨(R (R Z1282 u81 81) u90 90),Z7117,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R (R Z2476 u40 40) u44 44),Z3320⟩,⟨⟨(R u1 Z421 1),Z6696,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1494,(R Z7244 u82 82),Z1494,Z1494⟩,Z2700,Z3764⟩,⟨⟨Z704,Z6827,Z704,Z704⟩,⟨Z2019,(R Z7512 u88 88),Z2019,Z2019⟩,(R u113 Z2953 113),(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨Z983,Z6960,Z983,Z983⟩,⟨Z2235,Z7703,Z2235,Z2235⟩,(R u127 Z3162 127),Z5972⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6408,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1300 26),Z7160,(R u26 Z1300 26),(R u26 Z1300 26)⟩,Z2541,Z3452⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z6729,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z7271 u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u22 Z2768 22),Z3854⟩,⟨⟨Z720,Z6873,Z720,Z720⟩,⟨(R Z2108 u33 33),(R Z7537 u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3008,(R (R Z5461 u32 32) u96 96)⟩,⟨⟨Z1063,Z6992,Z1063,Z1063⟩,⟨Z2326,Z7767,Z2326,Z2326⟩,Z3212,(R Z6045 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6136,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1088 22),(R Z7051 u82 82),(R u22 Z1088 22),(R u22 Z1088 22)⟩,Z2364,(R u63 Z3247 63)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z6496,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1390,(R (R Z7204 u82 82) u88 88),Z1390,Z1390⟩,(R u113 Z2622 113),Z3654⟩,⟨⟨(R u12 Z579 12),(R Z6755 u82 82),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1808,Z7432,Z1808,Z1808⟩,(R u127 Z2846 127),(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨(R u79 Z755 79),(R Z6906 u82 82),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2155,Z7596,Z2155,Z2155⟩,Z3073,(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6196 u82 82),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1183 22),Z7095,(R u22 Z1183 22),(R u22 Z1183 22)⟩,Z2397,(R u63 Z3265 63)⟩,⟨⟨Z365,Z6588,Z365,Z365⟩,⟨Z1470,(R Z7225 u82 82),Z1470,Z1470⟩,Z2680,Z3724⟩,⟨⟨(R u79 Z659 79),(R Z6796 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7498 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u104 Z2899 104),(R (R Z5127 u32 32) u96 96)⟩,⟨⟨(R u83 Z951 83),Z6944,(R u83 Z951 83),(R u83 Z951 83)⟩,⟨Z2182,Z7658,Z2182,Z2182⟩,(R u108 Z3113 108),(R (R Z5802 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z6306,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1287 u81 81),Z7127,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u108 (R u104 Z2491 104) 108),Z3372⟩,⟨⟨(R u65 Z437 65),Z6706,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,(R Z7248 u82 82),Z1499,Z1499⟩,(R u49 Z2719 49),Z3810⟩,⟨⟨Z708,Z6836,Z708,Z708⟩,⟨(R u104 Z2066 104),(R Z7518 u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z2961,(R (R Z5267 u32 32) u96 96)⟩,⟨⟨Z987,Z6972,Z987,Z987⟩,⟨(R u108 Z2274 108),Z7731,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3166 127),Z5988⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6416,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1304 26),Z7170,(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u49 Z2545 49),Z3536⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6734 u88 88),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7282 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2800 u102 102),Z3863⟩,⟨⟨(R u15 Z727 15),Z6882,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2121,(R Z7553 u88 88),Z2121,Z2121⟩,(R Z3016 u90 90),(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z7007,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2330,Z7837,Z2330,Z2330⟩,Z3216,Z6058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6156,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1092 22),Z7080,(R u22 Z1092 22),(R u22 Z1092 22)⟩,(R Z2374 u38 38),(R u127 Z3251 127)⟩,⟨⟨(R u15 Z320 15),Z6526,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u12 Z1402 12),(R (R Z7209 u82 82) u88 88),(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R u113 (R u83 Z2633 83) 113),Z3666⟩,⟨⟨(R (R u12 Z590 12) u44 44),(R Z6762 u82 82),(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨(R (R Z1815 u97 97) u100 100),Z7441,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u127 Z2852 127),(R (R Z4858 u32 32) u96 96)⟩,⟨⟨(R u15 Z762 15),(R Z6911 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 Z2163 108),Z7631,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R Z3096 u44 44),(R (R Z5734 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6204 u82 82),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1194 22),Z7104,(R u22 Z1194 22),(R u22 Z1194 22)⟩,(R u63 (R u15 Z2417 15) 63),(R u63 Z3270 63)⟩,⟨⟨(R u104 Z386 104),Z6608,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1480,(R Z7229 u82 82),Z1480,Z1480⟩,Z2688,Z3747⟩,⟨⟨Z688,(R Z6803 u88 88),Z688,Z688⟩,⟨Z1977,(R Z7502 u88 88),Z1977,Z1977⟩,(R u49 Z2920 49),(R (R Z5142 u32 32) u96 96)⟩,⟨⟨(R u83 Z961 83),(R Z6948 u88 88),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R Z2211 u44 44),Z7684,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u108 Z3117 108),Z5824⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z6354 u88 88),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1292 26),Z7134,(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3395⟩,⟨⟨(R u65 Z447 65),(R Z6714 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1507 26),(R Z7255 u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2733 113),Z3826⟩,⟨⟨Z712,Z6844,Z712,Z712⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z7522 u88 88),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,(R u26 Z2984 26),(R (R Z5282 u38 38) u102 102)⟩,⟨⟨(R Z995 u19 19),Z6981,(R Z995 u19 19),(R Z995 u19 19)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z7739,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3194,Z5996⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6448,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1308 26),(R Z7189 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u49 Z2549 49),Z3578⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6738,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7291 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2804 u86 86) u102 102),Z3875⟩,⟨⟨(R u79 Z742 79),(R Z6887 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2133 u97 97),(R Z7561 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u63 Z3037 63),(R (R Z5605 u32 32) u96 96)⟩,⟨⟨(R Z1075 u81 81),Z7036,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2342,Z7849,Z2342,Z2342⟩,Z3220,Z6088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6174 u82 82),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1096 22),(R Z7085 u88 88),(R u22 Z1096 22),(R u22 Z1096 22)⟩,Z2381,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z335 79),Z6556,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u12 Z1414 12),(R (R Z7214 u82 82) u88 88),(R u12 Z1414 12),(R u12 Z1414 12)⟩,Z2647,Z3683⟩,⟨⟨(R u15 Z634 15),Z6783,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1828 36),Z7451,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R Z2880 u40 40),(R (R Z4872 u38 38) u102 102)⟩,⟨⟨(R u79 Z786 79),(R Z6916 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2172,Z7643,Z2172,Z2172⟩,(R u108 Z3105 108),(R (R Z5744 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6224 u82 82),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,Z7108,Z1235,Z1235⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3293 127)⟩,⟨⟨(R u104 Z397 104),Z6664,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1490,(R Z7238 u82 82),Z1490,Z1490⟩,(R Z2696 u100 100),Z3760⟩,⟨⟨Z692,Z6819,Z692,Z692⟩,⟨(R u104 Z2007 104),(R Z7508 u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u113 Z2943 113),(R (R Z5160 u38 38) u102 102)⟩,⟨⟨(R u83 (R Z967 u81 81) 83),(R Z6955 u88 88),(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨(R u108 Z2219 108),Z7694,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3151 127),Z5958⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z6390 u88 88),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u26 Z1296 26),Z7144,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u113 Z2530 113),Z3434⟩,⟨⟨Z455,Z6721,Z455,Z455⟩,⟨(R u22 Z1520 22),(R Z7264 u82 82),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u113 Z2744 113),Z3831⟩,⟨⟨Z716,Z6854,Z716,Z716⟩,⟨Z2083,(R Z7529 u88 88),Z2083,Z2083⟩,Z2997,(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨Z1016,Z6988,Z1016,Z1016⟩,⟨Z2295,Z7758,Z2295,Z2295⟩,Z3208,Z6022⟩⟩,⟨⟨⟨(R Z269 u38 38),Z6456,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u83 Z1369 83),(R Z7193 u82 82),(R u83 Z1369 83),(R u83 Z1369 83)⟩,(R u113 Z2569 113),Z3596⟩,⟨⟨(R u15 Z525 15),Z6745,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1758,(R Z7401 u88 88),Z1758,Z1758⟩,(R u63 Z2811 63),(R (R Z4757 u32 32) u96 96)⟩,⟨⟨(R u79 Z746 79),Z6895,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2141,(R Z7565 u88 88),Z2141,Z2141⟩,(R u127 Z3051 127),(R (R Z5662 u32 32) u96 96)⟩,⟨⟨(R u22 Z1080 22),(R Z7041 u82 82),(R u22 Z1080 22),(R u22 Z1080 22)⟩,Z2347,Z3224,(R Z6104 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6128,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1085 22),(R Z7047 u82 82),(R u22 Z1085 22),(R u22 Z1085 22)⟩,Z2355,Z3229⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z6488,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u83 Z1381 83),(R Z7201 u82 82),(R u83 Z1381 83),(R u83 Z1381 83)⟩,(R Z2593 u82 82),Z3635⟩,⟨⟨(R u79 Z556 79),(R Z6752 u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z7410 u88 88),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u127 Z2837 127),(R (R Z4802 u32 32) u96 96)⟩,⟨⟨(R u79 Z751 79),(R (R Z6903 u82 82) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2146,Z7584,Z2146,Z2146⟩,(R u127 Z3063 127),(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6190 u82 82),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1171,(R Z7092 u88 88),Z1171,Z1171⟩,Z2393,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z346 79),Z6572,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z7219 u82 82),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u36 Z2667 36),Z3716⟩,⟨⟨(R u79 Z656 79),(R Z6793 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7489 u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u104 Z2891 104),(R (R Z5064 u38 38) u102 102)⟩,⟨⟨(R u83 Z948 83),Z6937,(R u83 Z948 83),(R u83 Z948 83)⟩,⟨(R u108 Z2177 108),Z7651,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3110,(R (R Z5799 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z6298,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R (R Z1283 u81 81) u90 90),Z7118,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R Z2477 u44 44),Z3321⟩,⟨⟨(R u1 Z424 1),Z6700,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1495,(R Z7245 u82 82),Z1495,Z1495⟩,(R u49 Z2706 49),Z3765⟩,⟨⟨Z705,Z6828,Z705,Z705⟩,⟨Z2029,(R Z7513 u88 88),Z2029,Z2029⟩,(R u113 Z2955 113),(R (R Z5264 u32 32) u96 96)⟩,⟨⟨Z984,Z6969,Z984,Z984⟩,⟨Z2241,Z7722,Z2241,Z2241⟩,(R u127 Z3163 127),Z5978⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6410,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1301 26),Z7162,(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u49 Z2542 49),Z3458⟩,⟨⟨(R u26 Z478 26),Z6730,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z7279 u82 82),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R Z2774 u38 38),Z3858⟩,⟨⟨Z721,Z6878,Z721,Z721⟩,⟨Z2110,(R Z7538 u88 88),Z2110,Z2110⟩,(R Z3013 u90 90),(R (R Z5462 u32 32) u96 96)⟩,⟨⟨Z1064,Z6998,Z1064,Z1064⟩,⟨Z2327,Z7794,Z2327,Z2327⟩,Z3213,(R Z6046 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6138,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u22 Z1089 22),(R Z7052 u82 82),(R u22 Z1089 22),(R u22 Z1089 22)⟩,(R Z2369 u38 38),(R u127 Z3248 127)⟩,⟨⟨Z300,Z6500,Z300,Z300⟩,⟨Z1394,(R (R Z7205 u82 82) u88 88),Z1394,Z1394⟩,(R u113 Z2623 113),Z3656⟩,⟨⟨(R (R u12 Z587 12) u44 44),(R Z6756 u82 82),(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨(R (R Z1812 u97 97) u100 100),Z7434,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u127 Z2847 127),(R (R Z4852 u32 32) u96 96)⟩,⟨⟨(R u79 Z757 79),(R Z6907 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2156,Z7604,Z2156,Z2156⟩,Z3082,(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6198 u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1185 22),Z7096,(R u22 Z1185 22),(R u22 Z1185 22)⟩,(R Z2400 u102 102),(R u63 Z3266 63)⟩,⟨⟨(R Z378 u40 40),Z6592,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1471,(R Z7226 u82 82),Z1471,Z1471⟩,Z2682,Z3733⟩,⟨⟨(R u79 Z660 79),(R Z6797 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7499 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u104 Z2902 104),(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102)⟩,⟨⟨(R u83 Z952 83),Z6945,(R u83 Z952 83),(R u83 Z952 83)⟩,⟨Z2187,Z7659,Z2187,Z2187⟩,(R u108 Z3114 108),(R (R Z5807 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z6336,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u26 Z1289 26),Z7128,(R u26 Z1289 26),(R u26 Z1289 26)⟩,(R u108 (R u104 Z2497 104) 108),Z3380⟩,⟨⟨(R u65 Z440 65),Z6708,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R Z7251 u82 82),Z1500,Z1500⟩,(R u113 Z2727 113),Z3813⟩,⟨⟨Z709,Z6837,Z709,Z709⟩,⟨(R u104 Z2076 104),(R Z7519 u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2965,(R (R Z5278 u38 38) u102 102)⟩,⟨⟨Z988,Z6973,Z988,Z988⟩,⟨(R u108 Z2280 108),Z7732,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3175,Z5990⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6418,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1305 26),Z7171,(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R u49 Z2546 49),Z3538⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z6735,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7288 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2801 u86 86),Z3864⟩,⟨⟨(R u15 Z731 15),Z6883,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2125,(R Z7554 u88 88),Z2125,Z2125⟩,(R Z3017 u90 90),(R (R Z5601 u32 32) u96 96)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z7026,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2338,Z7839,Z2338,Z2338⟩,Z3217,Z6060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6160,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1093 22),(R Z7082 u88 88),(R u22 Z1093 22),(R u22 Z1093 22)⟩,Z2377,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z328 79),Z6532,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u12 Z1404 12),(R (R Z7211 u82 82) u88 88),(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u113 Z2634 113),Z3668⟩,⟨⟨(R (R u12 Z591 12) u44 44),(R Z6763 u82 82),(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨(R Z1817 u97 97),Z7442,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2855,(R (R Z4869 u38 38) u102 102)⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z6913 u82 82),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u108 Z2164 108),Z7632,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3099,(R (R Z5735 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R Z6212 u82 82),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u22 Z1195 22),Z7105,(R u22 Z1195 22),(R u22 Z1195 22)⟩,(R u63 (R u15 Z2420 15) 63),(R u63 Z3272 63)⟩,⟨⟨Z390,Z6620,Z390,Z390⟩,⟨Z1481,(R Z7235 u82 82),Z1481,Z1481⟩,Z2691,Z3756⟩,⟨⟨Z689,(R Z6804 u88 88),Z689,Z689⟩,⟨(R Z2002 u40 40),(R Z7503 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u49 Z2921 49),(R (R Z5144 u32 32) u96 96)⟩,⟨⟨(R u83 (R Z964 u81 81) 83),(R Z6949 u88 88),(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨(R Z2214 u44 44),Z7686,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3119,Z5843⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6364 u88 88),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u26 Z1293 26),Z7136,(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u113 Z2525 113),Z3399⟩,⟨⟨(R u65 Z449 65),Z6716,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1508 22),(R Z7256 u82 82),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u113 Z2738 113),Z3828⟩,⟨⟨Z713,Z6845,Z713,Z713⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z7525 u88 88),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,Z2986,(R (R Z5283 u38 38) u102 102)⟩,⟨⟨(R u83 Z1004 83),Z6982,(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z7740,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3196,Z6000⟩⟩,⟨⟨⟨Z244,Z6450,Z244,Z244⟩,⟨(R Z1362 u19 19),(R Z7190 u82 82),(R Z1362 u19 19),(R Z1362 u19 19)⟩,(R u49 Z2550 49),Z3579⟩,⟨⟨Z512,Z6739,Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7292 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2805 u86 86) u102 102),Z3880⟩,⟨⟨(R u79 Z743 79),Z6888,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2134 u97 97),(R Z7562 u88 88),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u127 Z3045 127),(R (R Z5606 u32 32) u96 96)⟩,⟨⟨(R u22 Z1077 22),(R Z7038 u82 82),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2343,Z7850,Z2343,Z2343⟩,Z3221,Z6092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6178 u82 82) u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1153,(R Z7086 u88 88),Z1153,Z1153⟩,Z2384,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z340 79),Z6560,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1429,(R Z7215 u82 82),Z1429,Z1429⟩,(R u36 Z2655 36),Z3697⟩,⟨⟨(R u79 Z645 79),Z6784,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1834 36),Z7458,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z2883 u40 40),(R (R Z4874 u38 38) u102 102)⟩,⟨⟨(R u79 Z788 79),(R Z6932 u88 88),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z2173 108),Z7646,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3106,(R (R Z5747 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R Z6226 u82 82),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u26 Z1236 26),Z7112,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3295 127)⟩,⟨⟨(R Z400 u88 88),Z6672,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1491,(R Z7239 u82 82),Z1491,Z1491⟩,(R Z2697 u100 100),Z3761⟩,⟨⟨Z694,Z6820,Z694,Z694⟩,⟨(R u104 Z2009 104),(R Z7509 u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u113 Z2946 113),Z5166⟩,⟨⟨(R u83 (R Z969 u81 81) 83),(R Z6956 u88 88),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R u108 Z2223 108),Z7695,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3152 127),(R Z5962 u82 82)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z6392 u88 88),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u26 Z1297 26),Z7146,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u113 Z2531 113),Z3437⟩,⟨⟨Z459,Z6722,Z459,Z459⟩,⟨Z1536,(R Z7266 u82 82),Z1536,Z1536⟩,(R u113 Z2745 113),Z3832⟩,⟨⟨Z717,Z6855,Z717,Z717⟩,⟨Z2084,(R Z7530 u88 88),Z2084,Z2084⟩,Z3002,(R (R Z5456 u32 32) u96 96)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z6989,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2300,Z7763,Z2300,Z2300⟩,Z3209,Z6026⟩⟩,⟨⟨⟨Z275,Z6458,Z275,Z275⟩,⟨Z1370,(R Z7196 u82 82),Z1370,Z1370⟩,(R u113 Z2570 113),Z3613⟩,⟨⟨(R u15 Z531 15),Z6747,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z7402 u88 88),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,(R u63 Z2814 63),(R (R Z4759 u38 38) u102 102)⟩,⟨⟨(R u79 Z747 79),Z6897,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2142,(R Z7566 u88 88),Z2142,Z2142⟩,(R u127 Z3056 127),(R (R Z5673 u38 38) u102 102)⟩,⟨⟨(R u22 Z1081 22),(R Z7042 u82 82),(R u22 Z1081 22),(R u22 Z1081 22)⟩,Z2348,Z3225,(R Z6116 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25969 ok25969)
