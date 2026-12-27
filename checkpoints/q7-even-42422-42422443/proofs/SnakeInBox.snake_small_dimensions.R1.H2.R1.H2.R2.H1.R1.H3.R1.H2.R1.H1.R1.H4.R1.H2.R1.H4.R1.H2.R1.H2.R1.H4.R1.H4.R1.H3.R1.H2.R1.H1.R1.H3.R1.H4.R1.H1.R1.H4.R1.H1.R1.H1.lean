import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s29359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 891803992664358950) (lf 57349)) (node (lf 1564815) (lf 1116971880478736400) (lf 1564815) (lf 1564815)) (node (lf 1053962173398212802) (lf 1117010363385823304) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974501) (lf 111057654505546) (lf 1974501) (lf 1974501))) (node (node (lf 79791760605869320014209030) (lf 3506559) (lf 7305793462074738245692) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 756690504137375772) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361377491) (lf 105012487716872) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513108) (lf 846751500763267080) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 26940249612301) (lf 105564794544174) (lf 26940249612301) (lf 26940249612301)) (node (lf 8929061901273685835922) (lf 981890283158061096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 81370840555540) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 945832893065068556) (lf 2105583) (lf 2105583))) (node (node (lf 10330428896601853558792) (lf 1080983768276009050) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516151) (lf 8265069186607118663734) (lf 516151) (lf 516151)) (node (lf 942187) (lf 115455096930352) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 1098959680724140052) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1204363) (lf 3490139) (lf 108856349229104) (lf 1204363)) (node (lf 303139) (lf 8855446040869469945872) (lf 303139) (lf 303139)) (node (lf 1495245658788495372) (lf 8265105228598277226574) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16040911023) (lf 120953259155548) (lf 16040911023) (lf 16040911023))) (node (node (lf 80396297311661228071944203) (lf 1008895936393117712) (lf 945863679390908484) (lf 80396297311661228071944203)) (node (lf 10994736881380117200906) (lf 927847086824210460) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132995510293) (lf 1098953083654496264) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 7453331357280361742344) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1812111379) (lf 927848738104918074) (lf 1812111379) (lf 1812111379)) (node (lf 855784546461073558) (lf 8265123222106065813544) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321749) (lf 111057050353700) (lf 6510321749) (lf 6510321749)) (node (lf 8658034801) (lf 882782499758440460) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 1080943082922508304) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 1116994970222919738) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 105015306682418) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 5369102372) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 111057654333488) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 105564793585688) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092016033906830) (lf 8265123247394833252438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 666607514057605128) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 119859854393368) (lf 990902974870585418) (lf 9887580933094851559428)) (node (lf 91277957943850287122169870) (lf 8265069172313467502620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206597) (lf 909832137485139980) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980598971) (lf 990866690986868744) (lf 16980598971) (lf 16980598971))) (node (node (lf 46730922074131) (lf 119859855229018) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001394393267) (lf 927847088032170030) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218709) (lf 882796792805621798) (lf 139103322218709) (lf 139103322218709)) (node (lf 3219847) (lf 846758097832935444) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230805) (lf 9150341744470226436112) (lf 121506572230805) (lf 121506572230805)) (node (lf 98530627489893313900199942) (lf 1117005970171428942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 990895278490615868) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 107759119400996) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 3408249) (lf 990899676335603768) (lf 11208302727)) (node (lf 1384489) (lf 123151745351704) (lf 1384489) (lf 1384489)) (node (lf 62128917192777) (lf 105014501302310) (lf 62128917192777) (lf 62128917192777)) (node (lf 13724936101522781798484) (lf 990866690986508296) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301985295) (lf 1116999920441557020) (lf 5301985295) (lf 5301985295)) (node (lf 11216124826914795094032) (lf 8855220874082240544808) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16711950549) (lf 105013292957716) (lf 16711950549) (lf 16711950549)) (node (lf 17249050869) (lf 9002677717688710758412) (lf 17249050869) (lf 17249050869))) (node (node (lf 1677910023) (lf 131952334995528) (lf 1677910023) (lf 1677910023)) (node (lf 16980091067) (lf 9150666020136072118318) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 945860936517435434) (lf 1827031) (lf 1827031)) (node (lf 3195157) (lf 81370840236052) (lf 3195157) (lf 3195157))) (node (node (lf 270351) (lf 837748700360425488) (lf 270351) (lf 270351)) (node (lf 44535120453641) (lf 1117015865776078944) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751456828358694338600) (lf 1098986074036666436) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260743) (lf 91263223595046) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3195219) (lf 990883184466690086) (lf 155655)) (node (lf 2214830097) (lf 8265069165716397735952) (lf 2214830097) (lf 2214830097)) (node (lf 5436432453) (lf 1117012562409111624) (lf 5436432453) (lf 5436432453)) (node (lf 1957999) (lf 115455096930384) (lf 1957999) (lf 1957999))) (node (node (lf 756683911430455428) (lf 756683906732064784) (lf 891816087292264508) (lf 756683911430455428)) (node (lf 57728185999369) (lf 8264898035527627112476) (lf 57728185999369) (lf 57728185999369)) (node (lf 8043744303020015894674) (lf 891817738707189768) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130803) (lf 990866690986606600) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907356971112272592904) (lf 1116988376039227438) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443220117) (lf 1135012670488936488) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956933029675162) (lf 105014769303588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 882782497342423052) (lf 2056431) (lf 2056431))) (node (node (lf 1946378259) (lf 1117015865977405536) (lf 1946378259) (lf 1946378259)) (node (lf 1564855) (lf 9298167919530025418806) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 6980100144) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 91263223513124) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3375457) (lf 6979780656) (lf 1597587)) (node (lf 1368227) (lf 756690501989793816) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 8265123242996786741326) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856913457) (lf 134148204068959) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624254603) (lf 1116999919636250640) (lf 990899677141106756) (lf 13624254603)) (node (lf 12550758539) (lf 1080969474155085852) (lf 12550758539) (lf 12550758539)) (node (lf 14295916741) (lf 76972189581324) (lf 14295916741) (lf 14295916741)) (node (lf 16712130805) (lf 846751503716155400) (lf 16712130805) (lf 16712130805))) (node (node (lf 10134659219) (lf 1135014320964337722) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9298167911833444024360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 115455096930340) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050865) (lf 8117477196528920117260) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 702640711539064848) (lf 1286173) (lf 1286173)) (node (lf 5704851525) (lf 116561118134344) (lf 5704851525) (lf 5704851525)) (node (lf 7047258149) (lf 107758515421240) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 103358120001572) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 134148203872304) (lf 10000375941)) (node (lf 96218610196615) (lf 105565598990360) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436465169) (lf 9298167937122211463254) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 7453151213295266594824) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720901) (lf 756694358065217564) (lf 115455700910160) (lf 86321394720901)) (node (lf 131403384971431) (lf 9298113862040845713436) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 945860934504169484) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 9003001974662858768392) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981046451145187346) (lf 131954483134576) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9224227824150619963546) (lf 1008911881324986414) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520916) (lf 990896932522786854) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3482023) (lf 1098959680723779604) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682637) (lf 864786795630805008) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 1080980471687282772) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 891820484734795844) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 111056043720740) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 990900775847247928) (lf 11208417415)) (node (lf 57727112241189) (lf 981897974504865816) (lf 57727112241189) (lf 57727112241189)) (node (lf 101553901350691461298454544) (lf 115461539487826) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 139104664576213) (lf 747672308692598792) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892722831) (lf 105564390883363) (lf 13892722831) (lf 13892722831)) (node (lf 63225878470707) (lf 7896026211044618059816) (lf 63225878470707) (lf 63225878470707)) (node (lf 16644833494) (lf 882810540257738772) (lf 16644833494) (lf 16644833494)) (node (lf 16980549821) (lf 909804095509135372) (lf 16980549821) (lf 16980549821))) (node (node (lf 5838921751) (lf 1080977171206242382) (lf 5838921751) (lf 5838921751)) (node (lf 1581245) (lf 105565330669622) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600452128) (lf 1098983323848310826) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408153) (lf 7453331363877431509012) (lf 3408153) (lf 3408153))) (node (node (lf 188431) (lf 954868683783176208) (lf 188431) (lf 188431)) (node (lf 57729259970569) (lf 1135043458425127032) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 108858027147334) (lf 7181262891) (lf 7181262891)) (node (lf 3457353) (lf 91264834207782) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 882798990822244394) (lf 1138821)) (node (lf 6509830161) (lf 8043735258429244735504) (lf 6509830161) (lf 6509830161)) (node (lf 5033730061) (lf 1135030259721961544) (lf 5033730061) (lf 5033730061)) (node (lf 7449731119) (lf 134148203995216) (lf 7449731119) (lf 7449731119))) (node (node (lf 92368641532038) (lf 105564056190992) (lf 1098981670956892220) (lf 92368641532038)) (node (lf 11342758024) (lf 864786796436111388) (lf 11342758024) (lf 11342758024)) (node (lf 1744981) (lf 945830694914506760) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 846751500763332616) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520417976457) (lf 107215270101046) (lf 88520417976457) (lf 88520417976457)) (node (lf 134153036513428) (lf 1080956277062434856) (lf 134153036513428) (lf 134153036513428)) (node (lf 6510321755) (lf 97862910623780) (lf 6510321755) (lf 6510321755)) (node (lf 2023615) (lf 990868890009927692) (lf 2023615) (lf 2023615))) (node (node (lf 6107127827) (lf 1135039060579942512) (lf 6107127827) (lf 6107127827)) (node (lf 1153027620231151776) (lf 963875885856505914) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990887) (lf 882810542271004722) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 990883183660941348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 909834881834975280) (lf 1409359877)) (node (lf 1315106069458231330) (lf 1134992876326060056) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405532717255) (lf 9150593980134220103758) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991730552880) (lf 6936606350433440595976) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13624369291) (lf 107214597963800) (lf 990900775847329862) (lf 13624369291)) (node (lf 1548459) (lf 963856087936204828) (lf 1548459) (lf 1548459)) (node (lf 121510330785941) (lf 76972189679628) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615723) (lf 882780300735184904) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013723795) (lf 113262583898190) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 6863008546213539004462) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369885) (lf 6980100132) (lf 8389369885) (lf 8389369885)) (node (lf 17249018081) (lf 76972793921548) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237020685) (lf 9297861653864642740240) (lf 51129237020685) (lf 51129237020685)) (node (lf 125357547602052) (lf 131954281152584) (lf 125357547602052) (lf 125357547602052)) (node (lf 2007269) (lf 120959097602104) (lf 2007269) (lf 2007269)) (node (lf 3227955) (lf 6979780644) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1105927) (lf 3506545) (lf 882803388868755506) (lf 1105927)) (node (lf 100617059360903) (lf 116561118134296) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750412305) (lf 9298167939321234718810) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 747672307484622856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 702640716170477700) (lf 105564056289308) (lf 990907373722501202) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 9298140883638609985564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650899) (lf 105012756545548) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227619420) (lf 666609714423037964) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537312403) (lf 138551351337084) (lf 10537312403) (lf 10537312403)) (node (lf 173726931304476) (lf 1008901980485648430) (lf 173726931304476) (lf 173726931304476)) (node (lf 1135030266232471708) (lf 1098969576328912934) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3522827) (lf 81369229557780) (lf 3522827) (lf 3522827))) (node (node (lf 121508719730837) (lf 8855220860888101011472) (lf 121508719730837) (lf 121508719730837)) (node (lf 963883583311200390) (lf 1008923977160851542) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273269289) (lf 107764957970500) (lf 57731273269289) (lf 57731273269289)) (node (lf 3547567) (lf 6979977252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3391869) (lf 115454224498744) (lf 1122313)) (node (lf 31338833174537) (lf 1008923970718318616) (lf 31338833174537) (lf 31338833174537)) (node (lf 102157552558725185994768402) (lf 860268901815189512) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028053) (lf 747672310303211528) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892706439) (lf 927848736896958504) (lf 13892706439) (lf 13892706439)) (node (lf 12550856883) (lf 864793394311282728) (lf 12550856883) (lf 12550856883)) (node (lf 67626206978123) (lf 909832138022010900) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056879) (lf 747674507178983436) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 1008922875703066708) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 1008911881861857334) (lf 16980123837) (lf 16980123837)) (node (lf 17248821469) (lf 105015977410608) (lf 17248821469) (lf 17248821469)) (node (lf 3522841) (lf 882786896194338836) (lf 3522841) (lf 3522841))) (node (node (lf 1319063) (lf 1080969473349779472) (lf 1319063) (lf 1319063)) (node (lf 6107553867) (lf 1008919572671742024) (lf 6107553867) (lf 6107553867)) (node (lf 1925323) (lf 108864469794886) (lf 1925323) (lf 1925323)) (node (lf 3391821) (lf 846767993437749286) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1098971775352242218) (lf 1138823)) (node (lf 12953329809) (lf 9298122862643030704144) (lf 12953329809) (lf 12953329809)) (node (lf 6241787917) (lf 7896161339924160348238) (lf 6241787917) (lf 6241787917)) (node (lf 16175194287) (lf 115455701016658) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033271307) (lf 927848735286345744) (lf 909834882237677636) (lf 5033271307)) (node (lf 32438747488267) (lf 819740898920677404) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135158341) (lf 105012488110088) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 990866690986672136) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970662170764) (lf 105565598990371) (lf 87970662170764) (lf 87970662170764)) (node (lf 30239992635415) (lf 8043735271623384268840) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 107758515421220) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 7305793435686459179020) (lf 2105473) (lf 2105473))) (node (node (lf 12550643867) (lf 105562780139536) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 1135012671696896058) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 105015306485810) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 97859890708516) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 108857020432432) (lf 2483134469)) (node (lf 1368103) (lf 105564390883352) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 8855419056655101018196) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 7748263089678137262088) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140957195) (lf 13086818328) (lf 990900776652734534) (lf 1140957195)) (node (lf 1433647) (lf 1116978477548503068) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 882810539720867852) (lf 14832803989) (lf 14832803989)) (node (lf 8255135803) (lf 891787499989942280) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 116561320345684) (lf 14161436819) (lf 14161436819)) (node (lf 33539064422427) (lf 864793394713935918) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890977949) (lf 860285396503117862) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248821441) (lf 990868890815528972) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127537679366701088780) (lf 864783497095872528) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47834058006599) (lf 963883582840553550) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 891817742196850748) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 891820483057057828) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3309941) (lf 891820483057057848) (lf 4764852231)) (node (lf 8486322024707362447522) (lf 136352327729176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436416017) (lf 9298240000213807661152) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 846751500763168776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 981891931620196380) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688721) (lf 6862972514117985091624) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798001593970114710) (lf 105013292859412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025498824769596) (lf 666609716033650700) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14295408773) (lf 116561319460936) (lf 14295408773) (lf 14295408773)) (node (lf 12953559227) (lf 8265069182209072152622) (lf 12953559227) (lf 12953559227)) (node (lf 778327) (lf 891817740988891178) (lf 778327) (lf 778327)) (node (lf 3408145) (lf 909808493555810324) (lf 3408145) (lf 3408145))) (node (node (lf 8117414157133615939724) (lf 819734301850910736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120453701) (lf 1080983770222166106) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 990899682979577924) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293509) (lf 1098999263142838308) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 990907372917112888) (lf 40134926082057)) (node (lf 26940786647049) (lf 1135030259721961496) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410953392339) (lf 860280996443275272) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461525) (lf 765686708812726280) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175854093) (lf 1080971124227833896) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308986035) (lf 105564391145512) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 945837291984273428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974943) (lf 76969572433932) (lf 974943) (lf 974943))) (node (node (lf 31337759285257) (lf 1080981571400237142) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091037) (lf 981884780365283382) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 5369225264) (lf 876645) (lf 876645)) (node (lf 3473693) (lf 9002902902068126203924) (lf 3473693) (lf 3473693))) (node (node (lf 1269903) (lf 963849490866438160) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 1008922871206674504) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 111063492853834) (lf 16846250187) (lf 16846250187)) (node (lf 3440975) (lf 846767994779959334) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 8117477210822571278374) (lf 155653)) (node (lf 8191210140627507527822) (lf 1134986279256653840) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 981897982089117834) (lf 1135024762163740744) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2072817) (lf 1098989372571549770) (lf 2072817) (lf 2072817))) (node (node (lf 79791760605869320014209028) (lf 3539327) (lf 882808886426894396) (lf 79791760605869320014209028)) (node (lf 31339370061833) (lf 7600815248872875294748) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605092909203) (lf 860290892048072712) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 882780298319101960) (lf 8121147479) (lf 8121147479))) (node (node (lf 44533509398541) (lf 107215270035502) (lf 44533509398541) (lf 44533509398541)) (node (lf 12685041813) (lf 1008911880922333224) (lf 12685041813) (lf 12685041813)) (node (lf 138003407855819) (lf 1098983322371915796) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 990868890009862156) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345598984) (lf 1080983770423492698) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516143) (lf 8265096208204882935862) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 120959097602096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 8117513229723985657876) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335435) (lf 3539291) (lf 111055640920112) (lf 1335435)) (node (lf 319523) (lf 9298167898639304491024) (lf 319523) (lf 319523)) (node (lf 1495245659191148556) (lf 8855401038958056620110) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16040714415) (lf 1098999268176199772) (lf 16040714415) (lf 16040714415))) (node (node (lf 9597722763) (lf 1008913528579162128) (lf 990899676335702084) (lf 9597722763)) (node (lf 12550791339) (lf 954868684588482588) (lf 12550791339) (lf 12550791339)) (node (lf 64327135043605) (lf 860268902083624972) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621024313) (lf 846751502105542664) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3422724115) (lf 981891933633462330) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 9298140890235679752232) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332555767837) (lf 12818448420) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034785) (lf 891789697402585100) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 6198808649475800924176) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 8265105217603160948794) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1098976173398679602) (lf 1876069) (lf 1876069)) (node (lf 3522863) (lf 120952453464100) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 115454224498736) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 95662343831576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465225) (lf 8855419057754612645974) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 666607515399782408) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720907) (lf 123158389325848) (lf 111057654382666) (lf 86321394720907)) (node (lf 91277957943850287122137102) (lf 8855364982673246896156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206549) (lf 909804096918732812) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315739) (lf 74773770665992) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944596496389) (lf 123158188548192) (lf 15944596496389) (lf 15944596496389)) (node (lf 7010609527555859234970) (lf 954868685796442158) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890928797) (lf 909832139229970470) (lf 123709890928797) (lf 123709890928797)) (node (lf 3260675) (lf 945837291111481364) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 9297915697060171284496) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 1135020368680943694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 105015977771068) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 108857020432420) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 107759119401016) (lf 13355786375)) (node (lf 26940786663461) (lf 131948912115736) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750363153) (lf 105015306608690) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936103172250566740) (lf 74773770305544) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9731956875) (lf 1135014318951071772) (lf 9731956875) (lf 9731956875)) (node (lf 1369155862660448272) (lf 9150368779262130241576) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 15034138836) (lf 860285395295158292) (lf 15034138836) (lf 15034138836)) (node (lf 17249050845) (lf 76969035464716) (lf 17249050845) (lf 17249050845))) (node (node (lf 3691192343) (lf 963883583041880142) (lf 3691192343) (lf 3691192343)) (node (lf 12685107357) (lf 9298239972726016966702) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 990896932791222314) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 1098959680723943444) (lf 3277077) (lf 3277077))) (node (node (lf 778273) (lf 8855274904083629555728) (lf 778273) (lf 778273)) (node (lf 57729259986953) (lf 1135030264285593696) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1098986069003329604) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 846767993437683750) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3227987) (lf 1098969576328986662) (lf 155659)) (node (lf 6509830173) (lf 8855364976076177129488) (lf 6509830173) (lf 6509830173)) (node (lf 6241787979) (lf 1135026961187029064) (lf 6241787979) (lf 6241787979)) (node (lf 7584211023) (lf 120952655151184) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174032212100) (lf 783715955024183312) (lf 909830485801779260) (lf 79174032212100)) (node (lf 11342758024) (lf 8855193845887406506012) (lf 11342758024) (lf 11342758024)) (node (lf 8929188018558074372242) (lf 909832137216704520) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 74773770403848) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907429036952849072140) (lf 1135002774548742190) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12617924756) (lf 927833887450136616) (lf 12617924756) (lf 12617924756)) (node (lf 9224371956933029609626) (lf 12818186276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 909804095509299212) (lf 2056383) (lf 2056383))) (node (node (lf 1946378251) (lf 1135030262339436640) (lf 1946378251) (lf 1946378251)) (node (lf 1564847) (lf 105565599105082) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 134153237332016) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 846767993437601828) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 103359462211632) (lf 7158066364012550996100)) (node (lf 1400995) (lf 105563585478680) (lf 1400995) (lf 1400995)) (node (lf 100948774286038799349235726) (lf 8855419053356566134862) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129454063665) (lf 5460866824533992112136) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476787339) (lf 1135014318145765392) (lf 1098986069003403332) (lf 11476787339)) (node (lf 15772115115) (lf 1116998271174115356) (lf 15772115115) (lf 15772115115)) (node (lf 16443416787) (lf 860278797688422412) (lf 16443416787) (lf 16443416787)) (node (lf 17249018101) (lf 9002857859474782650376) (lf 17249018101) (lf 17249018101))) (node (node (lf 10403094675) (lf 12886237256) (lf 10403094675) (lf 10403094675)) (node (lf 31339772715033) (lf 9150666016837537234984) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369941) (lf 120959097602084) (lf 8389369941) (lf 8389369941)) (node (lf 17249050849) (lf 909804097522712588) (lf 17249050849) (lf 17249050849))) (node (node (lf 15944730714125) (lf 7895909104260166680592) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 117660629778504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 108864469516344) (lf 7852564549) (lf 7852564549)) (node (lf 3326257) (lf 107756703383588) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 990907372917112880) (lf 13221601413)) (node (lf 127005338443943) (lf 102259413696536) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412361) (lf 9298239994716249522262) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 666607517010395144) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940485) (lf 878294296783290396) (lf 120953259130960) (lf 9731940485)) (node (lf 855780147877691534) (lf 8265105201110486532124) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672278) (lf 945832893937762316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 1098953083654569992) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981044251920580612) (lf 136352328081528) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 1080969475363045422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008927827197329564) (lf 990883183862710310) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211529) (lf 9002758786880050085908) (lf 3211529) (lf 3211529))) (node (node (lf 121508719763613) (lf 783705504831881232) (lf 121508719763613) (lf 121508719763613)) (node (lf 118211393151111) (lf 1117009268706312276) (lf 118211393151111) (lf 118211393151111)) (node (lf 1108016365720617126) (lf 909834889686761540) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522875) (lf 111057654333476) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 108858631045176) (lf 13355901063)) (node (lf 31339370061863) (lf 1008919572671741976) (lf 31339370061863) (lf 31339370061863)) (node (lf 1728595) (lf 12818645087) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 6936723444023752441864) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222795) (lf 105564391890984) (lf 11745222795) (lf 11745222795)) (node (lf 11289668611578869858322) (lf 8264961092519480180776) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16644833492) (lf 882786897200971796) (lf 16644833492) (lf 16644833492)) (node (lf 139104664395965) (lf 76971182948364) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12282159251) (lf 1080977173353726030) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 927847088569040950) (lf 12953559197) (lf 12953559197)) (node (lf 12987084341976450695200) (lf 1098971775352168490) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3424537) (lf 846758099175309332) (lf 3424537) (lf 3424537))) (node (node (lf 778263) (lf 963875883037933584) (lf 778263) (lf 778263)) (node (lf 57729796874249) (lf 954876376337989704) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355992209000575352874) (lf 945864786217418822) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3162443) (lf 990883183661023270) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 891806190077001770) (lf 1204357)) (node (lf 10805813393) (lf 8043744265628499492880) (lf 10805813393) (lf 10805813393)) (node (lf 6241738765) (lf 1117024657037197384) (lf 6241738765) (lf 6241738765)) (node (lf 16175194347) (lf 990907379560972370) (lf 16175194347) (lf 16175194347))) (node (node (lf 92368641532036) (lf 107215269789712) (lf 891820483728162884) (lf 92368641532036)) (node (lf 11342758024) (lf 783712101901647900) (lf 11342758024) (lf 11342758024)) (node (lf 51132995625029) (lf 990866690986729480) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 882780298319167496) (lf 16577880247) (lf 16577880247))) (node (node (lf 720655664502898824) (lf 927848737836482614) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16376103060) (lf 1134999473396187176) (lf 16376103060) (lf 16376103060)) (node (lf 68725987057755) (lf 12818251812) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 1098955282677432332) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 702640708586242064) (lf 6107389979) (lf 6107389979)) (node (lf 140750441922720) (lf 1008911882130292794) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892547) (lf 882803389875388466) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 91266444738596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 107757508788272) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 783718697226534936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113813078204559) (lf 9298167932724164952142) (lf 113813078204559) (lf 113813078204559)) (node (lf 17181843694) (lf 7231754255613330292744) (lf 17181843694) (lf 17181843694))) (node (node (lf 13624500363) (lf 107214866432024) (lf 108858631127110) (lf 13624500363)) (node (lf 1400973) (lf 981870486714122268) (lf 1400973) (lf 1400973)) (node (lf 134704470319253) (lf 860285394758287372) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615707) (lf 7453376393276635529224) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 113262785462350) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058262908968) (lf 864791195690647598) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 105181121531399715726983196) (lf 134153237332004) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249018049) (lf 1098955282677628940) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569877) (lf 6420223621556246741008) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026937276495052932) (lf 136352327729224) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876165) (lf 12818645048) (lf 1876165) (lf 1876165)) (node (lf 3277107) (lf 103359462211620) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3539313) (lf 891816085010481208) (lf 2617319431)) (node (lf 127005875364007) (lf 119859653066776) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434513) (lf 9150666044325327929434) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 765686706262540296) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 107215269888028) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 9150593952646429409308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134423) (lf 76972794044428) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025499227619388) (lf 6936642381429482881036) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14295408787) (lf 138551351017539) (lf 14295408787) (lf 14295408787)) (node (lf 173731159187514) (lf 1080959575597318190) (lf 173731159187514) (lf 173731159187514)) (node (lf 1826911) (lf 860290894329774122) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 990873288056373268) (lf 3244301) (lf 3244301))) (node (node (lf 6936696433977169445004) (lf 9150368766067990708240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035941177349128326) (lf 1080981571198910550) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642341) (lf 107758515519556) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178821) (lf 990907372917112868) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 120952453726264) (lf 22541666230281)) (node (lf 57728185999399) (lf 1080981565829988376) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438002440724053245970) (lf 666607518017028104) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980582645) (lf 8117315064743311228936) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892968591) (lf 1008898686447255592) (lf 13892968591) (lf 13892968591)) (node (lf 12282388627) (lf 837761894499958824) (lf 12282388627) (lf 12282388627)) (node (lf 51133398212635) (lf 909808494965243924) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056863) (lf 747674509326467084) (lf 1056863) (lf 1056863))) (node (node (lf 14429905047) (lf 1008922877850550356) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472861) (lf 1080969475899916342) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101304993) (lf 107764957872176) (lf 15101304993) (lf 15101304993)) (node (lf 3375389) (lf 9002893894868871446548) (lf 3375389) (lf 3375389))) (node (node (lf 1319055) (lf 1116998270368808976) (lf 1319055) (lf 1319055)) (node (lf 7181295691) (lf 1080977167783411784) (lf 7181295691) (lf 7181295691)) (node (lf 1925291) (lf 108858631249990) (lf 1925291) (lf 1925291)) (node (lf 3457357) (lf 882796790993584166) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 97861903990832) (lf 1204359)) (node (lf 15100813457) (lf 8265123208911926280208) (lf 15100813457) (lf 15100813457)) (node (lf 6241689613) (lf 8043735292514105196622) (lf 6241689613) (lf 6241689613)) (node (lf 16040943823) (lf 1098993770618060882) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033287691) (lf 954852740864573456) (lf 7748542345840383574084) (lf 5033287691)) (node (lf 58827831861259) (lf 8043600157037493141532) (lf 58827831861259) (lf 58827831861259)) (node (lf 46734814781461) (lf 74773770788872) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 74773770469384) (lf 2039929) (lf 2039929))) (node (node (lf 87970662170760) (lf 105565599850554) (lf 87970662170760) (lf 87970662170760)) (node (lf 93696104730989123407855638) (lf 8265096200508301541416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 108864469516324) (lf 8389369947) (lf 8389369947)) (node (lf 8658067577) (lf 7453367388276404027404) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698127515) (lf 79169669234704) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 963872580610621498) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 97862910869554) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 3758489636) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 108858631045168) (lf 4630618117)) (node (lf 30239724216359) (lf 92363808899096) (lf 30239724216359) (lf 30239724216359)) (node (lf 999912930287337614) (lf 9150566961834990714964) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 8117197971152999383048) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946263563) (lf 113262784528408) (lf 9003002008747719229510) (lf 1946263563)) (node (lf 26941189349415) (lf 7822347314543632957468) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416773) (lf 882782499154460684) (lf 16443416773) (lf 16443416773)) (node (lf 16980599027) (lf 909801898499457032) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 117660630409302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 837765193034842158) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 105014500982822) (lf 139103053766869) (lf 139103053766869)) (node (lf 9482761497348356702400) (lf 9003001976861882023948) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 85837127663781805736280084) (lf 756683907067609104) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 43435608825863) (lf 981897981350068302) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274535) (lf 103360469008444) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 909834881834975268) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3342709) (lf 909834881834975288) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 138551351017496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7584096337) (lf 9298276029010826690656) (lf 7584096337) (lf 7584096337)) (node (lf 13724936103172250681444) (lf 882780298319003656) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 1008895937198424092) (lf 5301739535) (lf 5301739535)) (node (lf 62125695639569) (lf 864786797241417768) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101255893) (lf 81370236092436) (lf 15101255893) (lf 15101255893)) (node (lf 16980599029) (lf 7748299120674179547148) (lf 16980599029) (lf 16980599029))) (node (node (lf 954848892909928580) (lf 117658683621448) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559227) (lf 8855364992568851546158) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 909832139498405930) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 81369229623316) (lf 3457297) (lf 3457297))) (node (node (lf 8117414155484147122316) (lf 8043600150440423374864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 1117012567241195610) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 990899676537126980) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342661) (lf 134148204068900) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 1098993765584617528) (lf 79790579942186610048679940)) (node (lf 57727649128485) (lf 6420223628153316507676) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605092925651) (lf 105012487651336) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549861) (lf 9002776794681489833992) (lf 16980549861) (lf 16980549861))) (node (node (lf 26939175854089) (lf 1134999476013858856) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308920467) (lf 927847087629516840) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357895706) (lf 990896931314827284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 882782497342357516) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84626873552489231146975240) (lf 1135024766928781398) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091037) (lf 1008906378532159542) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 12818448432) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 9002920916466635718676) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 981863889644355600) (lf 1564827) (lf 1564827)) (node (lf 129207314800843) (lf 1080980466318344264) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 111057050402890) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 8117414160427787976742) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 91266445082662) (lf 286725)) (node (lf 1318945) (lf 7822347307946563190800) (lf 1318945) (lf 1318945)) (node (lf 1053955576127045770) (lf 1008926169741606984) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2072805) (lf 1098989367538212938) (lf 2072805) (lf 2072805))) (node (node (lf 92918464454791) (lf 13087801379) (lf 882808888037507132) (lf 92918464454791)) (node (lf 57728186064937) (lf 7822176177757792567324) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605361344659) (lf 882810539452432392) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147447) (lf 909801896485978120) (lf 8121147447) (lf 8121147447))) (node (node (lf 44533509398537) (lf 1008901984982138926) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443220147) (lf 1080969474960392232) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956933029675210) (lf 1098959680724262932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 76972793659404) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345582600) (lf 1080987066810892384) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1581247) (lf 8265123229802647207990) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 120952655151152) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 1098959680724336660) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3342685) (lf 5369167920) (lf 1597579)) (node (lf 352291) (lf 9150666003643397701648) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 9150548944137946316878) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 1098999263142862940) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403029131) (lf 1080953530431176720) (lf 107759119499332) (lf 10403029131)) (node (lf 11745452171) (lf 963875883843239964) (lf 11745452171) (lf 11745452171)) (node (lf 12544308438262509764628) (lf 666609717040283660) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872528070710259515448) (lf 7748479262460251439112) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 1008913531397734458) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220161174) (lf 8855446054063609479208) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389402717) (lf 6375997476) (lf 8389402717) (lf 8389402717)) (node (lf 8657969249) (lf 891789699013197836) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 6420169578360718196752) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 9150566947541339553850) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 105015977410616) (lf 7852597349) (lf 7852597349)) (node (lf 3178801) (lf 6979715108) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 120952453726256) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 1080959575597105176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510223439) (lf 8855446079352376918102) (lf 6510223439) (lf 6510223439)) (node (lf 16846332147) (lf 6936642379230459625480) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940491) (lf 131954482479128) (lf 1098989367538090058) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 9150512887853136592924) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470204565) (lf 76971183169548) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250203) (lf 8117513223126915891208) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 123158390112352) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 963875885051199534) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218653) (lf 105014501179430) (lf 139103322218653) (lf 139103322218653)) (node (lf 3285391) (lf 990873288056274964) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730843) (lf 6715398548333900709904) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821732469624815622) (lf 981901279884951636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1098981670956818492) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 945864778902454308) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 1098986069003108408) (lf 11208351879)) (node (lf 31338833174565) (lf 138546787188760) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843385361) (lf 12818571320) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104933028083) (lf 1098953083654012936) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956871) (lf 837761900606865448) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 9297942731852075089960) (lf 1466419) (lf 1466419)) (node (lf 136354475983060) (lf 860290892853379092) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249050813) (lf 76969572335628) (lf 17249050813) (lf 17249050813))) (node (node (lf 5838675991) (lf 1008919577168183374) (lf 5838675991) (lf 5838675991)) (node (lf 16980091067) (lf 864793395250806838) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 990885382885965866) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 7231970434992514236436) (lf 3293461) (lf 3293461))) (node (node (lf 221199) (lf 105562780532752) (lf 221199) (lf 221199)) (node (lf 57729796874309) (lf 1117024661869101168) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 909835989198389318) (lf 7449960491) (lf 7449960491)) (node (lf 3342663) (lf 891803990382477350) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 1098971775351783466) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 9298086833846011674640) (lf 2214797329) (lf 2214797329)) (node (lf 5436432397) (lf 1080987063388209224) (lf 5436432397) (lf 5436432397)) (node (lf 7584210991) (lf 6980100176) (lf 7584210991) (lf 7584210991))) (node (node (lf 756683911430455428) (lf 878301992559493136) (lf 103361072988220) (lf 756683911430455428)) (node (lf 1384614) (lf 9150341751067296202780) (lf 1384614) (lf 1384614)) (node (lf 8929206032956583854226) (lf 105012487913480) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 1098953083654111240) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907429036952849072136) (lf 878304194132918326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16376103090) (lf 954855485617012776) (lf 16376103090) (lf 16376103090)) (node (lf 9224371956382669815962) (lf 6375735332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 76971183112204) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 1135030264486920288) (lf 3959660571) (lf 3959660571)) (node (lf 106115624304800) (lf 927847088837476410) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876131) (lf 134148203995184) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 882796790993436708) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3440993) (lf 103361072824368) (lf 1089541)) (node (lf 1466531) (lf 85766739034136) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 9298140911126400680014) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323209296) (lf 630578717038575624) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13624270987) (lf 107212852920344) (lf 909835981749305414) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 1135012669683630108) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916693) (lf 860280996711710732) (lf 14295916693) (lf 14295916693)) (node (lf 140754200477940) (lf 7305793433487435923464) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013707411) (lf 12885491779) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 9298239969427482083368) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241820701) (lf 120952655151140) (lf 6241820701) (lf 6241820701)) (node (lf 17249050817) (lf 945832893065330700) (lf 17249050817) (lf 17249050817))) (node (node (lf 18143888187405) (lf 8264843985735028801552) (lf 18143888187405) (lf 18143888187405)) (node (lf 125358554259650) (lf 119859653066824) (lf 125358554259650) (lf 125358554259650)) (node (lf 7852564517) (lf 12818448440) (lf 7852564517) (lf 7852564517)) (node (lf 3162419) (lf 5369167908) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 1098999263142838320) (lf 13221666949)) (node (lf 100616656707719) (lf 12885491736) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843434569) (lf 8855446081551400173658) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315699) (lf 8117233999950018412552) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537279629) (lf 783715955829489692) (lf 1098999263142838352) (lf 10537279629)) (node (lf 1071961176664260774) (lf 8855401011470265925660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248573974) (lf 990896930777956364) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 666609713080860684) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046450943836164) (lf 136352529645688) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548349) (lf 1116998272382074926) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520860) (lf 105014501376038) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293449) (lf 81367618945044) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 7895990169053459496976) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023044231) (lf 1135023667215827028) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500755017) (lf 909834883244310596) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277117) (lf 115454224498724) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 111056043720760) (lf 13356032135)) (node (lf 26940786663433) (lf 1008922871206674456) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033618231379) (lf 860264503768612872) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662549) (lf 7231871349203642138632) (lf 16443662549) (lf 16443662549))) (node (node (lf 13892706443) (lf 105564391104552) (lf 13892706443) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 8855256902879259574312) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 891817739512496148) (lf 1794139) (lf 1794139)) (node (lf 16980353213) (lf 945832893064970252) (lf 16980353213) (lf 16980353213))) (node (node (lf 14429642899) (lf 1117005970372755534) (lf 14429642899) (lf 14429642899)) (node (lf 16980123837) (lf 954868686333313078) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095471648) (lf 105015306240048) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3473689) (lf 8117414150532183326740) (lf 3473689) (lf 3473689))) (node (node (lf 86441664369572614215221262) (lf 981890281547448336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12101532530700077023240) (lf 963883575726948424) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1958123) (lf 990900782491205702) (lf 1958123) (lf 1958123)) (node (lf 3244363) (lf 91266444820518) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 93465468338218) (lf 1335429)) (node (lf 12953329821) (lf 8265105194513416765456) (lf 12953329821) (lf 12953329821)) (node (lf 6241787973) (lf 1135039055815114824) (lf 6241787973) (lf 6241787973)) (node (lf 16175194343) (lf 990907373118521426) (lf 16175194343) (lf 16175194343))) (node (node (lf 1138699) (lf 107212047974416) (lf 891820485338775620) (lf 1138699)) (node (lf 1384584) (lf 8855220867485170778140) (lf 1384584) (lf 1384584)) (node (lf 64327672045651) (lf 990896930509520904) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 891787497708126216) (lf 16577781975) (lf 16577781975))) (node (node (lf 720655664502898824) (lf 1008913531129298998) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 8265069178910537269288) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 105015977410596) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 846753701128798220) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 756683904919994384) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 1080969476168351802) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 891817741525762098) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 93461709930532) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 990899676335603760) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 819747494782369816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717199) (lf 8855401042256591503444) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 7305541231908302716936) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 12886237208) (lf 1098987168514834502) (lf 7453250302387237781643)) (node (lf 1548429) (lf 1008892084880998428) (lf 1548429) (lf 1548429)) (node (lf 14832804037) (lf 105012756152332) (lf 14832804037) (lf 14832804037)) (node (lf 8389615675) (lf 891787498379329544) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 116561118781524) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 819750794525327406) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890978005) (lf 134148203995172) (lf 123709890978005) (lf 123709890978005)) (node (lf 17248952545) (lf 8117513225325939146764) (lf 17248952545) (lf 17248952545))) (node (node (lf 51131384569869) (lf 6715371526736136437776) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026937276495052932) (lf 138551351017544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 882810542942093372) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 990895278289027108) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 103359462211640) (lf 4764803079)) (node (lf 127005875298439) (lf 123158187999256) (lf 127005875298439) (lf 127005875298439)) (node (lf 6510223433) (lf 9298276025712291807322) (lf 6510223433) (lf 6510223433)) (node (lf 68727597867123) (lf 74770012209160) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1140973579) (lf 107212853280796) (lf 1140973579) (lf 1140973579)) (node (lf 26941189333009) (lf 9298167905236374257692) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650887) (lf 1098983321835044876) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672658288700) (lf 7231790286609372577804) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537312389) (lf 138551552901244) (lf 10537312389) (lf 10537312389)) (node (lf 1423205656064114716) (lf 1116988373153153070) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 794719) (lf 882810541734133802) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 1098959680723877908) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 9297942718657935556624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575395639430) (lf 1135024766727454806) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642313) (lf 945863686705791044) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195205) (lf 115455700910116) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 6979977272) (lf 40133852274697)) (node (lf 57727112241161) (lf 1008926169741606936) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020455122562727954) (lf 105012487553032) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114405) (lf 747672311913824264) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842263877932630150) (lf 1008913530189774888) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16308953267) (lf 8855274917277769089064) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961290) (lf 105013293219860) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007735) (lf 9002758782482003574796) (lf 1007735) (lf 1007735))) (node (node (lf 13745439023113) (lf 1008923975214694486) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548445) (lf 1116998272918945846) (lf 1548445) (lf 1548445)) (node (lf 1153045214564941984) (lf 107758515421232) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391773) (lf 891794095449096212) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 1135012668878323728) (lf 1564833) (lf 1564833)) (node (lf 7181393995) (lf 963886874261880904) (lf 7181393995) (lf 7181393995)) (node (lf 16040943819) (lf 1098987173548294214) (lf 16040943819) (lf 16040943819)) (node (lf 3359055) (lf 91266444886054) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 103358120001584) (lf 1335431)) (node (lf 15101075617) (lf 8855419019271705673744) (lf 15101075617) (lf 15101075617)) (node (lf 1495245659191197764) (lf 8265096221399022469198) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16040943791) (lf 1098993765584724050) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033385995) (lf 963877532305375248) (lf 8117477227315245695044) (lf 5033385995)) (node (lf 10994736881380318601250) (lf 864793393505976348) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327135158293) (lf 1098953083654234120) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393785) (lf 7231970428395444469768) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 87970662154376) (lf 105565599064122) (lf 87970662154376) (lf 87970662154376)) (node (lf 93696104730989123407757334) (lf 9298113868637915480104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869853) (lf 108858027065380) (lf 6241869853) (lf 6241869853)) (node (lf 8658067569) (lf 882782498147827724) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627475) (lf 963849490866044944) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 1008908577555415098) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 945860937054306354) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 103358119936036) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 111056043720752) (lf 2483200005)) (node (lf 30239724199943) (lf 1080956277062172696) (lf 30239724199943) (lf 30239724199943)) (node (lf 1071978770998050958) (lf 8855446078252865290324) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896947) (lf 630578721601978376) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140957189) (lf 117658683621400) (lf 1098987168515031110) (lf 1140957189)) (node (lf 26941189349391) (lf 7896134290838605381660) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295802005) (lf 891817738975625228) (lf 14295802005) (lf 14295802005)) (node (lf 16980599019) (lf 9002920909869565952008) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 117660831973462) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 8855274920576303972398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733455517) (lf 860290894061338662) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162371) (lf 1098955282677825548) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 8264898028930557345808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687883271) (lf 1008919579114340430) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449927751) (lf 945860937725395004) (lf 7449927751) (lf 7449927751)) (node (lf 3522871) (lf 107757508788260) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 107757508788280) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 117653516124184) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6510223377) (lf 105012756471820) (lf 6510223377) (lf 6510223377)) (node (lf 13724936103172250681428) (lf 909801896485879816) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3154239499) (lf 1008913529384468508) (lf 3154239499) (lf 3154239499)) (node (lf 1369121227842846736) (lf 783718698971414568) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16711868629) (lf 860278798225293332) (lf 16711868629) (lf 16711868629)) (node (lf 16980599005) (lf 8117234002149041668108) (lf 16980599005) (lf 16980599005))) (node (node (lf 1237015) (lf 119857706909768) (lf 1237015) (lf 1237015)) (node (lf 1548475) (lf 9150512897748741242926) (lf 1548475) (lf 1548475)) (node (lf 1843423) (lf 105014769614890) (lf 1843423) (lf 1843423)) (node (lf 3522833) (lf 945837291111645204) (lf 3522833) (lf 3522833))) (node (node (lf 8117414157133615890572) (lf 8855256889685120040976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 40136939708425) (lf 1135026965750710362) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820840) (lf 107764958167108) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162439) (lf 765703199339659302) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 120953259130936) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 6715371533333206204444) (lf 31338833158153) (lf 31338833158153)) (node (lf 118211795902611) (lf 860285394489851912) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549845) (lf 801715503818473480) (lf 16980549845) (lf 16980549845))) (node (node (lf 26939175837705) (lf 819750800632234030) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213631667) (lf 954868685393788968) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 990873288258060308) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 909804095509233676) (lf 2105595) (lf 2105595))) (node (node (lf 10330320810210796666888) (lf 1008926174237950042) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564735) (lf 1080963973643829302) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 6375997488) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 945837291111841812) (lf 3522845) (lf 3522845))) (node (node (lf 1237135) (lf 1008885487811231760) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 981902372551442504) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974507) (lf 945866978798223434) (lf 1974507) (lf 1974507)) (node (lf 3539279) (lf 882796791798988838) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 548869) (lf 3162451) (lf 1098969576328790054) (lf 548869)) (node (lf 2214830105) (lf 7896134284241535614992) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173196812426) (lf 1080983764853276744) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554573144292) (lf 115461539381328) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 92918464454789) (lf 878287698908119056) (lf 891816085681651772) (lf 92918464454789)) (node (lf 57727649128457) (lf 8043537106642709839900) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929206034056162730178) (lf 882780300131205128) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 74772159791112) (lf 7986667575) (lf 7986667575))) (node (node (lf 82208726765350394861289480) (lf 1080959579020197934) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16443138197) (lf 1116998271979421736) (lf 16443138197) (lf 16443138197)) (node (lf 8191345281055680184474) (lf 105014500835364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 1098955282677366796) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 1080987068958376032) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 8855419040162426601526) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 12818645040) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 91262686642212) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3318163) (lf 120952453529648) (lf 1335443)) (node (lf 417827) (lf 9298239956233342550032) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 9298122896727891165262) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 134153237332072) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 1080971122617221136) (lf 1098986069003206724) (lf 11476770955)) (node (lf 15772016811) (lf 1008911880117026844) (lf 15772016811) (lf 15772016811)) (node (lf 14832804051) (lf 105012755988492) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259417144) (lf 8117414143935113560072) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 1080971125435793466) (lf 5570453523) (lf 5570453523)) (node (lf 1107989974220062870) (lf 9150593959243499175976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321693) (lf 115461539381284) (lf 6510321693) (lf 6510321693)) (node (lf 17249050873) (lf 909804095912099852) (lf 17249050873) (lf 17249050873))) (node (node (lf 8043618171440365453450) (lf 864776900026007568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 113262583201864) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 107764957872184) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 134148203610148) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3539307) (lf 6979977264) (lf 13221568645)) (node (lf 100617059377319) (lf 105565330522136) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965263) (lf 9150593984532266614870) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 7305577260705321746440) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246859) (lf 138551552344088) (lf 990907372917112912) (lf 10537246859)) (node (lf 96218744414351) (lf 8265096193911231774748) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002017000365523092) (lf 76972189941772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250171) (lf 990866691792273416) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182728842672787832836) (lf 131954281570416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029082) (lf 981890283560714286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 945860936248999974) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293443) (lf 81370840072212) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 6862972500923845558288) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 1008922877649223764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 891820491177246788) (lf 16577781927) (lf 16577781927)) (node (lf 3473723) (lf 108858631045156) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355835527) (lf 3473785) (lf 108857020432440) (lf 13355835527)) (node (lf 22542605918217) (lf 963883575726948376) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 107764958093380) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114419) (lf 747672308155727880) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745239183) (lf 878304193193394216) (lf 11745239183) (lf 11745239183)) (node (lf 32439284424723) (lf 864791195287994408) (lf 32439284424723) (lf 32439284424723)) (node (lf 16644751572) (lf 846758100181942292) (lf 16644751572) (lf 16644751572)) (node (lf 16980549853) (lf 882782497342259212) (lf 16980549853) (lf 16980549853))) (node (node (lf 5838659591) (lf 1008919579315667022) (lf 5838659591) (lf 5838659591)) (node (lf 139100906021021) (lf 837769591081353270) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695248) (lf 105014769811498) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326229) (lf 7305757411287486660628) (lf 3326229) (lf 3326229))) (node (node (lf 778267) (lf 927847086018904080) (lf 778267) (lf 778267)) (node (lf 44535120437257) (lf 1135039060378615920) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255266859) (lf 108864469598278) (lf 8255266859) (lf 8255266859)) (node (lf 3424585) (lf 909818389160394790) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 846770192461004842) (lf 1106053)) (node (lf 6509830169) (lf 7896161305839299887120) (lf 6509830169) (lf 6509830169)) (node (lf 6241738821) (lf 1117015860944044104) (lf 6241738821) (lf 6241738821)) (node (lf 7449960527) (lf 134153237332048) (lf 7449960527) (lf 7449960527))) (node (node (lf 92368171745412) (lf 878304191582781456) (lf 990895279094595644) (lf 92368171745412)) (node (lf 11342758024) (lf 9297915703657241051164) (lf 11342758024) (lf 11342758024)) (node (lf 8929206034056095482002) (lf 74773166686216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 6936777487219280986120) (lf 16712130743) (lf 16712130743))) (node (node (lf 79724190736521) (lf 105565331415094) (lf 79724190736521) (lf 79724190736521)) (node (lf 16376021140) (lf 1008898681950765096) (lf 16376021140) (lf 16376021140)) (node (lf 1810525) (lf 105015306240036) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 945832893065134092) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 1117024662070427760) (lf 6107144219) (lf 6107144219)) (node (lf 140750441922748) (lf 954868686601748538) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925351) (lf 860290894866645042) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 91264834125860) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3473761) (lf 891820483057057840) (lf 872488965)) (node (lf 1315073083908046852) (lf 927827290380009496) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 100949364644900102929432590) (lf 8855446074954330406990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323012656) (lf 630578718380752904) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 11476885643) (lf 95668450738200) (lf 8117477228414757322822) (lf 11476885643)) (node (lf 12684976269) (lf 927827290380369948) (lf 12684976269) (lf 12684976269)) (node (lf 134705007206611) (lf 105012756086796) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056315) (lf 882780299124572168) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 13087801416) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 9298275998224501112872) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 12818645028) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018097) (lf 990868890010124300) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537050976269) (lf 8855139796094808195088) (lf 33537050976269) (lf 33537050976269)) (node (lf 116561454579844) (lf 123158187999304) (lf 116561454579844) (lf 116561454579844)) (node (lf 6778560549) (lf 6375997496) (lf 6778560549) (lf 6778560549)) (node (lf 3195187) (lf 120952453529636) (lf 3195187) (lf 3195187)))) (node (node (node (lf 882786900221427845) (lf 3482023) (lf 134148204068912) (lf 882786900221427845)) (node (lf 127005875314855) (lf 113262583201816) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192783) (lf 9150593986731289870426) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 9002677715489687502856) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246853) (lf 878301993364799516) (lf 134148204068944) (lf 10537246853)) (node (lf 1071961176664260750) (lf 8265123215508996046876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134471) (lf 990868890211549196) (lf 14430134471) (lf 14430134471)) (node (lf 68727329235005) (lf 666609713886167052) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182981046451145187332) (lf 138551351017507) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723570860061) (lf 1135012670891589678) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135028616763703452) (lf 1098983323579875366) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326217) (lf 846758097833033748) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 8264925050528321617936) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575865442498) (lf 981902379396579414) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500754985) (lf 107757508788287) (lf 66527500754985) (lf 66527500754985)) (node (lf 3350935) (lf 120952453726244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 111057654333496) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 1117009263874179096) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438020456222141603906) (lf 630578720997998600) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 7453232278088559411208) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 107215269986344) (lf 11745222791) (lf 11745222791)) (node (lf 11289920815357025861650) (lf 9150404808059149271080) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 891794096455729172) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345000124) (lf 990868890009763852) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159239) (lf 1135020368882270286) (lf 12282159239) (lf 12282159239)) (node (lf 12953559197) (lf 981890284097585206) (lf 12953559197) (lf 12953559197)) (node (lf 12987084341976450596896) (lf 12818251824) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490073) (lf 846758100785922068) (lf 3490073) (lf 3490073))) (node (node (lf 1319067) (lf 1008911879311720464) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 981897974504865864) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 990900776048754758) (lf 2056427) (lf 2056427)) (node (lf 3375437) (lf 1098969576328527910) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1098971775352045610) (lf 1597573)) (node (lf 15100813469) (lf 9150548910053085855760) (lf 15100813469) (lf 15100813469)) (node (lf 5436383245) (lf 1135043453861691464) (lf 5436383245) (lf 5436383245)) (node (lf 16175194319) (lf 115461539561554) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885787659) (lf 927831143100301328) (lf 9002902928456405270596) (lf 2885787659)) (node (lf 1400875) (lf 864791194482688028) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 990866691188293640) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 74772159856648) (lf 16577781943) (lf 16577781943))) (node (node (lf 79724123619464) (lf 1135014320695902262) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772796967) (lf 8855364989270316662824) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869909) (lf 107764957872164) (lf 6241869909) (lf 6241869909)) (node (lf 9445859000902036996286) (lf 846753702739410956) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361547) (lf 783705503086870544) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 1116998273187381306) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 909832140035276850) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 846770192460890148) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 107759119401008) (lf 1409392645)) (node (lf 1315106069256880132) (lf 837761893560287256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532684431) (lf 8265123246295321624660) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255348851) (lf 630578719991365640) (lf 8255348851) (lf 8255348851))) (node (node (lf 1155085) (lf 13087801368) (lf 8117513257211776352326) (lf 1155085)) (node (lf 12617859212) (lf 1080949679992668188) (lf 12617859212) (lf 12617859212)) (node (lf 16443482325) (lf 860290892316508172) (lf 16443482325) (lf 16443482325)) (node (lf 8255266875) (lf 8117459179931387346952) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161240211) (lf 116561118134339) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487963) (lf 8855256906177794457646) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103322218715) (lf 860280998456541222) (lf 139103322218715) (lf 139103322218715)) (node (lf 17248952513) (lf 945832894541742092) (lf 17248952513) (lf 17248952513))) (node (node (lf 85835946946058649289785356) (lf 6862945479326081286160) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 954876383585796174) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 882808887433527356) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 103361072824356) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3277173) (lf 103361072824376) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 131954281152536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965257) (lf 9150666047623862812768) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867109) (lf 74770549080072) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973575) (lf 927848736091652124) (lf 1140973575) (lf 1140973575)) (node (lf 62125695688745) (lf 6715398561528040243240) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430036119) (lf 1098955282677751820) (lf 14430036119) (lf 14430036119)) (node (lf 14020102025499227422780) (lf 7453151215494289850380) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14295474325) (lf 116559171977288) (lf 14295474325) (lf 14295474325)) (node (lf 173731159187484) (lf 1135002771931070510) (lf 173731159187484) (lf 173731159187484)) (node (lf 778331) (lf 882798991828877354) (lf 778331) (lf 778331)) (node (lf 3375377) (lf 882786895388934164) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615939732) (lf 864791193677381648) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466157489704943750) (lf 1008926176184107098) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 945863680263340100) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260741) (lf 120953259130916) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 134148203872312) (lf 40134926016521)) (node (lf 31339370061861) (lf 1080983764853276696) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020456222074355730) (lf 74773166325768) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114389) (lf 765686706665242632) (lf 16712114389) (lf 16712114389))) (node (node (lf 1187857) (lf 1080956280485314600) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 9150422822457658785832) (lf 12550824083) (lf 12550824083)) (node (lf 104575551798932480008470554) (lf 81370236452884) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007711) (lf 9002776796880513089548) (lf 1007711) (lf 1007711))) (node (node (lf 31337759301653) (lf 1008923977362178134) (lf 31337759301653) (lf 31337759301653)) (node (lf 2072765) (lf 1135012671428460598) (lf 2072765) (lf 2072765)) (node (lf 843877) (lf 111057050353712) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 8117459186528457113620) (lf 3440925) (lf 3440925))) (node (node (lf 1269911) (lf 927820693310603280) (lf 1269911) (lf 1269911)) (node (lf 58829174300683) (lf 981901273039798344) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943787) (lf 1098987168514957382) (lf 16040943787) (lf 16040943787)) (node (lf 3408207) (lf 7305757421183091310630) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 107756703383600) (lf 1597575)) (node (lf 1008911880453062800) (lf 9298140877041540218896) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1495245659191197708) (lf 8043744299713359953998) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16040911055) (lf 120959097700444) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 981891930814890000) (lf 909834883848290372) (lf 5033517067)) (node (lf 10994736874783047434250) (lf 105563585839132) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672045637) (lf 1098983321566609416) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295481) (lf 7305757404690416893960) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1204243) (lf 107215270133818) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 8265105207707556298792) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 111063492804644) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067553) (lf 8117450174931155845132) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111123) (lf 981863889643962384) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 1080966172667084858) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 990896933328093234) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 111055640854564) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 990902974870536240) (lf 4630683653)) (node (lf 56628540203047) (lf 1134999473395925016) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998018190) (lf 9298167936022699835476) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332435) (lf 9002641686692668473352) (lf 8255332435) (lf 8255332435))) (node (node (lf 1946296333) (lf 117660831105048) (lf 945866977925791818) (lf 1946296333)) (node (lf 26941189316623) (lf 8043708243428550230044) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416725) (lf 891789698409218060) (lf 16443416725) (lf 16443416725)) (node (lf 16980599003) (lf 945830694042075144) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944596496403) (lf 119859653664858) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916399648939) (lf 105564793798702) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766813) (lf 882810541465698342) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 81367618846740) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 8855193839290336739344) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 1080977173152399438) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 990896933999181884) (lf 6912794663) (lf 6912794663)) (node (lf 3211577) (lf 990899676335603748) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134560903) (lf 3375481) (lf 945863679390810168) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 119852807815192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965201) (lf 12818571300) (lf 7583965201) (lf 7583965201)) (node (lf 13724918087124272316500) (lf 74772159692808) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3154239495) (lf 1080971123422527516) (lf 3154239495) (lf 3154239495)) (node (lf 1369155862660497448) (lf 8264925063722461151272) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16711950551) (lf 860280997248581652) (lf 16711950551) (lf 16711950551)) (node (lf 16980598973) (lf 666609717644263436) (lf 16980598973) (lf 16980598973))) (node (node (lf 1677910035) (lf 123156241842248) (lf 1677910035) (lf 1677910035)) (node (lf 12685107357) (lf 8855446057362144362542) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 93464864358442) (lf 1827035) (lf 1827035)) (node (lf 3178773) (lf 990873288056438804) (lf 3178773) (lf 3178773))) (node (node (lf 270359) (lf 864793392700669968) (lf 270359) (lf 270359)) (node (lf 57729796874311) (lf 1080987068757049440) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807456308923179341512744) (lf 107759119622212) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211591) (lf 801731996492890150) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 1098999263142838328) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 864783497901178908) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361361107) (lf 801715506838388744) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443547861) (lf 74770549178376) (lf 16443547861) (lf 16443547861))) (node (node (lf 44531361882121) (lf 837765199141748782) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945163411) (lf 963875884648546344) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139083) (lf 105013293416468) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 76971183046668) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345598996) (lf 1008926176385433690) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516155) (lf 1135007169977581622) (lf 516155) (lf 516155)) (node (lf 942183) (lf 115461539381296) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 81370840432660) (lf 3359007) (lf 3359007))) (node (node (lf 1564823) (lf 1080943082922901520) (lf 1564823) (lf 1564823)) (node (lf 129206509461643) (lf 1008923970718318664) (lf 129206509461643) (lf 129206509461643)) (node (lf 2072811) (lf 990902975072010314) (lf 2072811) (lf 2072811)) (node (lf 3211601) (lf 882796793409601574) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p29359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfe3c381ec8ea31e040f647478efe07b2050c751014100363a3800c8e871d0c006473d8e7a003219dc37f06750cf61bf833c89f3155c27c44cb8ab2132a266c559099910ae2ad842a885f156c2174475873a11d28dfc5550ad5159e2aa85668ad315542b451a98abe46a28cbc387232d0ece1cf83b28127157c0494393843a0e4a8c3c229230d0ed61cf83b4a2fb0e1c8be518b874a462a8a8c21122a145762f4915ca26b0e8c89a513b874644ea1d8c39f076146f602590f4a1d714fc87547ed809a1fb2166c38b05990b4e1c582d28883158c22045058abe14121d7c39f075d0eb61cf83ac88070e8c20144018746100221dc563087510e62b18438887f158c21f432387120c8a193c389064d0ca61c48328890f0e94243434b870e0d2a1a2c38706890d0e1c3834284bb08a412e42598452096212fc22904bd123e1d2848e89130e9424442578452095a1eac3a107a913662b084d886430e24190432587120c92180c22d06010ab611582ac87af0e841eb43d387420f4a1e7c3a1079d0f461d083d0880b0e8c20244078746101a246c3a509190e3e1c2838e871b0e141c6450d8abe1432284c55f0a11141e2af85068a17157c28550e1874643822bac55d0ae9469e1d091a686e708541b951238712448a262c04d098946ee30c8632a373046c032825aa36f20b43b5c8650ed50b3e12b825d0b860b3a8dac2cb01de039c04451b3807e0eaa3dcc8650f7146c60328202a35f197c1d587d910b146b63b28858a357171c35651a98346024a8d3c06d0b920f5a8d2c0ef01d600aa1d5c3970755468e35f853f0ddd46865268b6906562be2245c3a5091544361c580e72219467e0c681baa33b068c8cdc0e304051df63e8877ca333064c35c846d09f1465e36083448adf15542b743b3808e0eca8cac6150c2616828c9c82d10c7219443151918aaa082c291856aa31f463c51c832f15cd463e198832d148d122e327848a96eb2dd452c518d832e031c0e9448b8272122a1a3c387068d2dd6583832b16e9462e097848ca313005c00f8088a30f018412e51858b8e170c38b518385460d12176c22705d9460616c8b4ca2ff0e94097848aa2fb1b041a3517b874a122a8bcc5b900aa178403f88430e9b209c3a651778bda16828bac045011d2106193816f011d1e8642087a0858703641614349870e0d228b9c3870d820d228b8c19903b145be10980cd02310b461c582d0a2db0e1410a838ca2d7169c2f05169859a1876310861d0b41459e112809705410e4e39c8392a2cb0fa42d383aaa2c7106420b840d213938be7178e7f01fe3be2717c103020a38ba8b0c71d0da9457e1c386450c920d128aec225013e0a823ecc8270fb1456e092803d093a447c88b814a8ecb209c3b247678f9e1d9a8acc58f0b221b2a874c5c921d110f62ae80e90879455e39c821d07210b06306838305b20364160515581ce04621b9c37322a71cb41c851518aaa1c94233856ca29f08641c8514d806608da8a5c79b0f111aee35d87270e2d44fe10d913e8f5b027c14f411d90d61eb208bc11d03e6045a7f9c2d713913eae7d5827d04e23e327d5cff304ce3eaa8a4c5a10cca181a18dc3810635451e01590ed05fe0c928a2c56121de00ac0ca8202a28721f43d0411583ea080408a51418aaa15b40dc877590561af643987748d771af435d85a0a27f039c08d513d9f423fa41338e8684b708a412d513b81521012874c22921d144e61c28392a26f063c27d51038ac603cc88151358152101a899c0e7022d20c64198830a263157c1c386c90e2d0ec602683b083bb08741c941db83b607bc0ee42358b5208d20cec0af0b2a164c2c782ad033a00aa897c267225b08cc895c07d22531e2c3a5c86d0e95449e39f87d2a24b09ec1194237844208da3a2c74510ae1982891c69902e60c923f5c7eb10d61e22890c49d024a053288fc5ad046d447610581ed0ad61dfc43e8828a2370e7431c812508e944660a691178f1e1d8e42487628cb71b342ff865b0c6a168288ac1650d06444e0c186a722231dbc4198868a21f07cc0f882d10e1a0c9a886c61905a1442e1c081630d0a0c74353885f8f6e21f442f40938d7e1422048c093001e0242884c6ef0c0d441e1d185fb01661012882c12b0252080a881c623087944061c582cea1ff158c31184409097158c21e47e3904e1f8a420c87d10951f7643587ea8e7f1cfc3ee4005800a00042dd82428fe7213c3f944c5873e13123cdc86b0f3520363a2880c800f001c000880b8b720f0a3a0c74110811ece3a287b28fbf1d043ef47ed873e12f41d747af8fda217440547978f2e21b43d750fd90da1e5a262c5b5098a0eca165c38b059543ee3cb886d0f3943e639086a4a1ef0e7c1d9479590d61e5287ac39f07611e7e42e879ea1e716ec2f050f1905e1d6e427875aa1df05b40b8802aa1db05bc0b5802a87230e141c850eb8d7e066c28450e980da0972873c7c310fa21ba3a4c82f0e92213431750e5810a021c01550e383e207dc0ec50e1832e066c20350df8452007c2c9825ea1bb07cc0fc81d88467088411950db8452164417e825ea1b3252444982d91205435e8698a0921ab303422e89fe9413115422c84431411434e22b845b088e2fc2766c06500d2080a1dac04b076938b671690d3005e00cc76650d39c5a390401c8e2a9c5b00c401b803d1c59) (ReplayFast.packedGroup 6 0x1a92956c16325394aae10c8369071906560ca81d2a55304dc0998202a54f11e42744ad18a4a149c2888ad0946314942938a30a54b055c0e952a3808a056a564c5250a4e148456452a1843244e294fc0110032023a94ec723241b083c906529b86da48fa94cc19906be074a94bc3870332080a94ac5390ae94a4e4f9845117814a4631180f3087d49d60b49274a51f111422e845513ed4a362a2821722e14a2e05f820908ba4884901d0f102151ece0cc87b2a29303bc12882d08f031e0408547778422480c08641b78aaa05948a4856e82f706341bf82090eee06dc07c80fd0ea21dac0bd47778eee1dcc3b5874701f605ea944c053048949de3119276a50f0acc8e2462f85b218ba942c1830ede1eea941d26903752b4e292853115a54a06022808aa4ff1fec417527d86c645c28b4d1bf22d21b525aec0db01b22d728f0c71f23c149ee8d282d0a4f30e941d18506a4ef03cc16852758d0e0c6a908d2110ff11ff63bf87fca4e7067c10152718e7215d2937c6fd0e02142c936c1f9109549ae89c86ff0e024962934c77b0f9121e60c686b510f206f2933c76b0ea149963be86d4a4c70b6c0399164a4c30a94880525f86fe1f0c3a3833b02ba49761728324a4b707e42855259848e0b440fe8326a43b0d6c90e52578546471607991c4a42f085c90b5255a2d246fa929c1f90235494602383aea39b081c0a28185239a06e2927c19b0a720762926c1a5068d492e40b882ca4933b0c72f82691ce1491e0a281b8a48b20744155205a40a0eaa921c3f12079477639591dca43b487c151839103de07cc90e514f8e12479a40ac815105215ba8a2c737229d065e0ca819721c91ece1519172819303248a2474382c2057c17687b30e8548660c69218a48306540cb802aa4330d3c90c523f8432454a3c0c75b0f0148f640e87f6a477176403b91c2a47315bc8db8184a46f3c0c77d840f1df948d63488716a4670fc4918c6110859192e3258716a45f0854916c737072148ae2f092298e821e2a913d2270836104c8185227a06a104481f52258f1208da3f3c7e707d9488e104922123db0d3c8f652218a521c7c2b6521f85461bf4380834903f2479a90ed1e70e120d2290dc18d24331ad419e52178e6a15d290ac7370c65484e3f4882ea423205c266520f82ba04f40be520d8ade46dc0c1520b80960eba904c07104720a3a903c233240b1e4c3ed5203a1e215ba900c3a907e242628ffc6b907e213ea8fec0870196045a8fdd0ed064d47e6070842ea3ef1b2428651f5856a045a8f9c6010b4147c606580c5005547be286850b08f215428f6c18d0a52082c41586bd017e06f28f5c04901a147a607391e78546440243cc6d70efb1df443c410784ce041a8f2c0e722dd478e030825aa3c345e42b651df8b660eb28eec2170a8a15d28edc19b0a1547662e483d4a3af1acc27d485190a218ba8eac1a50d92142a411c14503751dc63b88822a3a70cf414b9100a3a3039c88051c781ce471a8e7d035082e3c0a3bac1bd0eea15b28e6c6bd0ed12146428856ea397110c1f883b92159214641888508ebb1d7408651c981ce0a8c8e3c619220147163119100a38704343ae8630a3831d6c3bc519d901a1f5a8ccc4111f79460e423883aa2f31b5c8b4c84710554596878810c87270e141c9515b906e20a28a4c7471051451e10a9138a283017402f820290a707b441c475d8eba214a89bc617087d44be2d591aea24b1acc419511f8c2e18ca88ec71f221f14a48df510b8f921c7c2948831237d3fce30c82cc8f971f2c41a465b8c0a196a5bac389228d220e2d891489103155488e42cf84520b3a420c389108121fe1c5916890fb0f8c8bc487b84164502439c033225d15ae391856a90e30cbc885486d8abe4672435c5572331219601a916485870e0c161485d8716460a42bd18f16e9213e16d8ff2909b08848ad47ad8bd21eb2419c557226d209e0fa910e83bb1cd40ee480b8732202a410c03d223d1f462d68236846b088411a43f98b524492175c22705d508be110822e853b089414e42a1844a0a8214fc225053d0e6e1cd83f88adb15542b643bf87320efa1e2c39907890c761c0831c848b088c122424184460902121c22304850b161c182c48463088411842ef844e0bba239c39d08e50f061cc83c087870e641e143c787320f1a237c39d08dd11de1ce847688e30e7423844f78aae13da27dc55709f510b62ad842c89eb155c27a477f8fa21dfa050c7d101411f2e3e887ca8f7b1f443de47a38fa21e8a3b8c7d10ee11d763e8875c83db20cc0f6477b90661dea3e7c83310411dbe419876e8f571f3c3d547938f9e1e4a3a7c7cf0e9d1ed63e787b4801b209c0064803904e200a3aac8270ea9203e413880e9093213c42647fb909e1fea3f4c84f0fd1205e43288168fcf21943f3484790e621c240ec8731039204e43988128fe321cc3f8483790fa20da3a3c87d0e8d206e43e881a902b21f440a47f590fa1fd23e1c87d0f851ede43e87b6907b212442b47cd90921f323e0c8490f81200642e88008f5321743d4475390ba1d4a3ffc86d0ffd1efe43687be8f4f21b43d3478790d61e1a39ec86b0e79201e43588068df7220c37d483b90fe1bea41cc8810df520de43d86fa8bd7211c2f545839072160a3c3c8370b051e1641e85828f0720ec2c141ed8f0a07b23c0c78303d9)) (q (ReplayFast.packedGroup 6 0x1c141c487110716344c35685b10cee19cc33380a118ea018412f858f053718cc30340a187b616e41cb803500aa0a2443e930502f220fc4218cd90e7e04743a6830706120f0c1e2807d1a1e345406d84c9044e45fc6938641024e1e1c177873d0c1e0a6c1fb86b7066e02e405085eaa65701049958232a663015403f532f807a05e413e92de9bcb0acc9918cbd08223792996d2290bb94cae3c5874126094ca690282329b2f0e1c1c4838b04ae096400d8d96a64f029c1564c8b8b1e16dc89d84250785202e6a683890716095c12c92f700a200642c78c89191610141ed842510154c966a68389071616dc2dc825f00c23222991c38707164c862fd80b305594c6e3c98234a61700cc11a448f8b66123a6cbc5910601123e06e8d97075a123c87a528f901a1f82915c5a9245608d26adc55b01c207b2247c4911a9a0e1c1c4838b001e0044009802d009a011c025825704be09842c785910b6e0c0498d848f1be233b468d8d950b52048c11987910eca05340d884b51bd9123e67a838707120c04248848f18ea31f4091822f0f221d940a681b1096a3252247c38707120c041c582ad2616101c6ad841301324c8424783e3096a387a247c22100aa0e641c3838906024a3c39f873d078a049409184c9091e3672990c4b51a554c7e3c487910e7a1d9405d814ca6370e1c1c582ad19a232f46368ca726360f8c02a8405046a10943c4873f10154c764078790a51f1e249774d97a51e0eb26adccf11bca356c6458d1f1b2e0e64112809700aa048c98892eea63733446518cbd196633046368ca7195a0e64113812300aa027c11a9311801a1e42947c2010e2a353421f870503ea43d4023804b022a282425a857494134a3c5048bf1089227f2985c70b03f612a425a85089a9f11145054d4d87120e2c6a4c5c900da097a6a3c03d02f24c2a6a2c5f12269350e0458d3f8032034269ec67309d534ee90282369a7316e41df4d37839e056a683c4fd226933762678cab80c60f5249bc5b507591eee32383518dce0a462d8868081bb037469e82b5052234fc1a884b50522477c69f43519956037469e8d071a9a16a43dd803d046e1e443b2931b027a07d40fd83851a9207540d8814d06ee14ac55642919a8a32aa06ecd071a9a16a43dd803d046e1e443b2931b027a0e1c0fa81fb07160e141a68cdd1a9e037469c82911956074c0d78a9d029a0cd42488d370be60ab400880b30b62350c87b93108523037469c8291066a0acc69b42918f76037469c8cdd1a9e341c6a685a9007a08dc3c787cd0f12047498d8387070a0bbc1a886410366351c6a484af171e051452440dd9a9a341c1c38385263234ec6a3827f0522037449b42919a0e353469d827f2632351c1a685a90f7600f411b87910eca4c6c09e81f503f60e241c28cab03a606bc53f8a97028e0534197849b15560a4469f40dd99ba353c6838d4d0b521eec01e82370f221d9498d80dd029a126c24b8d3f076a352206eccdd1a9e341c6a685a90f7600f411b879103660d3c6a480dd093634fc1dac5b5076933761a687bb027a194c18947bb99ba0e241c28d3b0f761a6c146885698c30e241c5838516660cbc52047bb8f76341c6a68d3b04fe0e1c1c28937851a2bc23ddc937060e34e469d8d071a9a09fc2d48231061234f43c58741070a0cd469b822b0f7619cc3338675051a23bc6308b050bba17f42db85a098c3189c97047bb9a0e353469d827f070a1eea49bcd071a9a34ec13f87050e220e146a786ad0d421eee1468b0681bb1d9498d8d07007a0884630838706fa0e241c583850296053410387bb179a2e3c5a18b6d126e19cc0c681631796037495c47bb8eca341c01e931b029a052c103822118c20e1c1be838907160e1433b867d17d2254c5cc8b77169e4ae40c6816301bb1eec0f680df01ba0032260c6470d010ed626083b4a63704940918d471a724c661c38389262f04e432783009a8b105c6a253158be2181a989c2b506254c462088d3ea61f2f941978b72a35b052c8d6865e8ea71d4c3c6530d89220eb297ed2fd04654c2e0a5911704694c261f185b900aa0f12983c03d0296445c11942918e0a1c44356930105214c161ed85b922d54c0e267917ea60316d425d83b2a5ff08dc97ec65f25f720f43c752f9808e43d297bc38907164bd603082568c5f183431752f386fe1ad441b44838b220f4c241464d845608a4166448389061362325c64d0c954bc635a86d6a4c300ac8d29260a5df00f411752ed817e08240de52eb8b6a46f2974c73525cf086c2ba52e5a2020b44153824b0b414b8e0f9884aa5c317cc303523181c248c296fc07f225208ca96ec1a50d9214228b4c71f22d14b6e07180e50055062e05d818b03794b660c686b5067545ce1b29172a4e3087493852d78e3e144c2b652d58a220fc422290c0a5a70844231856ea5a3086496252cf8a5206f2966c1650d06132a90dc34f24364ae43e2c7b90f894b2e2988878a5930b943298310a58f09f47d252c58e6644e2961d2c3258a3ec413c9028a58b0a1c1408f9aa58739fc74d827b1cad4b061b4914490f30d3c43c52bf8ade4ae495ec7bd10694aee876802b05e60c9295bc2f7068d2e2625584d894f3316453c8b89256e3042956c32f25594ae6197831d82c61a1418e52b78baa21c295ac17309b14ace1a791e0a5631acc8f052af8d06) (ReplayFast.packedGroup 6 0xf160508269046232e43c4878d0f2a1ea46d58c85008636546aa83c51ae602842dd82690576090c17080511b6303dc0454dab8f121e5465c80a10b7609a402982431b2a365e6aa82bb1ae536561c3838b0be64c9a6acc3e3266134ee2dc83df1a0718ac2ef4cfb995a4c8c6604ced8b72177a64fc2d914813256323917a991312ec87b4c7d870e0e2c1a94c7996d20cbc5d94c718246049468793191a4d123e0e784b902b50d4e15b85f305590cde3a693308143123c05080dd81ba16a42d38d1681bb37742d78d2e8143123c06e80a1066e37746d9835304c209f497b8c9886a736cc0208d4d1be20e1c3828711070a08cc3c8874d06a6326402a83dd265e01f467f8c790d5a0c1c1848da11b86361c14a80fd19a22bc41598c7098f336cc1c48385052a215a1a9c04104661e3c3e683890716018412f85850b1e16443ed86070d9a0ddc6e18c9f0dce0d4c1ab8e1f036606d467f8cd1060e0acc6d08c71866a359a3edc7150e0a18ca1fbc0f725010d5626c84e8866f037424780a11a9a1c141c4871107160d5434d86ad0b6219cc1fb87db1b8e0cdc63883e30b1e3214030825e8fb70fdc6a6838907160104119932b0f161d0463c80710fb616dc14a825898f335341c4838b264a32242ee80610c4e097c405c58f0c0d1f6e020823326561e2c644874107d245aa1aac0dd091e02841aa87db072e010440582330f121e443c5873f0fb21d0463c88650922128c24f849918f920663fd881898fb194c6a68389071631f42db85b904be33b46f68deb001e006c98c830d03a2056a63ec3e922d6177c3508dab00aa0f0c2238dac98f30284020880b04661e2c3a086531a9a0e241c5932518f2018412f85850b1e164464f8c7d0c4e32361bb860698fb17742ef86a107b636aa63cd325008208cc3c587411a9a32241ed85df18f618ac646480b80820e5c110838707120e2c130828104ae096497b8d97264a00642c78c7d055a18ec63c82370f121cfc3c385e910151f6e24780dd0fb608c406e8d4d091e371c2dc878b0e8233ec64a85dc99f71e2c3a080dd1a9a123c6e385b90ca60e241c58627192a17841f18c8500c2097c2c2858f0b22181c1bb8c9f862621f41864c958d42369a645c62f10b531c66a68dc70b7208c4303878b0c4e1d042ee435581ba123c6a6835518e2371c1ef8dd098e335341ed83e51bcd0d5606e848f01420d542488c7118eb010469d4c71891e03746f085b10cfa0cdc3edc26105024bdc642433781ba35342478dc70b7208841c4838b04621e243c8878b0f361cfc3a687410bc2177c31387210c0e163c2f885f304be372c6aa805100c21eb41e18c850c1a109c019833700f90d5606e848f01420fdc1aa874f908a18be3c9823087ef098413f828125ee32021aac0dd091e35341aa8dc70b720fdc2ef45eb8b621a042cb860687ef123c1e2cd730c5637421aac0dd091e02846a6804104661e443c787d90f9a0eac1e28df51bca35641fb8ced060e0c243ed8d951b7237b419a852d0a560d521fbc5b1093612846f58ded0c8e17aa1e2c0dd091e028402082330f221f641d585b90bbe0f1409e849b0942189c06e838907161d3c2c2858f0c0e0ddc189830b0dce4c6470943c58c4e037424780a1265616e402082330f221f641d5874d0f121cfc0fa81fb07120e2c1c283c507ee31c468180610b62097c2c786070dd21b9c0eb8cfb0a5a2a7a1fbc62707120e2c1fb806104be16142c785910c0e0ddc43e830d0fb618bc31584151b0518be1c4838b00c2097c2c8887d061a1f6c2c78d4d070a18bc35b8db090fb0e1c1c487a1825a0c02317c7150402103c20d862f087e44ec6fc462f99824c8c15b43f7993e1f6c64a840f052a202a1e2c72100aa4cc403e83c3078a0834229860b066e31840b292af077f44440bf433785b218bc3d082c28143345c69780a107ee0efc19b8d4d1a360f6c2dc82610bbe342c3158d2290870b645a146b7949a0cbc5b443bf9a9a346c69783db107e210c39f87d90d6e33641df8d2b10fa34cc24f83ab0076001c2078ca7084a347c61dc5f1227521f66a68d1b07120e2c86f82290b6221f41d58493081e106c6938d1f194e191c09785f1015201242d0802b00a2322a43ecd4d1a360e241c58001007600d46538c7500c2097c645840f1a3d0efe6a68d1b1a5e0f6c42187d90d6e336441f83bf1a661f6e2d887da877f1cfc6a68d1b07b616e41cb870b03f60e241c583bf10ca0eac63a80010076001c03083c5194e097c68984c90b22322c350917f1a3e14341f88c3a877f1cfc1cb84991a4e4c6468782270c761e1c6a68d1b07120e2c43e825f0b2245fc8c584c909fa0efc1f98d1e90fb178c0288019078610941f984051a3d1f6e1c4838b0dce1a042c8874f84b2097c03082948d6f00fc1d5849b094612846938d330f7634aa2f5c6e70d010fde6a68d1b07b616e41cb83890716124419b826107ee31d4030825f1a2616142c785eb107e210c39f87d90756000401d8ca71916347c2078d2b0d6e00fc66c46b787120e2c030825f0b22437c1148387008a054c01583011a1e089c0538d090bd21e1c31d84c31a6517ae1ed85b9260a177c35086271a6619f430343f78b7201541ed8491072e21943e9873f07861f543a087db0e9e00d403e85df08a6348a19bc389070a215c68940a18d36353468d8d2f0e2a))) (q (q (ReplayFast.packedGroup 6 0x15dc176879704810fd63ca811d07e90bae1578d9685330ad465c405190fa1eac15a8ca300f632cc02882b1195901460288cb501420e241c2831716d9014609185af0082126c25084a31992333466a8647196a028418b826504661e243ca811d0fba0bb417585810afe0904122829900a2016c65e84cf07a2121c21284ed09fa0e6c6604c858e3621e2636c12718d931c62d78041046d31b6320847485d3356c41c423d814208cc1318d7084470cd46568123072e0e241c5838503660d3c66686e716ee2d3c17480958142088c1c3838b047e08f43c2873d0bc60254156487d80f60c2a3d5c07b194e21f43d58d0e98c30bbc3da87848f573454050838707160e146ca8d091a160cd43d5487d856a329a31bc12f02b5160e0bc8a3487eb09042bf82ec81370ad4185407ba63201ec68b8ca71a4e026c6998307060a336468a849b1b2a34241fa8d0b01420e1c1c5838505762ce45a18a91069e19f45a743f59b2a34240fa81fb03ae02841c583851a160aec25b8b42813701ec653809b1b2a342204dc07b2632349c31c809b194e345c24c863710fa33641c383890602047c00d83f50cc2197c38d803f01421c2c0fd838b070a160c6a284ed0a1211d428788110ece05340a5820710f2342c3d5c2bb1671160e68f84091a450fd624c8639072e02841118855107a1e6c403847308ea13242768583226a347c1fa87ac8b07028411185e30b1e160c1ea85bf1a3518de98c8d27093218e42cb8c851a121eac630866110aa201c23a84ed226a347c04f85e90c6d318698c8d270932165c6428d0905f616740508d0b056a0aec68a86cf1a56318404f8d1f1a8a0e1c1c5838516722d0c1a7853d1521318605082bb072e08b4111838707160e1459c834f1522073c06380cf19b200ac01f814d00a21cf43af47aba632002c6388cd91a26165c6428d091a4e126431c87ab0cbe318468547ab90b61eac42a8049190a3424050870b03f618dc2f48d1f0152351428481cf01a203dc685877184d633d231bc79b190a3424050829f07eb0aec68543c58f2a090a04dc07b1a2e169c697407b81ba4c64050838707120f141fa8771008201ec64c8cc91946049424d809b19aa19241808cb50026006c13282330f221d940a58179011631b204dc77107ea0f1403d8c9919464c64664849b024a3174020838707120e1431c8caf0466026c3c8878f0eca20f40a5814d0cbe19841038636995f02841318cae99334c640508cff1c2e358464c82631b0d326624d812518d60104119809b0f221d940a5814d02f206a46a18c989ac34c6470b849b024a010405083870712389c32483011b66004c00d826504661e443b2814b02f2022c64c4d5d86ea0c4a6a1c0431a8534de009802101a101ee3b883f51a6e01ec65180a104ca03dc02082330f1a1ea46708cf51b2a337a03dcd370ee20fd41e293191aa6358403d849b1c2d01ee050804101ee099411987910e9a01ec3c687a90fb20eac05082651932357407b80a10b2e19246428e0f1b1635a422b82bb05c1357602180a104720e1c1c48d5d060118de1978637069e2d926b0c653262518de329931905ca0e1c1c48385065e2d945b6818d098e143c0de87730f860cec96c86370cc1354e10081f5023134de1e28db28137026c1194771878a37721bec2631ae5026e31c849d024a0e74050822306fa1e243c8878f100e1d9441e847308ea44840a5865f0cc21a0c0b286b30a3e063c103871b0d4e445443480530f9e07b439e809b09f501ee029817900f50fd61e280a1060e21f42cb858906060fd465c8da70092099411887890f1a1e6c3d48c851aaa02843b880f71ae633d615d82dc8ee335cc6428d550142088c38282bb0f5a33d46e586271a8a02a430391a301a10fd6050804107ea216c3c98233091f098c1328d6e87eb3344181887d0b2e18d40968307263201241fa8771190a389c3308d371aa61b3c2478d629a6f370c31a86610d9e34dc6d98c6181420aec6304d378092123c6c14cf585760b7a642c38707164c9a3b8d319060e04b41fa887d0b2e18d438581fb0cbe1dc42848e23226a103c70147718092123a1fac04909220fd424880490932127c69b8e1287eb386c2498d371c450f1698c80a104d20f1402083f5060e21f409686350b2e162418182350f221e3c3c587d9107a1d046428049014216ec38587050ee20eac2ef84910c4e056c0e79108990b332466a8c8519691dc61f287050e221ab40508239051a1dc2642c49910671a8432f477187120e1442b8dac87eb0f1402080a104d20fd411a878b0e821dc405085bb0bbe33d43158ce08ee30f9467a43f5878a01041cb80a10b7609a498c8223046a1e243c8878f0eca1f6441e8c85094621941d583e51c0e201c09286392242052c3c3847308ea197c330820702ca0fd4359851d10661a843b88182990b01040508269046a1e443ec8397263208e41c38389190a332466a849b0c9221941808c6d0026357600d828d011d321602080a104d208d43c887d9190a365498c8d6109360eac1f28d5c990b01040508269046a4c64642878b0e8202842dd8dab0bbe381c3158d7e9b570f947034c858f221f641cb80a10b760e1c1c481250936219464283010036004c050823907160e14146808f18f60aec56d4c858c6a19241cb80a104461e24403878708ea17a42768d451c05) (ReplayFast.packedGroup 6 0x485a711c56d24fe10ba70fc19b0a11386e38687090ca2465270bc06b07a1120e00d816d0905384e2e083d29c1f019c1014e0788aa116422b8a209c0709341934df5a58637c61418289258d10ae06d8451085537866f88df51bca0f8c6f04df59be2376475783df1d6137c66fa8de51be237826facdd91d5937c66f283eb212537866f090a49bcb0f9c6f24ded87b60f947e14deb9bd60f6c1ec90ce9bd742f41f290b49bcb0fa41ee90b29bc30fac1f090949bb3376476183db1d6937661f283d91d71123e24780a0812b025465c45638ac603a41014dd589564ad245fc515237d22f645e88bf0b41311e2aa8559188d371e30d85a09b7f15d40f781f30a161c244254dbd85b20364233920322a136e606d84530c1610ba6d5c6490d01367e0588501080d36762af92729b2f086c08c4d95830e07e48e94d69841606ea6b1c20b03790bb631d82ec902b1c8c1078815259935861ed91b29a8f0d340e94d3385b60432695c03d223208ca693d31b10893306110882122961eb265ac44716291f8e3f187908f630a042d48d4700124cba3b0c5db0cbd1d2e24e865e8ba32c942258b168b9f16a413d87b11a0517362bb857f0b9a46bc1d585cf240d17362bb857f0b9a174497e470fa5f608ca381c74b0ec11576381855d0ac21c3c6608cb49a4709fc1194d1f80824ca268dc22505761eb23a7c74f0bc1343e02992de9a0716a413d8d029913012c6444c558a223152439c05310e5342601c83f899f716ec0298275048533d6320831705d933c61ce849910c933963fe842c99c7499c0be44f38b4e0fa414085e089e313cc278885299bf01840474cd9809a0eba666c37b03b1332613f8234998333042ae85610cee13a2660c55d0ac2138a65ac6ad09d1328e39191bf23261a9a64ec33122291d163a287d6992716cc8de484d8b6612d41d647878de215b23b3c24f0b411d7e25c83128c7f17c420045e380c60f421dec6c9034a0d221b3d227246d06b6114828c82cf01b48ec40df86c245f202cd1df01be0d9c02c8047009a39040928639092200b400881ad1cba101c276847510221d9c0b341ad808e1d7a0b3d1210362059a02cc02d0bc6037c2d691df09220ef463682210c72011c1ce8821109a1e243c8878f100e1d9441e847508e64484330865f0aae05940d681ab03621c6c35986830dae21d443b88170f9e133427d8099001a01640f684b519250ef62f180df0b5a0d9c31c91df0922011c026802d002208dc3c4880708ea13b42038e4909de0ef22f1d1df009a011c09284b51c9a10647254367a3be011c02685f106ce04947248413077b12d47264367a3be037c2f886390922011c026802d001e0d9c7208e49044216b404c92250b1e178c1ce88070f0e1cf423984c9077a32d21b3c0df23be011c6518c9d06ce32742d680471946178c31c8491005a0e74408878508e618fc1de931f104118fe007858f09920f542f880471d66104c31f4c9d808e17c464e4ca3844208942f98e52993b39743afc41302cd18fe25a8eb682cf12d473040df808e330475e8e65044201347278125193a32848ef8491005a00441ce85f1080e13b43af879b100e11d423885810af631b475582b11cf6025c8b3829f0e7a037c0b38ecb19461e443b2814d035a06ac0f687c90c7d1d7e8ef8047009a393c092802d0ebe1244664814c9983011c8ef8413198118fe31f8641067533260d88cc1896a3b2265ec14d08ea32de403875e996b0f547234cafa51e11ba656c6bf0a09328e2d4823698db06bc88c823690fb17c420245fb8bf6101a3d8d22904651e7e27584c30e5e1c5a3ccc549033615423cbc19b0a19130e275868d09c512ce140930a878716e41f1805507850fd62dd928886fb16e41f185e086cf1e4c41042ef90221d9c0a542eb8d324ad2170c3672519068615481a106850a7609382ef0f2e08da14cc24305c21ea43cc4095812a32ca11ec2630465025604a8309196d025602085af046e1e2408e80950f2a028465a831704ca08f4176857f0c6a19041228cc900b64c0c65e423d8142002412285bb19a1088e27e918a812b12cc2618cc9199a1904093840f05de0cd467d40518f5601ec0288491053201042d7829d062202546598ca3196e048c11b87890f221e4c08e8765029a06cc1118ccd05de12bc3208cc8812b0df42d7804109220254672823d02461e243c888070eca053424884ab096e36f41758dbe812b01042d782370f221d943c4879b0f260df404a8d9519be0cd48ae8cf10e1607ec25584b70a12351204ac67d023a0e5c248838b070a048c0a681b3096e12ac709864105de0bb419a834f1ac602545a7437d8b5e01046718d8f046e1e443b2837d03660fd214ec29900a21eac03d830f0b5e010415a829c87eb12dc6cf437d8922053409284ab1b390bae28e8c6c853b02846598ca3196a048c18b826504661e2408e82ed0c8212ac664429980a21eac03d8cb9056a36440508ce90532048c01e8db505d608dc2bc857b1b2a355419a92ef05de08ec3d8879f05390bae6da8d9119d2048c01e84910f221d940a681b31bb212dc188429981420df4091803d1932378414c8db5045e048c24887890f2204743b282ed029a19040d98dd5095e376214cc03d0246028417583f480a321f40288298993316b431d823305da1e5e08e878887eb0fd43c482330af6)) (q (ReplayFast.packedGroup 6 0xf3a919c1f124654f4e2c293d2a7c72f9c554834f17294f860368e1296eb380c5ba4ce5968e24f445b893311a625041c1855919c94f7e497844312654f7611685a105fe47c29edd37b09d14e960f893a4a6f71c3426c937b074a46529ecca55040e2a9a9ebca9123f22a829eac72523b14f4e2c38624974b063c0c68ba4a72f164c9cb53cb8e2a1c243898701279542e62fa8404a153175476390b907ba42a29e8c7150e264f3e05280a30405019e03383d2a79b176c58253cba30a097a929c1ef24a5037e17880df279307dc192531ba63613a25c4cb8909d14f1e010815a8907086c30a86170e1a365c759811703fa038c8bf8482a78b49ac188448389b20e94241538f976e110c5d45375a6ea2512241c6170e2a1c4c386919521de120c9c753c3896e129c70d51ff874a0e8c4a091ff123d4f069c8890ea77f0d648ab53bd8a864ba29d1c1f12745439e87392f0a44b0db48ab48bf8aaa489445f47758a4e1dd29ddc35f13bd4ee635a86b3172649345eb537ba6f613629dbc08f008604628ecc52710f50d7e1af82f923b111fe29e847ea76b19ac32853498e1a380c89181731c2649ac26c4deb9bd64d229d9c117241637829d8c4810ca11e8e10884510add0ce61c1871b0cb214ac35a92f30df621bc3d1877f0daa0ce416253af8b22165c31253ad86d6455a9b7c1f10ae90c6e0b984e683131a140b183830e36081c3db8747106e4ae418d818926dd4eae0b18685077d4ea640e90b2a49b0be492653a7864a0c8c0b7825aa74b07f408d53a383fa04623f1c4b30fc64c229d0c72324114e7e0f78390a73b1a0c979539b828a0ea47b8539984364e1c0248087022d4e5e2cc8624a72b06641af939385e20d1a9c8c229045a0c8a9c7d2db04054e367dc834f031a4a0a895c033225612ca6e3c61f1b8d4e2e38d86590d49148e29181450ad24e268db817ca70f1c54389910502b511fe23f8e1ea64b01240ad46d9a67620ac42387250a4a4c9435086d8a6ff0bd419152bf8e021c349bf526b845a0e9432785a0904f49ac1238826a413482495f538586da0e3a9c1c2f506494e06021808ea6ff199c35652758d0e05a4384870d102e1ee493a537d841e4d84903882ca6f711ec2755379845608a48e95275899649d423582e50ca1394e72982832585159e38f856681eb03d410145678a4a159a91ed23d21694dde28681f709b1484607091cb82d248423bec77d03752d1e5a08b3f168a472c5a35375888a11545d35373888a388a9b8c2390519495692a92f0a4230ee43439210a6db13a49b684ea99cb05941f8818f040e33929b7c6b1047e31829b5d07520ce0f6c82e50ab824a34aa84bc4a909b137ae6f590ab07be425a9b4d36926d54db623c82eaa6d73f441319004a373478c8dc536984f609bc7c75367850e09b413c8f92a6cb37848c9828ea6c7018404551db888a279a29fc53f23b50efe1df86a4a6c31c8c2b7535f85e2448a9aec17306514d6e28684a70aa148be1b5922ea6b3149c05f8f2ea40f058c3b5886303060a1c9035209a4124ab2574c16302ca2ba29abc20f041a26f29aac301061d4d4e1ec8fc0a667118499953518aea07bc2845211a42210ba9a7c40f1e394d366f68fd0a697091c1465013a0260f6c80853499bd6429a6f6cded1f794d069a0828704f6397a9a3c1f706514d160b1831aa687142c282819f22f54d067e882791d854cfe39192bea67b211c43052bf841e4afa99dc7250add4ce60b1817ea66f14dc28548718baa21c299ace5f1f7a0fa47e853338baa4c92995c5b924554ca62268bbca64f1a1419786a6a64b1c948d9856ea63f04d410152a7a54e13aa98dc4ad09b14c2e01984b307c60154895511183064444352530382e60c9a97ec4a9075d21c63908870a5df010411943c5878a1e22878c01b0115077e28589ec830b43c40844181830a077c0c052e587a603bc16552dfa52a01b43118e12a59f132427452c789d613a425384d8867f0cfc18752b5850a09ae1358f92a5630cc452b52af80be136294ac06d04b54a3e5df844b17bd17462e88b10a51b01ac26b83d4a5131a140b18852a4e7018402f8328a4cf3bac07e8e5ea4c31c8c927c20f0add43ee0b1920c848743ec121519380da0f4a3fcc01123251f9e3f387f8a4731c0438692378cea1ab2909d2130add48ce0fe8112a44f46fc912c6b922b5488625b84eaa40f1a1435351ff834a14328ecc199068d474e07382caa36720bc424862ca35f0b2431251938032022a8c5c21303a545fe03183d2a2970b642ef429d8c820a7288cc64d24c1445630e92e4a213083c91c41b7841e06da5bac59d16e920ce2d28832812b01ec04a45cd80821732636c03918d943ae28992b0a1bf169c9954de584164b3a6eccde51bb122fe10588be9b7b08446de50bd807a08ca6b0c5a71ac1356e1c18d5aa16b038491950b3832647fa2b5c5550ad5425639188709f871cdc89c4e0382de380a6eac6991ba90fd613a83f49f730d3c96c47b3895a4c0a1b2c3650f653af610b92949d73085c9274865841648821cbc39710c91eb611287ac83bb0e140ee48218442208275bc0e9226d157e2af90ea9d6b405415d90049d6707bc0fc81189d5b24c4221892a9cf7246c4a8834f11a139961ef83e51f71394e9618277050a398a724c4fd080d391e031917486371a1418d4e418a72) (ReplayFast.packedGroup 6 0x10c92a80d127a205cc4e489a713ce26644f589df070603840c681b6a80b27244f390b513d94f6e4cc93a113ad22fe8c0917f003a017c9ed40a381461c049bb40a395a6037c45f81ad14c6083c86c8565016e1c54389870d052a0a349f3807100864fac06380a50146117410f9361040620b4415882f02ba0c7c3b586bd0eb605f4084813d03ca4d24185834d0a4e4bb245fc0df21b222fca01c0cf018e380a9f7c5ed277b18142d04e03835a1c349f593e6917f037c5318ad30aca087c38693e71c0606b486c87230e12182492a82951a6e010c01580a9014a4f440b98b450d06269c4e493bd13be0e0c40a88bf08d614344f653e7852a0a3403093caa7a74ccc4f253c9908e1b42913c50f244e28729dec45b13e14d8e98f802aa3631c5438993ef2362097a949c28d00864d8a569c70126ee296406f870126ee327c30b86150aca02dc386820f277a252c4a68b5d0c062fa438f8295051a01c4021806104be4fac94980c715a606160c2856ca77b037c380937713e54e5e22189e6a6df1c349c88701064a4f0c9b7537b8272123284ad09516e528362218a0ca6ef0da41c7535586ba4d529a4caa925770b6454852558e121c341ae921385e24f241a351ef97ce0b645a7519b831a14c497651818086022a8bec9f3133243ae19789d6a12b0b645994d698a86485a69fc1ef0ae933962a78574999b1c844f84c5598aa2ec25a2cb4513d5290e52189ee968b2d1416c8bd29487290c5ef4c9f93e646045f24a6394ae327c4cc4a4385b22d224cdc99b14c60b645214c5585b22cfa5a3c01500460342241c62b212906060078d3e81bf060406f8295019a021c5a38c55199a18042414ccd819a2d1c04286171c2618049d1937a98ab13a49de84e6968f08ac3f4c375056d0a661ba815103a5060606f82990c024ba414a80850c2e384c30986150e021824386818125424d24273853508024e445a38d9701a6038c3f493df19c92d1e3868181052a037c14c93910c2e184c9748615010a384c300870125424d2427385350802182406287e9168e4f7c67280e112651fa69e1919505fe43923b6c7090e1a4dda27bc78d0f520b8a14cc0df0302185c309861505310fb61ed8cec853318049a484e883431c6c5f140df8bda484c06f819d81d245ba06fc19d01be068438092a114ad068606f87010c124a8452a8a4d14b24fb499940df8bda0a5406f821b03420334a05939727a64ffc0cb86070a8a333202dc05b0531068606f819d852a021404381a128164f4c2f68c8d0bda021404381a1281618949cb821b274606720d0c21b0e02043c15a91ef034215d42a086e7045a4e1c188419d810e021438482b723360674a0783468343086c38a87130e02043c15a91ef27ee15d48f886e71ad1037e06f80cd042617b438a870906ea0adc0c093952336501c9f49213051a438c95283ec83030a54042940281bf1c04950876d03020a542f68087010a1c340d69213051a187c9e584f7034218141bb80df056e4fa40128ba50b4106869f9870d155225245f38bdf27ce4aec0d08b9527c61b623e3c377056e4fdc759940f22f91db638092a103022f9236cc52924a906861ae82f10341060614a85ed010a1c543848181042603341ba82b724260a349e59395280e4fa495281d907db0fb437385ea83030a542f680850e1a06043028377035a484c14693cb01be13dc62a82b689ef021c38680c527ee4faa0c0c2950e024a8427b87210bda021430491ef24260a349e58181281208140f8940505ca0bc436c8baf17c62a9c5c985d508ae1db236cd333153e2ed45c5845b069e1b623b6cfb90c5a21243e343ed856e0c34057831f0ac5060614a8085051a4f2c2f6921301d206b48f78701254213dc04380710c121c34a08820503de07c49c193f71b8e4aec2d985b103020c4c1a682b1016a0ff421883ed175e115c9b543ed88b643aa0c0c4eb0e1a04f498d8181076e1db43b587e9105a504c5d785d508ae0fb2a09c45b26c1504614a80850bda484c07491ef023143ae9f69333176a43ac5d6540f845a0aa417b90e4a81b16c430351ef8bda1c543898111021e0ad430393f70b1a16c48f88d69a20a4c7c18844f78e024a8414a85ed010a1c344a5940d09ee18141bb82b724260a349e580df18ab4fa40128dc7174b19ac17a830c89ef0a54042870125422f84555940d0e4a4fb44a585ed00e21c2430493a324260a34a02861f01d208e49e582f505e20bcca0481ef27ee43946e385b30b6213dc09e8303056e0a5c990843b07aa47bc62a91bf105a20a43b5914302fa07a41628b4c89ef1c94189834d056202d41f783fd0a9a31545d291bf105220ac40d86bd1ad205145e584c708d613dc5ed540d92961c543898111021e0ad49fb91f1220a0c2c98fc7150e2604c498f519b8e2a1c4c9f494072335502e10d940981d20462a03c0af27d1484e31285c30519316e90983ec98ab315462d54058e1a0c94a01d3cb05195006116813521c94ffe2ca859b0c494fde1d093f6a7fb2a9c5c9834f17c5316e5698c5a98ab2b4c62a53fb8e121c0429d93f98cfa1bba1ebc5c107ad0fd63ca83f4a7ef0e8c9cb93f581d210ea9f9c72317bd4fc6019912ca61f4c3c52b53ef80d24f2a9f6c20b041e28aa9f5ce0325754e762ac939ca7d317dc15641138426033408953e797be083c52b53e58b82)))) (q (q (q (ReplayFast.packedGroup 6 0x3c347d68039045d1ff607089c88f47189c8468f151f6613dc684431f8c2e279a170c2070c2e1c241a6909524aa22444e489e7112618044eb838301c2156c8ca8163249a5014a0c87fc8377057c5f482e103750ba6891936f09cd0b860558617178211245ae894b0ab6253410380a30e1a0b84174835d0c0246545cb818d0d6a4f9c17a925f0ee6214c9b78bca85d302fc78a42e19296185c384834d069e0adc5cb8601220e465405f924d1e4e0fc45ed41a1a4be21bc29892f082bf1c049bb831f14aa057c18f8be30156185c5ac82e10342028c17486090e1a08345c98aa7177a0dfc1a7818d0d6a156c9448b7124be1dcc9e892ec863f028c05582e102be0ba430b831f14b6293c5158a490d3b1144911431fa7da0b843918555014602ac0af82e90c2e185430986090d3a210c3d1832f1102117414a807114624d8454e882925e61fd434193d7154a0edc891831f05d5220654b88810cfd1e8e05593ed1086185c30a86130c121c343d1939108ba0a54038929d02ba4e0c51888d323e528c606c87230a521ede05f81848f470e0c39185550f6e2a7454b8aa10d6a1a148ad87a28f6f19fc41488810f6e2e3422893a0910347b45b248439522210c59c469d8aaa185c30a86130c121c345e18b99155a036c22887a306fe06340db882917aa1fd43a3842f02ba058c1db8b7709b2448c18fc60124d50ba630b86150c261c241ae9255056e1804115831f034225145b885a10d0a493417c8347030e29545f183810e121824106816316922f5c5de93b90aae0ba218fc35d0e464fb422e831f146215b441487f5149e22dc52085a1216a4934529431fa6c24e8441487f512222dac92685a082bf037c4f7831f05c202ac30b80df27da2664391862704c227d484a89a713920b8c4f389df0cfe14a41c187a501c2063435a8829110204748b487c30f6e057c1768fb8863f0b84055861701be49544f791db27b50b860558be103762aac5f482e1063e1174432431fa3da2e5a170cbe115562fa4294894b129a185430980a30e120d74300845d0b4202fc926854d1e5d06ee06f89f281eb497c41440ab8146037c38081bb228e327c531831f01560dec07a8a43042e0b842a281d9280e0ada07ac45d0e460dec380914721b20adc1158ccd241203d2055c1bb01561a725a2c7f905291a7638081bb228e0c7c06f80a3193e298c5218b4523de0834384860906ea0adc6a79407264245dc5ca869d0a1e144c2858bd88d3b1ad43918555237e20a441592f3108e1a7436851778376028c1ba80df0e02451c5218c9f14c60c7c391917703b604f414a807108ba44228bbcad303760dd42d88313221f12e42754d4f83760dd406f8701228e298c64f831f041a1c240cc9395068e03d498782e502c64e849a2810525092d161068701228e18249998c54863f037c38081bb228e298c86c8c9f01460dd415b822b063e181466680f5168a290c10b82e10a8a501c0ec4ccd8e2a1c243898701174a4fbc8c2828c968b083c2aa8ccd21b21c24380860907021a145a28d4f0cd60d7c8d186ef244e278a6a7cdc71a9e4e825a2c45b27410c7e0dd80df0e02451c5318c9f168a290c055d3e7042e028c2f68375056e1c543848713272a0ab4a0380ab254a080c2f5830d063e0a325a2c701228e2d144f850e782ae076a5a2c701228e083c30493d283771c049bb81ba908747b433f41bba7ce028c06f90d922ee037c53190e727ce49540dd91ef27c64d244218b9490a714bc411484381be327c106871b1696214c3e4877b233519fe38d910e8377495410680df193e182439082d923de4d2459c867f108614bc0a281ba8cff037c64f8721041a495416c8b390c1219fc29881bb831a0d3c9c681bb05ca1dcc891939d168919fe92a8b3901be436409e867f0f9214c43bd818d069e4bb2873c0df21b24f9c05190e722ef1c341bb82b7272249542f68605055a00440108e02a1cf037c53193e713ea037c4d380df24aa277c84a9411193e33340c689c921ce214c3e4877b283606ea429c18d0d6a0dfc304870d1f72486417282bd22460c945a2815d0ab21a0c42950e781be327c92a8ccd212a277c86c813d028a27a433f87c310de506c978467f8e1a4e447dc82e506460c3c127867f0cda45da0efd2190f8621bc978850f0a3e077a84ac9a7069e277a3dbc7b70f864ae415d92189683439c90c40f5a12a275a051d4030c2e037c5a080a3042e03d45a094030146085c30a80df0e2a1c4ca0740f5a42e35a40e1941d063603d2a0ec7150e2609348a0828ea81f485c0e191b1051e45048c048bf97862d3c224940e8147037ca0180a30c02185c30a88be8147028c3808b41228e500c30b86150c0246f49b28bae96b3036c06c8b58a7a314c45f140f58e2a1c4c9e880f4a83714c44d3541993da063c4d354178b8210dc1e754039682037c380914721b2500aa0ac4d909cd504e4218bc8a7f31c24380854127f1380e146824f0b420bd47015411840e269a5a0c0df1a860a52569c5ed0c0d087e1ae834881471c049bb80a30c2e087c22e821115a61c8c05b856f105e1d6c5a0807105292d06108810901b603645a0540f978642d45ee4b6b96662dac85a8b6e843f028c30b856501be282410f4e0386160c34336815a843f037c10f80cf018e224c701421f81462b4c06f8565043e185c391829527ce) (ReplayFast.packedGroup 6 0x99c802494b9d62102475d491d923a3aa474e83e51d45247648e83eb07d2420a48ed08507ce423248cc22d26c522fe02a80531fc922e6327937a863f0c7c187437991720de481b83d9207522e6819903907b6411a440c45708862b0a428c4eb212e13a2421d36b07ca0f7c82c4823865e4eaa40ed3ed27b118c62ea8630902f434c6064815a51e118499447cf8e121c349da40df81be479406f87cf06ee0adc9bc8621054a188c0738117010e021417c83a522fe1c343b38d9727460d523e7c7010e121f3c1bb876709d619f43afc75f0ddd1f3e3e7811101be039c38085750a824e643fec6ed0dce0c4a3e7c0df0c464de4310870d227e494c9d2837723fa0314159917323a6091c12493e105f20e94014859d09b20c04271867d0619037e30180de8f8f40dc204904086f30f7c1f2902e81bf17b406f837922de03340718117056e1f1c15640df8e121c0406f867306ee47f4189830d0dde12e43e5c12d02b51e8e1ee8f248f2f1c9442847498e9215a23bec77d08ae116c5d7477d976211545ef4775840e491a3b3c7010e1a1d4633986ac8b7f4e440b9930327061d9a027c303009d1396275847d09d11206151819906c60d2223fc6b5031a0ce21afc0b7056d0ce63be86d6863f4c7c18042f986ee1c24386802b27de19ac17d8311025e1942174c8650f96486202dc5bf00b50b169aa8312847f10448364189a3da48640c6852910ca1f24081877b1ac5057e10881888157082c885921881471c2406f80ab0c26185430b815f0e02451c11f82e90c02390490b850f01460dd4170831f080235a43018339058a1674499893912820d44224865905f10ce65e18955117e2f742d087f706be20748598b98863f25345e08449169a2f6c2d090b506be1fdc9d48b9685f30fc486242c586ea0b8430a86130e120b142d042e982be02ac11f86030e02451c30b86150c26037c38489f513ce224c4f988910e36180490b8d691c82168428789e913da196435986d110ee1f3c85993ba858b0d7c17c423f8e02057c8a380ab0c2e185430987090c06180411f82c514b6296452788b70e3622d45208a550b42084422e85250ada20a43fa90b52462294c1f782e8858b02ac30086030e02057c8a386170c2a184c05182c5128a250c2d087090e1a0dd41af82b7220e501c9f382f527060c34871866d0c8e14342a442c5847e02ac380815f228e117410686010c2a184c051870d06ea0adc17082c526c24e84416876b063e4fa401282950b4201c49f382f52706483c185431f8e120d7c9ca891123290b16055861702be0dd405182b7052e08fc380914708ba0834301860917d22d745a6871f0a4a15b4414914326e20b1211fc70102be451c06f823f13310ba63cb847f0902139211fc0ab0c021c040af91470c2e185430980df0e1227bc4e489e7112627cc448820f23b64d842d088290fea501491883ef0f2e11ac240881513d506862228898831302fc3ba415f82be180c055415f83121c049bb8a2b01be028c055815f0312180417482f9069a08fc380937714b6292435a8617149e036c2ad8a590e361c34104818d0342296c52486b50c2e293c2ad871b0c120c7c9798685148d0c7e52d871b0ea10be615b8b4527d10ba630b861506ba0b8417c8017073e007c45c808b26c908fe380937701be26640c4c70126ee06220efc08b051d06260c4815f0156185c30a86130e021824386860103be083455588d1155a234c5488aa10b4203642ad93e727060a3492a82f502ba07c40b98239153a15d455293c30d060ce455141df81be06244d341bb9e1a03f474b418983be06ec103815f0156028c300823f0e3606240d682e9063e0d743c2891e863f185c18f893285d302ac0af86010c2a184c2d093e705ea0ba23c2c0bf25951d46298886f0dad062630b8709069a0d3c15b9107031224cc8ff80bf08920fce1f88f2683130d3415b822b069e081c30b86150c26182417c85a116720ab45c6891d123218d406c80110042156c05f8449052a380c7758f3100e22d942d48109065e06243ab423f8c02081c30b86150c261c043868951178625545a785a10ab6036c1c1823f069a0d745cc818d0f461d1c3b983f3065e2ddc17a938303e215d49b7850f10462f321f9c6171786036c2ad818d040e2d3c1c18751102e255430a861312a216840bd8145179a19b426d8bd5259a49d42358b7705ea386a11fc9550c2a184c4a885a10c6a2d3c4a9894f0c2e2f0c13082b7220e0be49f480bf0892004400c80211e623bac7938e030b5208c41f98b7727961e4c3c2823f1de51e8e0ae816327062dda18fc0bf08923c52170c22b056d077e0dd820702be02ac30b86150c26028c06f86090e1a1804170871b063e22444e489e711260e0c070855b0b42077c1ae89df031a1ad4944888113ad077e44988910c2e1c2415b8297220e0be44ef940703bd0be630a86130e121c042d0924d05f20d1c0f785752786153a18fc71b040e185c30a86130e1218241a6909524aa22444e489e71126275c2d0838301c2156c926941913da1acc94442e181560b8406f8617141a280a170c1bb040e02ac30a86130146037c13086090e1a27d438d82e1063e156c3d1835d0c021ff442190eb065e4f044e4889313be16841c1818d0d6a22069c1815d02e607b44f586831071210e05582610146189c17187a70f16)) (q (ReplayFast.packedGroup 6 0x1cc64e45fb816617ea875c06d21d5445e34686aca2171cd430b857503e610fa766cecd04bd43ae2e483d2a1c7063490c926925d9433e2d692fea12f06349419218a0f716cc87a40eb90fa441c075910085bf342413d878d0f520b7a321c6450c861c5a836c15102aa46927f6d1c705663fb2820c68b0d121682161c60d058540ee2ff93bca05f1ccc8a350098c2e401e39a8632a00b1c9410884670add12160118406810712142864081810600040404fed81ce365a7c3cfed160939b6a0989e8908339b4420827f04e63e1a7fac5c50e2d315662a89e49fdb2b6c16c89b89fcb059c168862327c93f8e326802b234a01841684fb384c609dc7fa4fab84520b4a046c015003a0232318c7210c613bce7798f7e9f4b1c341934f9d807a08cc0a3d117028d3e4e819904509423d427c8c59100cd3e3e189830b0c920c027aec08d00ba018c21f4e6da05239b47cd429983e607e4066918b0532055496d4f258e5e18ca0a7c5af093604949834149829e000c0a44f15a62208ba779cf7107b63dd25c6c0b326424adc0154aa195422e341a78bc2859329fc584834f15e1096e164825a96d71c9438f8be68c4b18945814843a6d6210c83183d920d517de2fb8b6a917f073c45f49e78e56279a774c20d28213b1e39093f29d6b1afc99b4eb18e5a4e12745c693270539d619793449ce71b249264c618c2247e229fc6bf0a7d1d9e34c93028ebf172494a44f18aae13c23a1c22718c10d86232923a863f058c3a1406f8ece01ba06fc063255d01be3af837700de037c380831f06c2039408c4361a2ea0c4c1b082f8863f181403792f90ebe037c3808043021e023c1b0806100c60c7a3afc37704360be43af84ea9cdf193c42b48419fda09947d2432d95f22ecc1968b688ffb170c96f464f90820c9c02193a286c3086c97389e723ba1bb437387fd061a01143e5431f8e1a0be427584e90ebe4c0c1b086ed063e45d402f931a863f0c3c263864f063d39b61348fe09ccf083c9c44e6188361054786475f8e121c043af4e5d8d42412200dc0130036023a2fac415081640c2200c5f508013956588845b161d2f7e9b48bde9ca3005400e808e9c7b018c7094e3595f22ec416b8b3e9c37115c5924e0388ae30f26a7c045270d34f61ec83e52111346e22b8455088630ba666c5b325f133062e0843122fd096e030825a96b3103c793488191022d6265aceeb08123ba25f4d15504b52f765ee902c97c7106420d90328ba3174422d8cb497bf3e8482382691fd12f767ce82691fc52f6e9a1887d004245ec8d44b59955e111c55b4ac396b22b0c140826720112f562e1825897830a8c10f4b9996e20cac52a47498e4a1d225cbc2f1232d2e4e39291b30ad92dae2e191ae96bb38d41ed8e3c968b00545a2429d866a0a725acce731cc209a4763406f80de045a5a4c36d22a52b0e7eb82751f212a9663885af0082481254ecf571ec612647ae4a4184fa399a506c3130f960c324a9ca0d12a6398c72882731cad254e4a9827f04ca39d24a9c9531d352836506828904e209f47c94a0d941a3e2413a8fb0941b0a041338ff484b7170c12d495384d239a24a7c4ad0c6d252e4a584a3093641ea4a5d065093a417a45fc049096218da3e3ce8b04fe3952389c6390cc101be301837700dd196e52b82d7148118965ef82d716910be633e8d3c80df1f1c03793fb05f218148de80df0bda0acc5528de12536189457c877d2681189630291bd1bc235143be8bad24862e9a17cc605237a0acc06280cb0e121c04037867d0dde4fec6a287c701be4a6c07b86230c3e28349fb92df05f21a6c25c8311045a18944a588bf129e4cd438985a904621e243c7879b107a196c80b90071a36431245fc8bf08aa2c0a389d33521863dfc80a90cf1d6a3302312c54b0c4a1df47438fa11fd216a44394625a082411c20490368a97152c743904707d240ca2a5c54b07ca0fac741454b9d160f9c81b42f98c3e0c3411682f9079613a2037d3a524a61f1c2f680df25361c24380920b0c0a0acc06580c5019a18940f98ac310fa2a949d9892f12a617b438a87090e261c043738a9d0a962d14015918500dd2a962e092df15492b0e06f87c72416032c06280cd24a618940f993a50e121c0431193f7158610ec4a9861f0c4618142f686e71a0e2d146e382f90f9e0bd412c806e968b009c116815b06212b0e30f86050bda1c2438084310a96254e69e86ee8a971b9c2a58a9d0a1a056c9e24625a74a494c2f6929b01be1c5438487130e02046c2b180e501ce21f47098625276646145d7895315f12a76373854b0a1a04bc09c83108f8f1c0410d87c70dce15d23e3d3f92416086c2f680df253603dc38a87090e261c0437785371a8a2a7426f9253274a44fc08d94170ac618949d991850f8e252e57c88bfa6ce252a3e3cd45241622fc3e38aa712963eac14084091f3d2a9e5888447161522fe7438fa1208e253c45f912a954b474c3124a9d8e121c04377853727f2086c38a870d24a64e9489f811b0ac64fdc9d793ff01ca384c8f89415025e4dec1884a599462257c22d89609463115422b8984941b186c89a93f4929f253c92449eda0ba3a5c1f4907492a7252c4a9894f088b11145f949e78a8215d24a9c94b08b6253a4a5d2491296254c1348e5d0812396a4a9ce6f081239b24a7c94f04ea0a047c7494f9fa2) (ReplayFast.packedGroup 6 0x71e27e8e490022008405680b118ba154c2538e050912128c2698ca5038e080a2f4c5e9082e330a2f4c4150b4a02dc69080411bee2a941cdc4a30735173e33085cd901e21621cdccc31bfe37f445f8cf2813f156c2ab809f0bd20e6a280c617087904e624a8d190272321c2598d19050200cc14e85a50f121e443c5873f0e9a1d0469c8dc90a02375c26781671a8216ec02985df08be01f2280c7910e9a1e2440385570ab218e423b80091a3a01f209ccd19092a0a742808dd7074a173467585cf0f121cfc69c8dc900c6337426788010b92170424884a71a8204e46ed45cf807a169431745cd895a20042e64501853a16942ab85590c72173c67585011b9234e43f287e10f26203423b80030c5f348c6d445cf8c7216942ad8555093a00f465b88111012201c3c987ff10aa08cc32f82610bae0244299c0f708d11406031829d0c72155c2ac8045011614cc23b811f0a0114ce07b855b0aaa20243ff85ce8a030114031808b1c8e09841d08003024e364c116802b25b614046e28da28a03030c1098118892b032414e85570ab20f941ef83eb0ec2372464380630a6634644008dd70c72140424a849d1bb633ac7238045011603dc317815b0352073c65d803918ee1e243c888070eaa11dc00580c08c5f098431c85a50aae156408f84770c5e2042400c06318ce337426785910bc6121c8bd819f002604cc04584e30436158a32ac639196e201c42a88328a670f941ef80c907d61d846e48c8700c60e8414e84911002375c25384ad19ba133c6ed8ceb0b9217046a081398b2a032414e85570aaa346401e8269046a1e4c412884510b6200c31d8d93027219542998419081606a465d8dcd1a864e0405490e48cab16dc2c785a50d9a195430386270bb9200e2c785a50cc2197c366869b0c0e401c274480189223464280ccb7100e215440887930c7216942808ceb1a0a391a3b0d0f5237a4be41d68c6f00b21d82064c5b301911d862548c908a0300f43b041298ab6155440240c9853a04a42808ddf1a32032465d8d750ab615543158d090206466a2d1c55b0aaa18ac13d880108d1032668c8803190e377c28085a31aea09ec11887890e7e34e40648dc8900714044018d1d820a35d2401cddf1a3212cc3c888030ab615542e7c5cf08d12006400823098ef34246ba4805820a11a48b988048b9f18ac6ba45cd9b9216e469c873f107e340c6ba4129853a378c09485010b12168c20a8d2d008237dc70a8c5f0f6633f425185cd0b9e361262fc0411bde34e43f2879307f23612094c4171aee378c14e85010b4632a470e84991bee32dc0168035007e20243ef8d39081216342c585870aa6317c63b8cdb1a3a348403181cf015244ec01581291a6938766bb8ca90b0e34a468384091a4135de6f1829d0a02105c20485a3008237dc2c485870ab615546388c750f121e4424884a30e7e200c69c8e1d19f2073c71280f708d218ac6bb4e25809234dc0ad4d779aee341c6c04cf999e6341c67c4e1d999632943d98cbe9bc70a742808de29c0b155c5fb42238962088a6f1c5a31a6201046fb84151bc537de24c8df69bc7105c2048de29bef0eac8ce8cb69bc7161c6698e211c02341c70c4cb78aae156431c846e8a03161c2c28cb707ce0f941ec8c9b1be645fc94680631bc631ac20b84150812334c7108e011b1a140489a4de3a302105c6694cb78b0a155c2ac8ddf07be0fac6e48c8700c632ac2678dd70c7232dc048808b04c200b40228ceb1a3212742378dc5a63a08d265bcddf07be37241f58c87019232ec2c28cab099e375c31c917f00c64a340748cb71aea368c40887931a1234626d1c5570ab211dc237811f024a12449518cea8ec31d8411a4cb78c72319c2c6858b0aae154c2ac81a90426080c920802d008a33ac24e846f196e4482064c585195645fc0318c670b1a162c6d1918101d2030c10980c89b47010c2c2917f00c64a34633858d0b16161c2a98da31bb6350c0888d8d279e00ac0cf840b226a37326d1c0430b0a32ac2678dd722fe018c9468c670b1a162c2c385570aa6155469a8d4301d204446c6884b1aea4f3c30b862b005604ac0cf8ceb189a127426d8c389b1b04442b14d35808644d421980a90a02080c08880d0904320846758d35229a321a69ac0430972073c0ad801b1a0b09841184cd7815200aa31bd3cf022246020e3c1c70c6d0a7614e8d8d1bc50a7614e83e51c510a7614e8d050aae15646c68de3007e105c20a840919ae389470285f11a0e3874092849b08e220343eb8d35075536362d983ad237a12d466b84191c4934e62ad85591a7135ae13f90bc9aa346746504d358b5e34d2650c5570ab20494238429d853a378c66c829d097a378a14ecd350b5e468c6509177053a37dc02a8417082a102466b8e251c0a363402481cf015209e4896429d9a6a468c65091971aa201b41d08229008216bc20b84150812335c7128e05009202a46a2802b09fa0ad4159812d1c3a37146b5829d1b45468e8d1841719ad468e6c68e29008a34d402085af0ab6155413d83e50c5610542048e251c0a073c05480d101ee08cc8cdc469100320043c651979b1a16bc8bb810510e545de1f58e28a2eb1cb41c7423d8b5e08f2896c03301a203dc89651738f2612ca266d33b249613328b4c7250ad9456e29b9270a2a70e243478716a25717f48f94c9d841a))) (q (q (ReplayFast.packedGroup 6 0x1ebc2c4839a8f5f00d432386490c6a0f9450a8dcd1b261ebc2068cba942b162498647af8aae15641598c931b9a375c6ab812708ee1ebc04f41c7874616c40e349fb8b6200d24b9c6c30e2e212c34883fb0b41257e0cf802a92b307e4219850c890b12142d0493b88b2267a44dc55b0aae226c22b8bef01d2117c4fd489b8ab6155c6158c0701d2116450e485fa5f2045a3cfc6511095195e35f850c8bd3371c4af88a108ca2612280c43908761c2492d44878a0a141c384926c88ff46543cf429d834a47da064c34f08fd00d614e8491090e00d4064839b875a226a14ec39b090e156c2ac8555053a17a42808c21183a30cc23c853b1959140628085e90736121c064855510be137432b485f92e22fe44b988210c2e380a32bc0c9090e0e6c2f4829d0aaa13ac9538657109610e40fc83a10a0e208429d898a8caf17a41cd92a709d6121c01a8709127614122f4c39b090e00d42ad85570ab215546208c29186e440c26e8c0514ea313c03c86571642212c0518d88853b0e6c24380350192156c2ab85550a020a746148c37180a137453a8c4f00f22c8432b843b099e17a232bc5550aae156c614865183e603a450d8465189a3f0c5eb45e98aaa155c4be855b185225fc379843b10961354384861b1b8e16fc3288b8505ca4c9c42f8e74853b0324243839b0a0200d414e855b0aaa17a44b28bf1183a259c26e847914d630c403c865712b2141c28281f70346067c38386c309b20f340158e191a6200b465b931d0465256601a8487127712d444d45e98192121c1cd85010aaa17a4425843901d20e84410880f92be116445045e981921b3461e45018ab215541cd84870ab630845ff8501109603a422c8a148a0315642aa855b1842185c2f4439b890e156c2ac839b101e13844ac899d127630645fa8457100a140461a499d8fd6156c2ac8c03184e115c22c8c4b0a02286249dc9590736121c2ad8559127607bc0f98573043a142c384884b177124ee1cd84870ab6156449d8a5d14ce115c22c8a730a02267249dc4870736203c39889591d7a15d4552850f1276285c1a68390954b156c2ac8ab1157a115c22c8acd0a0226aa49dc0c912b2143c1cd84870ab6156450b834d069e2e4449d8bab177224f473984591b8e10f44f54a17828a1bdc0f381e30de60ce24acc39b090e25623f5c72b0fd5284e6e684151bfd256e204840b1bb5226e70084091bbd203e1cd84870ab6156444d89590a6e14d44078c19100a317421e480f92b60a7432c880e92b7156c2ac8c251802317422c843d142d203e14e855b0ab2300c613845918ba10f440749598aae15645fe85590aae156c60f845708b2310c2808a1291370e6c2ab855911362ff422b845918864ba4509489b890e226c9378dbe9137281c1cdc89b09b603241d6839a8fd714dc69f8eb48737121c14e87eb082a126420b840907351fae243829d1b9a10342058cbb0fd6376a410c4391096133c1e481f90d8614323f5c2b31a32355c2d6809f0fd620823b6c76d0871226e26d84870192156c2ab8553154a15c444d8beb17ee255c4ac8ba90a6e0e1462e843909aa0f24637489b89b62a942b8895b090e317c06483850aae115c22c889b0c2e317429b8c389137136c2ab8553087210f41d084d50792284444d8c6f8e2e1b0e36186c50b41317e2ad8459254228124adc4db0ab62edc24384db154a256c29b845918ba10f44f44c5d819230f630b8ad2954b136c06483ad006a2a92611c6171095306e6b28d4b05763612552ce21082a377a243c487006a032471084150832377c8de8cd293f312442ab855909ce1cc42ba92e7042e28c45fe89f915620ff405f852d199e47ac67e4a318ab211641d489ab0a5a376a503c55b0ab22fb42ac85550ab6308422b845918464ba45034a0f8ab215542ad8c210e624b9c5f68459140d256e26d88bf8aae2f123f0cdf307b2377a03cc0790fc12166074843e90ab013487b47e186621f82412cbf508ae30d2407ca190cb2285a402cbf508b2283a2f4c4571889121e01a80c90be2121c2f48407002243d46ef4803980a200622b8c4c8fff02c420345e9890e17c42f447e18df2078c0f586f322251d86386843109b1197e26b8433040518be2ad85570aaa30a426d8c1a8bd300d420b913519a5168e1f38c9a890f0a7401a848709fa168c24c8e188b470a7401a848709fa386465b88110f2631c46984533987a115c5fc4027802a009c0ad44d380224f1a24aca3112bd121e01a8487096a377a243c03501920eb46ef4129899e129c27e8e490b2e121a01ac129006911a62f785f10a09071e2f885a0825304a424891de8253032414e812921ea011c8ef84b50952325c6968e1509664c7465b4129819243d414e804b025232dc20c8ccb027312a48ef4129809603243b088110f2612cc20c8ca8806b125409c829d0b4a10242f48417082a00d405481c708d2128c2d284090bd202a40e385f1074604a46838cf91a52360402481cf01a203dc2d141298ab2385467e8d851a5a0124097862b0252317c64b8063099e256c015446988d231d469644698be2341c63a8d28838f16942ad8555093237dc65b802d008200fc4048d2d1a1a336c3ff81cf0c5614cc0684035881217a42f885a50ab6155466781c7199612646fb8cb7005a00d44048c6f0fbe1ffc6588d390c5632fc23480631b61) (ReplayFast.packedGroup 6 0x24c0be8555086a185c29944358c92154c2aa8643071202846318b83062e31921dfc3c9094a024c0be80350aaa10d424384b712e227ec6e3882107f6168434a83bf092d121e1d283a307421db221ac3c9012605f401a85570aaa12dc61b43c9894a024c0be80350aae155421a8c3712fa125424383c90cda071a243c55702fa15540498435186e00d43368093086a155c2aa850112fa25fc6e38487087d140601a85570aaa16d41e58c04892b024c21a855702fa155461b80350cda024c21a89fb0aaa155c4be897f1b8e155421a80930aae1e7c60244878ca2301221ac4a5086a121c2678500886b1294049849503f210d41df870709a2142224ac4a5012600d42aa84970f6a191435f87e1045608a424a880f1316471c482916f11b614c460d47e1838e00d23dac553006a12943f08497012605f42aa81c70f6a25c23f0c6470a1207dc0fd87610c851ed6252855308f214240fb81fb0ec21c5c26a843e8edf1dbc2988dc08edf15642aa836917a1129688f80930ab215542524093806a024c25b876f02fa156488f88248edf1ed422c84df006a024c25b817d0aae2fdc29b876e8f6b024c01a84b702fa155c3da8a11254222fa03cc5db00f11ed601a80930a6e137c3b7c5b1006a1a042a985eb0c2e1dba049c17d25ce49c404984db13d215d40f98093092e136c0fa81ef24e205f401a85570aa62f1493c845912ae117c5fd85b10c2e25ca049d2710aae15645e792e7012649c42ac89ea812715d40f7817d25ce085c3da8559100a02fc22c803503c61bcc2ac84ab01264b7460192cb17351ed62ac89ab08b22ac20c1cc4308ae2ff20bec49102fa1a6c0c184e68ed31b541a691568bd319143238e1e894b12946224503834a124e364834682fb05f42aa81830ab2124c53844a588ae2ffa249c18302fa311c01a85590aaa124c565902f17a1124e2ac855512ea25dc2ab8c410ca61bdc0f381e30de619d433986671892371c36a834d069e2e8c1de82ab208244c20bec18309263af4281817d0306156422b911f14e505f60c18035092224dc75e855309ce1aa41e5829b1956161430f85a302fa2a9488f931482fb00d414d80711d7a194c0f181eb028a05f43b488130bd2143c1d484a48bd34b9c51845a38d7e14dc38b81f50ae9140e01a8491126e194c37b81e703c61bcc2ac8ab114ba0514281899d180614dc4fc45038daa0d348ab8baa8927060c2ab855917fa155c0c18559223e115c621439b87ce0f846e4418383060e6c88f889a85370a6c2d18dde8737060c10081f3092200d42a9839b0c86124c26f87b48927060c1cd83bf09a20e6c0c183bf0d1a1c1c1008553006a190c0fc849106a214221dfc0e9040207f42a98717077e0e841e48555101e27ec36143bf89b2140c21c439b830603a40fe80350e1a10dc26c83a50c8e0efc26f839a877f1c340c181fd086e136401a8647074a10d407481f909220e6c75a89fb0d010e6e30b855513f617a214dc3e507d6321a0c1c39b0306125c1df829b0876124c21f429b806a060c14d84cf09aa1f8421886e7090d1f8635f80350aa61c5c37381fb0a111f3e2c6859f0d011ebe197911085370e6c0c18497006a1ebc1fd83bf092616c414d449387f60e8c01a85550c2e125444143bf892213ac1cdc491006a154c26f8493077e12441cd80348f5f212c4fd8c3c8dab14bc9328852892700d42488183126e14dc8ad87eb0aea4b9c0f78093099e10fc88584930cbf279422f8bb0877f16c43b786808737185c2f54183892e155c0c1839b109610ec30d86170742197c26f83bf03bb077460443bf89be155c1df89fb08ae26042d043bf806a155c1df8a5e8cbf185c2ab855510050e6e24880350aae155449b839b099e0f2c60284df14be30241dfc65f077d0e6e01a84910306125c49b8557073625740e3465f8f5e2eb410e830507210efe2ab8c09006a194c37c86f703c607ac37983bf0d4a05144308ab3108e085c8ee85751816143c36844978c3e0f2421f439b8736124e21883cb8fc20f941ef8dc8873710fc1e586d503060e6c24983e507d6375c643865f0ae6086c6ed808b092e0114675465f830612443da80348927377c21f86d50922060c1cd80350aa60f9c3e78e191936126c2498d011c4201142b9865f220a07060e0815a8f9f07d43dac3510ae91b56248818309d60e6e01a85570aaa137c4be839b087e0f240e3439b92fa0e8c33a8dc6830700d41cd86670aaa1bcc0f581e30aae1bdc37c80350daa154c0c187b50edf1dbc32147b58aae185c0eec45718a5060e2aa86f303d6078c2ab86f70df200d436a86470922194c2a9818309d61dbc321861708620bac0ee83bf08ae29da0eec1dd065e2dbc5c392a108ca276a3b7c6470c9218d42ab8559014231a4631812708ee204463287b519e9060e2aa86f303d6078c2ab86f70df200d436a86490b12165c24884eb030644d4a05893a83bb294c95081dd133e119453b41838922155c0a28183065e448c5b791471535060e01a86530df2078c0f586f30d4a21a43b7818307ce0eb46d446d58c92165c3298c0509be297c60487af077e1a9409e814510c22acc423866b042e302c89a90e10a56351c36a439b806a191c32486530df21bdc2ab86f30aaa212c1cd8c0509be297c60487af0d4a218442387cf181614ac36847af865e448c5bc439b8922)) (q (ReplayFast.packedGroup 6 0x1cf2412c5b11b5518be3178a5090431bfc386863287ff0ffc42548199d161682409c5af1a3d203e373940c87af185c1eb480581ce0b42401c0e9184513e60c784f88e93116c3a444cb8d060594229860b01b610b440c84ca900317549e647e18d324d723dac2a710fd1ebe6579308891b12bc24645f98bf213fc20347ad8c72433a19bc3370f21123632384fd09191e7e0c6834f037913e6105851522d2491427c479d85024c2a3b7cb0905b627d21dac1d7076a074a3b6c4c500091da615d8cfa8c87157432145618ac248d227dc64b060107862c4860683270fc435c8193216613ec40f81e10ff610b23a4c5270e911d4e1ae82b68e730d3c97847298c7204948d6470f824a31b42bd8cbc8df30e040b1877e8dd70ddc56946d583ee0d1a353c51107e213ee2b6924509f5194639993768c5f0da43178a6f0e660e3a138c27104ea1a9a317c3690c5e455c536462f8d36159427545e98e6e0e3a2efc45110c9057e22e815e8b471c74978457997aa18ca132c26504ce39fa2bbca411fc1154e4a58a9c8a6716a4118450b8a1646647e4450b881a105c7dd45018be2101a268d08521060f7c84044a5889a182c8e54095812a329a24bc417082237e211fc23f1e123c342048f0a847f08fc82e840d20b508fe20b823e892b00e411b87530181121e2cd858d0c0d11fe2cc858b0c0d10d61158faa87f71a3c19243f9a482074a1fbc5bb0bbd00166b9800507f60acc65c8d73070e0e2c1fd93211b9610346e840059ae6028468b8263000a08e41c3838b070a0fe46aa85f305660ab465c8019007211fc56d822f086a0fdc145447f869a07d41c5838519d246340d78a90886b1e343d482dc87f302841a6838707120e2c14b82b7016e01ec6c8833516620c5c6d34005814208e41468d73014237741378db505620fec6aa84351b961eb43ce879b21fa1e2468b800507f110d66b980a11bba09bc1c5838526462b6c1fdc0a1057635521e5c6112421089611280970e790f262d6870f0e250f1622d9168877f049424e863908e90e6e2d993148487025c1cd85790aee090c14f439b84660a6c3c4857d0f360a7a14dc3c504650a660cd82170a72075a0f5c1f1227102b61c586210e2d024e10980cd03b100d68ca86328047156437981e303ce155c2ad86f7006a194c04980ad0046307c3178a6903d62afc5dd92710ed2455c3758c2c83d7156c01180930aae02b49d68bba83470a648b74079860a448a011c0ad00f2008c26d829a804701e40d180ad012600d4011821723ba3af40cd85e90dfa142c340858722763ae418481d4804701e40568093006a154c1cd872b0d7e1fac2ba92e7074607bc2848647077e24dc2d886e917b621f42f884d1004602a42d081eb0b460f2430a88810a5a33f40d78cce877f134c43e439b80f2068c05680350b6217ac34087350c8a191c9a8429b8126281a0d1c0ad0126137c5074079815a024c01a855b0ab214d449b807909be2fb41e585e3053501e601a80ad0a6a156c04985390a6e24dc2b8855303462abc55d8a2f158a22041d4807913f6319c54186810c8646ec0518d748347156c04981a3149e00d405685370a6a1bcc0f181e70ab61bdc32980930a72068c4fd868117864e3c36a834d1ce62a820f5c0930ab62fac22c8a0483470e4c05641838346257a0bec04319ad02b605685590aaa156c0498c21006a194c37c81e303d61bcc5f890eb073605f426e8a6b18620a6c0389111065e1d9c5c0417d8aaa156c04980ad17e20e6c0c18035053645fc2c883bf02fa346a1dfc0ad01260e6c2aa855b17e20a6c71e8bbd2542485486b439b87f612ec01a40ad8aaa024c2ad8bf10ab2308401a86530df2078c0f586f314d602b461884eb097637541cd87af170102b62aa80930ab62fc40568ac103061564610803509ba30741e58145260243dc0268cef07c231ca056c4350ab61554049855718520efc29e8c1d0306259c4b285531412434c5f88c2f0752319c05685970d8a11fa056c0cd012632ec2068dcd22de02b420244358126156c2ab855518520efc29e83fb926e00d21dfc3bf030600d46448035077e13142ad85550126155c614819b086a07521dfc0350126156c2ab85551852066c1df83fb0612076421ac21314110fee0ea821517790efe01a80930ab6155c2aa8c290bd2066c1df43c99b8236dc2508ce6877f060c2ad85550126259c4b28557185200d44ad82910b1e44ec50942918d86071c2854183806a16d42c280930ab615545f883cb22fe0a6a0bec72f0e521a02049c035012610d40c183c90e021bf42aa817d095612dc1df92dd0a12387c1d183fb03f216c4370940d0e6e0a4424b89430b410a462aa843501261cdc9fe855915961dbc624417d806a024c35583c902fa1ca4148417d806a024c0be8183012600d493785b10dc24c5221ac183012600d439a872b0ae249bc1fd940c83bb08641c641838aae15540c18c050306024c2ab855510021cdc5eb41838126155c2ac87350306024c39581dd0d360f2401a84db052107760ee8093006a155c2aa86ab189d077604987310aae1cd40ee43c981260f2421a87390e6a155c5ec8457175910d621a83c9812600d41e486ab09d510d604986fd0e0200d432383bf0b121cd43959314879319b401a43bf88722564425417d8d5615c42754093806a0f2425b8035077e) (q (ReplayFast.packedGroup 6 0x10b61d183a5195910ae22e844912cd0fce476847e86cb0e8c46b88dd25aa236203bcf3b1d9203f4826400d801a18641b2400d940e24cc44983a3074a112403b891f053a25041f8800d085a02fc469836307e50036503893306ca00344a28077123e10ac1d283a3053a25041f88025073e005c1d080d123ce150c24081fd12721c1c26c893d08da426c1d4892e885b0e8c793442b874a0e8c14e894107e2224c224842b1e4e009400b80d10c060e544aa442b816e02fc469821724f901de1b28077083b180c4aa407780ee00344a28893140e24cc012801707461ad41ca88d301a2082405f8531069e0eec794877307e21f0c6ca927912810e561cf83a10746284c4a0892f07e2146c84e90af01730ea41dc893909b624f203bc00d128a224c503893308920e7c1d180b912aa01dc10488d31426150c4a08939240224ba05ec3a9213102e64498025073e005c1d185450a6e150446980d1128224e449780bf07e20ea478d40778a1e0dfc50389330892036c2ad83a107460e9435a80b911a602fc0c6834f21c60eec14b87730ef21f0c40d87470eb642cc0ae810912823654166850d0e0e136449e81691222091c4778077125d02e635a850f140e24cc22480db1426150c4a0893907e242cc40f881b0fe61fec437842d0de202e2006c893140e24cc22483a3074a08442af850f001a250414e891f017a255438f86b50ada20ac35e8847072a25341dd88d30a7a24e432c86d0877702fc3cf43959e4a0d920c8c3a1074a1a14341891105d624f205ec60306c902e61d183a5083a1b4424c90be801b157c287889304221594503893308920d9406d8885072a13b41f88787083e107405c80bd0c0625542a4871f25ae1acc248882910561a9c3fa881b108e0644215842d09ea1b442de860f0c7216ac3c187d9001a0eec1d547878fde1fcc3fa882f0f0e10b22afca070abe24ca50bc29705d1157e4498449004a005c1d192d5128227e446980d126b10fce15182b686cb25244498a071266182c22983f3128a1c9450b847f140e24cc1d2855f06ca250448f85110325285e39288930422182c22980db004a0e7c00b88d301a2149c05f81851c463c7450ac3dd125d0fce44989331292114c23f8893004a005c1d191dd0fd6234c0688941017e0fca509c53913f1281e3118a06941f247c359829d1281281e1d083a301e611024fdc3a10746185c22044398c2e10e24fcc19b24f1272e07990fe83ab482c66c81d483af08541b581d69357083c33f92bd1ce923b61b485e8867f0cfc18948198cda13aa203c4070122039c7f28063100243a40b990eb238a023c02282a710320ac42d8831291d3381c72a4801a4ee384c16847e78dc61b7438b47a58b6226aa387c34f1681101e09f809085c70b5c4e5418b8316074a135c9f91649081644d832682c32c4416c8adc827f018c9c0813f043250240b0418b83320d4a0b0c13f2536018c1e985850b1e4b04303413f80c6023c023929f270209ac3af813f0bc61d9c42b887d047d04fe3f38a07027e115457c413f8ebe09ac40089fb0c661bfc7378719253e17f4401840709da018c9c09409040a067431387e70aca281c047802d01ee01c42b7882b0d7a1c3c4768a3911d20b8c53f920d22121e94293813f03160582387c75f1cde018c9c0808f008e01140168f5b1f5a3c3482e81af09d2133c387907090031f9c1358a07160e28e471a8071076e1154391820f1002316a44dc5c50d3232aa3f3c0631ca24e041358071076e0e8450787e7140e284c1e985850b222c0c50a8b071c6a2bec44d8b04942b1cd401a4a13a8162c0a3f3ca0f00c64e04135821907261f9ca048b0f164e01c41db8b1511364b04592489b8baa226a3f3c26b0726283c031938100e20edc16b8a112582315c6068c2f0bb6346c3f34a1184325022507c75f141e0e4c3278ade941f2b6c503c75f0c9d28162278b0a913711343f3c7e718c12206294820b23c1205639386ad0ce2138a343c5c50d1a32aa327c881256a226a266c5250a422c72135c26b0e5e27ec319426b80c62054074826b04324eda135c815033a018c9c0940b103a189404780471c6a1d7c13584cd09ba2812266ca391c6a1d7c03183b707aa2bfc2e281650c9e2b9c3438b0508c21332502c75f1c6a018c047804704d620549c0819d2816207431284e30ece2812135d36904de220444d83e504d5281671a807114722b9c53f8b0502c611842918afc902b1d7c1db85e309be4b44312881517be28e41078b0515b62bec99d927f18c127ee30b8e3c902b205471a49f9937a0b6456f45ef8bda17bc38b49eb81c218449b9499594660b644ca480b8b0a202a4edca3905b62662387c49b0e1d1d4e1518752935718742d085f32201267e1ba81da933b490410982030232030c876498b8bda17cc8e8497da4ee42e44be498183e61c04880497da20e0b324bad32106ba2e321ffc0ed07fd1996332866f0b4125ce248893b0aa125c65838be505b627ca4afc2db15f9257657182d91381256e5a182d717912566397803492af2d0c16a89e884df255c7c6826f1f81255e13d82631ffd1ed62cb87b4909f213c5a582d513e1252e6d5830a92770dac8b648db81d2038c20248bfa0ea10248374819874208a42e4881921d1226e4408f8904de3ec2440c27b1f6521a606384d290c31864051416182c2) (ReplayFast.packedGroup 6 0x5c4aa8025128a05744a0800d017243641d183a502163bf42778f00821700944a280f5001a02e486c8f0281eb005c4aa815d1282155c00680b921b22524481889301b20e0c28785450a82234c49c845f0412063c08587810eae1d6407a914310361af449e82c1037a21ac0b48297069a247c5cb8910821302fc469402591260094108800d120602e44a4860d21b21e5a06dc3a3074a195a05cc0170839009623384510212252200bc361129206dc00b80b926e9005e0db89450a4a0d844a4871f002e234c06d800d12060e8401289f912820dac414882b0fea211c85a86d712660d3475b89fb112624bc06990dd042202dc0c98184834342d41f887f70fe2107a012c6cd036e0094276854903420d941b5c1b70ace25121b2c1b7128a14941b089490e3e005c46980db001a240c414882b0fea211c85a86d712660d344fd81f903e64a920d0c01711a602dc0d080cd112506860db89450a4a1c7c006890301b208440d04025836e2514292871f002e234c06d83a3074a250414e83650ada4784415834d108e1b443298025039e0c4a012c00d004a0d4a1b2c1b7128a083c45b43618c4e0d820dbc01711a6284c4a081b70a8624e41b080b9126602f61f880bc86c31b3423f41b7802e234c366847f072a042605c893281eb0e841d282eb1222058c45b40db87460e9435a8a0e802f1b3423f80f5017224cc06d810911264ba429a93df127206a4014839f002e24bc45b815b273504261d283a30d9a11fc05c893301b60a7448f800d120603842988209017e11241dd87730ef21fd43ad87f318c2042450a842281eb1b3423f85310742251407a871f04163adc4fd889301a602fc22e81a1830a24bc0c9c075116d03d64a2820b0e3e14c4006890307460e9449993750ada20a441587f5108e42d44a0829d0e72247a06dc9410a620034481842507e2449440f87fb27be42d205cc3a1074610e2006c0b908fe036c00680b92556234c7f68945238e0a5c4aa80f505d2472448f40f5801a4aac7f68a0726e902e600692ab0172250435f83a3074a14340f7800d01ce01bc8e882b3023102e63018949140e24cc05c937501b6234c4a28515001a182c392819301ea247a05cc0db11a6281c499839f07420e8c0ae894107e214740d0909d215e02e449741a1940e24cc0ae894107e2150449c80bd873e0e8c49793df0179057629b842c821b138c26184d881eb01bc8f440dba3ca0036006836501ea04344768eb10342143c503815d1276235c47188df0e3a06dc06d88ca836f281c46b8453072623749d0865111c1057649d88ac821b03d400683650342143c0db810d0e5a0db40ae8827140e23b42158390821b281c1d083a508520bac41388ed021a237c47c8979205e0dac8a3807302ca263c8ab87190662261c29e920c821b281c1b8810d11ae258c478902f08da25b2086c37101b624ec46540db88a6036c106807305b604341b0875b105e15b21b8c7190e3a451c471436185b6036c305836106e22354817836b22ae2622215c20d042a087446b88cb11ba237c06d80730a7a1c94215856c885324ec467437181b6114c30582db0bae470a0dbc0f5115a24ec006415d86e6233a07ac00d06ca06841b880f502ba487450383a1074a0e4c214896f1252245c4c680db06fe063417588ed08a225ec4c88725036d10a61b48a070abe0d3c2148913104e23b48c488f112d601cc16d8e808853157c0c6837f072608242ad80db0d3a2454214882711da1d1c47a89870eae01cc2298d328abf0e4c90e8209140e2484486892501b6209c476845111ce249c931886488570b6c8b2415d81ea48740d082090a1e281c1d183a50702058c1b4839302ba10ac49089250ab6036c228886510521d1c0c3818f1246143437e9376885708242878a070856259c38f91ed237d10ae0c68163070208242ad80db0e8e07b43b987c90f3e486405b8297056d05761b4820912de24a44c6855b01b6063437c883522a217a44c840f58342281c07a80db117503d6503842b243a0684104850f02ba231c45888b30d6a0d3c0c68369072623b41c788c3118a1bfc07a915082bb281c215921d02ba0634459442b8ab622ea0aeca0702ba20d445d88c70726177c461415d870208243bf815d02d216742c585990b260e841d288bd09b21bfc9bb43718c0606a4012801701a200341b8836488530e841d2816302ca2454175897686e31cb41b8839103de487491281a10a1e281c1cf83a107460e9421580bf1e46331478e8f271e5a3bfc37386dd1e66143431c8499085225ac490896705b6157c4784429817e082406d83f10852260c4bf892311821c940c28b93031a06dc3d741a183420e4c45141a18a1e24ec443860f114e487444785bd0342082c30192b31155068650381a08c1f183c32888a88c1f1c94287893b110e082c5038899089e15b4418860b0ab60e841d2921d111e0dfc2de88390d0a1a0c44682eb113916f61d183a50d5e1ad435c88ab113e1cb41b8939f0a190d961b28895003e0e7c00b83a1011637821b2c00d06ca0dcc917847e86cb0034012801701a20d922afc18d243a00a42ce8827060216f41a6855f10f604f418545bd831a08246b186bd105615b42afc71926ed14f6228846712d513d637e839088db175c64e4365940e0e7c1d183f3085a0dc48ab842b06ca02fc793934f1e5d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7600e8229002a077a044c8eb003a08a400a808912a50b86930823b865e1784416421d8a7e087410d808d0e564b9c4f386e716890876357821d128608ec0d688ea847707ac46889470416183416b8748843b180c046413f804636ea07ac0231abd02360d6843503d60074115801504760234475891b05c204fc73d80cd11220b5410e80f5066a3e5413380891ced03d6116801d002a3e6404480f4843b08b4114822b1fba0cd47ef413f886a23ac1f781eb057208a410e82d705aa251c448880312620d2c7c582791cd604fc7fb84271ff10d2e0f5822b0576098c7cb421d886a23ac1148bdc811b10d410e835f11a210d447581eb042a224416a822905c2121c0468e41090a0d2c7cf82671d090d7e10e843503d623ac4a888d1128614941af82d505c20334448435f886a254438f822b056e07ac05b80cd11220364108845d240615b210ec23b086a08740c6891a843b10d411d81a91cf60fc410e835f10ee246c4a186b50e3e15121afc77b086a08ec0d48e7b07e20874115894306be379210ec3f10476121c21a81a91cf6246c21a858d043a14c4475842108a5163621a82071169114e1148ffb1f6a4ba4133808d1d4d10860c6879f0ee6206c8eb893f0a6a24d43bc87f308420ea449543f1886a254211dc43512a208b41158343033210d411d88d0869735147f3423b83d610d4116822b068606644758453121e08ec1a28709069624fc28f82b7069624fc0f582291a8a16348018feb05aa0b5c448894710060fc4498458d9a8a08a42a68b47087a3ab45ef4485801a167c2c6859b0b2a1212229c22d045208ac1a283430e0e4d1a21ac22d061a0c2c21a84bf0f9d0e460f88390886b40bc116830b061a19dc01341eb83d610d4114822b26f21934165870103e644e44484435886a07ac114822b0c9a0b2c38081f308a644e44754453845203dc2fa828a886b07ac114822b1fe607ac21a93790c22195c22988a508a225a232bc22917bd18460f5937904c21844114822b002a261445082db08a646d489e44538c2207ac21a84530cae2282229c61103d610d4233845312c9195e2278896886b03cc31184348c2308ac11481eb059619340f987011fe615d43088541090d18460f5822904563fcc3268701059607cc2ba86110a6e121a308c1eb26f208a41158ff30c9a1c0416581f30c2215d45a3854f04561bb415b4611a3ba121a0f5c1eb120113d635f86ee843b02dc1704215819a0b820f5c1eb1216180c48382150c221c9410e8904842b13d447f8215119a06340f5890b2536222c3538611043a057c482461183d62d2448542158cae07ae35386b9119a0dbc10a922d120e1c7430884f511fe1ad43698875115e1a74445820d0daa07ac47e902f0bc2242235cc3690d711b560f588fd115e0cbc32889088d7306a4357c22b0d3a2d1c15b43239cea1f147dc41eb845a08a419183210dfe07aa353c34d09ea23fc116830d06161a9c485834f119a40bc0ab87ce8d4f19f41b980268d3b4a6c8a284868caf0dcc48546118ca60da4116830c89eb08b41158359068607bc27a8344869706941a540a5801a03a41c481730d320c942b19401014a0462307c7070dfe0d649cf83468beb005400e808a834700340d145e18d0a058c3b587b910c605fc73a85df8d4a04f496445bd8c4642e22cec4cf02cd1666074811a8b271aa435587168b17073c05491ea8aef16ec2d482690bc115ae34585ca8ad315a42fa903f081240d22b4d03d208a103c819434b845a08ac364834a8abf082c293845d0f6d151629486d68a7f2d1c170453d909e3e1a286c1730d324b1a278cbc912be27a2261c9db14ad11fe23f8e9d07c6421223fc3dd07b63aa2236c06f15a510be2d583aa885b0f8c82c442b84264a92214ce9507b63a6a20ec3dd07d241aa1f9d11709c50e96393875087473e8486f9032874309942bb439f86661efc3c543958e121bba1b8c68f064d0db638f91be86d71ccc1ad838e86cb1c1c37740d1a2da07740684361841a208a18cc377062506de1b686ee801b00340db42c1a36e15aa006ceb10019090e32984c6837b0d74178830a836f0fcc00641938a6202dc43c4191869e467a0c2d1bf02d34f24415415d80721eb2085c0bf1b7904261f8912481eb099c1318e7c81b716bc97740bd8ab2155c23b40b98072090a014c06f23a10096178832306421c1c36a401f848e0a2a00bc64f1081003649780b9128a009400b8955073e0e841d193f51266112c00688d30a7e25041f892d52132151c1d48938801b02e44a2892f074200941d193f51266112c006890301c218442aa801712aa0e0c2ce8029003e0e7c2c983a50416149c2b488290fea10bc85a83b9128224f414e842d0a76036c17583011272061c12f891107521d1c7fe831920a102e600b895502ba2504012821b07420e8c9fa89e7126602f449c4025925e009449c810b01ea003405c90d9073e0ea481a4025821600944a280f5021202e44a4801f073e0e842709181129a42a4497410b802e2554012894501ea10b44a08109001a240c05c89490c1a224c06c8383003e0e8c28b893909c2136c4a6892f116e460449e81910e42175403a820d02ca13c475d40f5821202dc05c894911260034481850f01ea36f44a241099126005c4aa8025128a042c0b48545021105a600680b921b20e7c1d183668217) (ReplayFast.packedGroup 6 0x12ec18942058ebe0812491c0450036056a455c6130c2a22aa12cc23904b22486050885291fb23f4526491fa146458c78f48c582aa231248dc5110a4e2a1a483c525120d24668298e911f521e7482b4095812a014248bc3890de200ac10181350651020e015887d01051ffe0c187fe920b0c0418544ff89fe1b2a285c50b120a3b9a48ac4091e55244e584832b16ed24469968234921f1cbc41092370019243620c840b082a3c6a485caeb15be2c7c58a844307951486293852115092426590851d15111f1e3e392c2920f14c454449058a1632d2481ce6120e6105c78849019df2409420b901e91ff27b447f83eb07ce418a47fce9307ca3a6a286c50d09d10eee01883ba91fb0cc45d945b58b6a43d247dc00518f60fa46c348f998f2293217bc2f70dad23ce42f841708123bf2478c11111e123964d180751501232647288fb11e6108446448f58e461c6c62c48f1821e212c36b414f82f2053a3cbc6990f2d054e0a9802a91df417435090a691d7102479448e7a3561ab4347825e843b08749a693531f8d237e6a4912302cd1abe37e86ae8f47237c5ae83e90f4501ae26f806b07a1238e34783a491c3214c12e48df9e323c841f18e328d2b158434a85a083cb07942af43f387e613aa467cb71119e2f8218ecb6917660c7452648dd841e2662361c6c3276123662e083d291af3a5c83a83e320cd235634b86930b41234e733924e8907120c99f48d18dbe1b9438b48cf865e2952100c1f50402046a466c76709d102d636b875b0169232e0028c8307d2370a268c4d11a7a42341ed908689cb404c80a43cd879a13a21aac4e506a9231e397883711631f14356447f88fe22c484048c582a21d6a461c70707492306058887c917b1a3c35647bf811207e40f987bf03a522ee11c80a104061bc444248b989ba059a45bc7070dfa1ab245ad335116a396c1f58fc0916b0f941f38e62839307240e182029003018c87588009167011418948b1a1120fa474f466d8cda0c4a457c27b04f23aa2456c219023122ae41b8816915304b401548a78d861412452c5ad2179217e77d9033081a40c20b5cc930b66217a09dc16b0275228e1de88b888c321647ae444b889611844dd8b0f10b22812230c461089a26f442c8b1488972c4459289bf0896216458b48a18702058c671439185e20d641c8455d8aba09e413d8eca913f01a40328202913b0fa41408812913318e4083489580aa0a241f18894912f1694879489582f200c403f48938946204a448c76709151f5621787d50e8245ac2bf912e911f2dec1978a60911b448c6a4488b8cda1e922aecfa7209e0a04746406b8aba01aa2e0c55d0b81164e2ae85928bdf15742f747e78aba1f9a3fbc55d0fed13ee2ae84fa815b157405646378aba18da443c55d1a6922162ae8ecc910715748a9464b8aba192a43fc55d252d21d62ae92a890d715748a048538aba461235dc55d0d75212e2ae91048e2f157438b42038aba080a3e3cdf11ca61f1a090c12103560532133c03304ce343a420c03300a6099c03f47698072433a0ebc15703ad1a2e3ca87688d131a2c34487ae8d73180401a460f8a6e4b9a247c48f0d710e463079213064a1bf41c848378cea199c2d047299e4a4afc3a841a386ea068a31ed2c110ad0eee0bc8728820f049424d8472803b022441b808906d20dd4468808906ea2d1c420863d01120da41ba884b003a07ac16a80d9045202fc1dd91c11dc6041c778484b84122342420c08906d20ddc4a8401d803a02241b488ea8777082429883ba8217149c085483786d202241ae891a905f0ddc0444823a47a0422035c06b1c1d1cb60d286c906ba4e4a0dbc72d0cfa06da078c0f10055207e06780c70db1144e2d6827f191620ca000c0010012052a23ac12508e90db63598513106e20a41b648178e1a1c04356475d84423c52318c20d00ea1d74318480386f6076a2e0c5c11fe9003600689588ff700344ba47f7801a26723d2c00d0f49199600686648feb003493d47b5801a1ed2148c00d052105f6006817c8fe7003481d46c3801a1b0a0c1c00d03050fe600683f8806b003401a47ef801a3f8a3e7c00d24811f1600690408f7f003483647b7801a47ea3d7c00d22551eb600689188b7f00342df4197801a065a3cbc00d27d51e1e00693dc8f0700346e3477f801a4f0a3bcc00d22311d6e00692da8eb3003488a461d801a18723abc00d23e11d4600691948e93003443f46bb801a1aea3a1c00d11051bc600690ec8db3003487746d7801a4392015c00d0055168600685a08dab3acc05a463d81120da444842278c7a089a31dc1230c761d0a35cc0a11a5e09cc68946af8e1218ca210c20b08410c7e391831e8213146c08446438142190a132c26304c908f6020823c8d4f01c46fa43358b3e0cd234ec5a91ad5067e25d89368107067c04143ff8c360ffa33fc02319ed195e0118d7c8c23008c6e945f58046323a2f0c0231c19170e0118e0a8b37008c6cd4595804636ba2c6c0231a4915160118cc68a7f008c6fd452380463822243c0231c2112160118de888a7003415c81eb234910d61c09288884f0cac90344218e3e1b621f8c2070a450c7e197937c844f089c18f435f9a36205a1a5c20710a50cd63498b74843b39946f64215840e19fa0efc5c323610226044821504390236074884a8113087404683730112)) (q (ReplayFast.packedGroup 6 0x47a41804921856e0bc435c8352876716cc25e83b292331aa435585ef2819245e2f9940c921b256c57e48c791e6231a412c8250615240ea06831291fb0b6456b48f591ea0b5c16d89d491eb289c16a8b6291e723cc16b82db13a523ce5b082d51449231e4ae8b2a915f1e0c21f46f180361bc466f8fa50fdd227e47e8af890db45243bc485f8bb2175458347f594fe0b5c54847e1840e051429780c88f6f16142c78c8c8d73094c35c42cfa5ee018497a80e7059d1ed612985a08f4b235436c4787a81a17cc15b41e18b2e07823bfc5970b12323235cc2c70d711d6600680908ea307c40e943bb893a0eea36ac0e30da91ae630a87a487f302241fc41218a4e1ae201bc0370241193632687f48e93161c3da43458a620d122dfc6990b7d1ca630a87588d1718543a4463d8e4223d231bc20b2239183e395860e8c2b4de400e461384722482268c0190c6d0f661a79096868b0d3c87142ff8956130217dd1030ebd0bd656486b9158d0956479885f207a104477f41a785ea0c2a0b7c95715f9020e82e8f5b094641da02ec9e505aa2cfa006c6030019016e9c0801b034e21aa006c00d25d2086c39a90070d5e1c5430b860100b6045c08d93a523ea033406580e501121d5c01a886d0a9e0bec3bf405b801a180480386130c2a185c35792e90e6a017406680cb018a0ad4044805b07b202143c3808280b7003402e82b522ae033480386171c7a05ac30a8fed043646e402d8345002e0b242688af880b700347f6821b200e18548dc86010e6a017415a8089006a043c06280cb10420bd402d405d801a086c39a805d0d1600346cb80e30c021cd43db822d006a0bfc36b405d801a401c30986010c2a017472888c680bb00346cb805d001a086c8038be90c26365c46d93a302d62084193863d047d016e9398916801b016c394800d02de4e949c093a2801b095402d800d07f50ca64578e59050e3eda12ac255018a032c006872900b617f430082b3056a471c04486f111aa0ca43af8eb709d213ac3f090eb05d6375425683128843411476082791f9d0f3619293910de10cb64818b0284ab045c394929f1ca20954006805b2746208430185fd199a0ca43af8eb7080a068c1964367921a227a12ad10d0e52337c02291c7221a016c12980e726f200341588311111613aa006c25500b617f400682b3238e031411680cb0de2180446a872908420c9a12ac00d00b608b430085fd11aa0bcc17a87570f5e1d4412a83cd0b95003600693a31d6e180402d822d0bfa235417a87af0b920c9a006c60100b608b42fe88d506ce24d4324800c86cf08b402d82f50f5e0bc41b386010bfa235439493a3022e0c9c129929f06a50d9e1b38116920729541988be090a73eb4409905c903309ec83a436786ea1ca494f887d199a0ac48e3860300b64e8c102832d8a1a4db411f83670a1609dc19647b7a7462084192472980b617f430087290196031415a833501121ebc46a824f0f6d1ca602d81ad051a093c3d793a31d151b669c887b68af3240c82e447d920624dc20c8f0880b711f48e3805b01ce15e40d682a50c021d641588295010e18643f782fb10320c3223ec05b035a15e423e80c5051a0a5411c8d490222043c05088210db213a223ec05b052a1ca402d8087010a4e8c410805b0af20a346a48b890af2016c41093a31d6e06b427484d908fa4a9c256875b005618fc18982b10da91ca62bc84ea8d17214c146457980b606b41a4c6010e51016e301805a826b04d4101432d869224ca02dc5790d16016c1968345019a4b0415987c7077a215c649854d0692418474c8faf20fa13ac248889c86932b444844345a3924b0497a82b505661abc0448345002e0d2409a875700c6324c48c863d10862be248cc08910421cbc356915f121d0cb608b805b12324b041968856926b1cbc356491980b61a2c15b82a9199a24e2345c35d00b515e602d832d8e5e0d7449a405b80b624f40668579258203dc15a82b30f8e471c16488571f52415c807901d12323a442598d490f121a2c7f8405b927a03342bc92c10c4e03dc30082b50566471c97a80170592016c1968b0325f2134422a84072055016e8078ff1203a016c203905281bf4a7c00d808f09d221ac06f92a7034d24f608b8ccd0af218f494f89398bfa08fc2028eb7080e240249bc90320c124168c385910036337c0228904926b0224489c8ab0c6523264898a5a8af31cbc8dd85790c6622ac0448017069a0dd446443d98e6a086c97480cb018a033480386af10a6185c15a8089051e021408787ad010509be10e8bdf04f6098c13783d920011ae62968531187d020e30086b90efe020c2a7490b92162c3a498c375126124ce44f90c12146104479749318112068a36cc0870dae1b6443a84d8925f296c524871f25e123ae29288ea815f02bc1564929a6b6153248fc5250a4e2ab2475c71f22f2159a0b4c71f02d215b244fc91f22c623aa436c86d0105214e8dd863307424f2a34ac2e51f71016e15d805a884308e405082290e5e15e43578821121e214c3568649274d100e34a8716874308e4050806124a6227a136c34f084109961328f9b1cae09b47c442658742099413c82771cd102c60588402918b129c25c813a82ab0224462831282a305440aa802a924f249c4948fb704fa3aa2494c27f05123962493d0571f520a047484925897a) (ReplayFast.packedGroup 6 0x1074214468d8d1a1bc6397800d003a244a0c2c71f03091b66524832b16c91a3614588ed04ca233442b46799d0e3e84823889d206519a676780ff1ea1099647f826485c3083c1704265852609944768af88cc726f44d189c304da26da32ec1cf23d5193e54b8a2b065e2aaa0b4c52502d110b6831842d1d25186e22c84551379118e8be88cf08c623e22e2ca8d065e29f2105c2110416264a2bcc4b9096e0c4a29ac8ed113d148633486790b41017602e8af888fb01d451c4461861a1e84189444b801e0f5221dc15706250d9e8758366804b059c0124413a3da18da1e7cfa11d0e09f481241bb9c5e06ec81243b99d622502193c8d5064d0d9e3b383cf1c2e171419342fb9376117458742d381fe26ea137c1f905a5080e425932483ef198c2bd865c83970bec8d341598e0605220a9c15902a5071623e8578838312e40e041bf9766175c5d8408f86ce24cc0478412830f1c2442c40b1830602c206fc4171229023e20d8b5880bf07dc3a8405b83960714101401b811e4e0403180910086006c38a846101420e24388838b070a017c006805b1c6a123c4978de71b5a2bec1dc8ae715fe0c5c26c93191b31016e047938100c60244021801b0e2a11841c48385001a35ec2478d6f23422c142268afa8037037c047809102224e0443581bf124612f404892ab011e010c66f938100be016c1b8809101be044443581bf124619dc03184dd001a193c09e818701ee006c94f80b7002e205c27084610fde112c3fa890b27aa25120e1c4551c35037e0478c93011e0244088938110d609bc06f87310aea070c28784e109be061c02f8063021e00340218cdf016e01c49688371002e1484421865b08762bec49783a9129a424a290d1a114762a048e68b0c887710ec42c861b1b3d09be3278091011e033406f869b02224e04435805f00c600340218cdf003614d410e826f25a20dc4421894508ae3bcc01e852109c6124433b8deb058a18d4867452196061374346865b0a420e941d48799214514d6048808f02224b14048808f001a010c66f85348c9f037c048808f2702018c0218cdf06f24b4400b8af881bf037c048808f0222010c32740df811e324c02dc6f90122023c066800d2702018c0218cdf01be016c42b88430a6b38d415991d280b7023c9c080910222017c0218cdf253e1b643b383210dfe139c2ba853500b5037e048808f019a00349c080630222010c66f84e90ece215c4218e35127e1bc438680de8df3023c6498091011e04449c0886b00c60de444f901f204a10542049027204617c46cf405b85e2016a378c08f00860a8c8da402781120734013465b86e2248209ac65b147104c609881348d8319f418946bb8db6184c3a1466f8e221c1435645db8bb62562327c38507260774950893b06b61bfc06f46258e4e1ab22bbc9951479122627e84888a8743142088f3288273c7420990988a1b0a1413b8fd0894b084c94c43cb9a4e15da196cf23082242b2180d0a512ae430a167c2bb01710aae44188e084b719bc35d420590323eb2047cccd011d06ae1e58afe81c3150c873408f8eb2024415592d1011e096c71a8301059e193c070940b25a2365c5828afb01a6137c57f84a515cd038604892d11c6a08142038e5100e2193c07041a38c0a22c2070c62508aa155442c81a3160a2bec3fa881d26761c94305852715b628e4573882b106a2e4c07089eb02c61fc437c83db11a606ac21142cfa7460dc212dc09101ce0aac3ac820505a24744158825a855702449558759011e101c94f8e5100e20b3c71a83010c9e14342d8846d065a31f41a982b70f0e0aac36086e10cfa100c273432d8b624aac1a6877f06ee0d741ba8681065a375442b84db10bd143616783010eb20244955808f1c6a101c94f850d06a6009442b88428a1b193c71a801b00e20d343bf837706ba0dd4196876710ae0b1442f84db12450cb63fa8adb160e2c2457f8af1160a0e0c30687210a62156434186b523064bc2180ce5101221d6466f91e325ea01142c787b712a60c4a167c01b253e3944048875913160b3c40291d300de11b415882a3281a162418683130602011437842cf8122039c1968d97059d0cb666f80450122262c728875905620a8c189895312090b3e04892ab011e101c94f82b723a24714167837706ea42e411f832d123e1434499492f88ae110c58b485f8c4a2dac22a834d06ba0dd43fa881d0a4e15b44158847125e43ec4a18b3305ae2b9a2edc5db10be2f924acc85f16091a1e39388b0840b17b4102408fa53e02443ac825510fa17c44ac808f10b20816037940d102d023e4ac80912746354c94f82550a02006c3ac80630d0e33040478045040a0ddc35f87e70ce61c9c3774205998217c498a940d0b120c4c16282b123a208124acc90101224e8c6a9929f04aa21f4759856304321d6444f894110be40dc7828417208d255e2088f30927b31c449e822e8feb1fd4554495580de1f9a4a9c3890b621e1c37086db11aa01bc38b49518bf21c5a4a6c3b915fd1ed615387b49293080c1638370928f1264821494580c2005c582494386ee2dac52b90fb16e5250658292b117c91b6694f8cdf0db124fe94f801b0fde38d249ec039007a3b5249cc199015d24de2fd85032641096e00d929f0122337c022830b0626199c12d492195fa2db4195862e84b70adc12d892125ea))) (q (q (ReplayFast.packedGroup 6 0x1d2c64147a18612217424780f7070e0e146d98da5019a0b24262867d000a080c3d083e91901056e024815b0406247a42ed3710141080e088810f0406207640e8980903f460440ac0611301200e07382c08fc71cd48dd45118a22146c59447a587a24a423d0c0a11a2632043a5c0dd10e51c9e2d5866082df05bc30342d387d60b4a381d14f10b91aee31c874a834314740d044cb8f4218fa0a7c27d029d0206140869d02f202021e1c5ad006609f41194081a25202021bec37d19da0f0c98484cb26611a366938d028d0f16ec11e878b0e821e243ca85af04c60fa467d914b10e519c6022894e8a8f1d7c27ec2b30d150dee0b3912312290dce27e85fa85f3100c4af41978d6a0d3c44040c78112207c02f40ad8126031c056837b051a01840e080cf9166022a049d1dd018e02b41bd8089019a065c049918b0346443a063c01b015b477417c837b011218142ff80ad018e180c40180cf06e6260c8ee88fd05660a542a387a5079e1a1c189830d10ae055c38188ff0d19151e470816f1bc2227c2839024815b0a54056416f8e4e1aec34340ada3ba180c4c188fd10060dcc2ff860506f602242a389850e4e1f1434388150db619c43a180ad099205bc2e0853d0fc5261687384ea8a8f477430185ff0a8e203c37183f29307033408b48039006477a0b7c00502de35ea401cc931005161606790f684b30e2412c826488970eb41d78585089525fe33e897e93030a3400d497f8ce6139a175c36705d525ee130897980361f1a12dc239014208a412d43a3840a0e8a3bbc68f24b107a60f487768c63036430682d90c6125de00d81168583006c08d417f841e0b040bf4975a2ae443a482c3850712215a448c34d056d1d6e99e8904814f021c3ad86d7014e365a381c8910e0505be1c5838502de01724b7c06325010d165798a8113760d145894159806205624b6c38116d110b621687a292d73b1402c8e3a92d313dc11749678a622c22170c72305c125864b084ea8b33086c2cc496589c233924b1c3e31e451e767d08e87208e1e7481c49618b3a131a457c00d0301176e2dd8244837f06fc2ed8af88b0f161c457495f8b820f520d1c6e70345113e2278bc685df0bbc88d495da57e48e43c1444f976e113c5e4495b8e2a1362190c321064a171c8dc47458b561d120e1c1c31ca906fe13085db037d255e4ab820d13dd256657a8ad905b226da4abc3d714a9251e1058ca28747411c1d1903891bb091c93b43d784222372180c3d70c65037e06f83008447412411189468a1b499c7d0420592ae14341024957a08e3e8413f902483cb07940af49538a6203224a5c2d5169924664d68525136102b633287c50159241e309825e920b1c6c36848b1920e22c454747878f0e2b4456a851b159d21a64348a1b0a36288a458c5271651040e07e8ed881ff22c408180fe90d314942888a1e8cbb21a432e440d92960c4a06fc0df081901fe3a6800900fd1d3e2d4874e912f24642f541a38bfe1b8c0d1435f84e6225a0c0cd1b06bd05f60c0817c8f0f149c48241c184521e1a095c12b038111b6006846c894b033425247498c2a1d22454c22d1151254600e800d12c123de00e800d11ed18f631e8a78863b23e418e40b5810e02d21b6c55706d91fee11587fa8fef0e243fb48bb845222ea445c615111518c62328630852316c4148494d81121fca4a2c38f13020e324a1c38f071a1c04971456f841615ba2e2c5c51451040e08281031c75082e107820a89eb1cac29b84f4912f1a8444b46938b221a4c9d3468d90a61a3483b494185b2277a0c5d18d03151c5637f871482bb3f3c8668f2f02ba431a49fc8ef214918b6390862c920b14c448249339c6e016475f48038b660ec4401492387c642c2220d0e91396110247ece0711f91dbe3b78be681ff3a2407f8f02924309243bc47e39d0e3e8481c87e3208d247e00990f09237115c2218459141503b6076843e85970a94165417d803a34dc0be49158d163522489c71b0869242e47a8ae5165a0b644e14909a3de27d2345d1c50d150f467f280ef01e60f42345c68b21d6161497249058a3a3142229c1f109b105660ac807e8597114c16548a385b6228a43fc87f1ea523f686a845f08b627f2470c68b0ebd234e47e8aec9163411479780fd1d81228e54a82d51515227616d82d516bd21fe72680fd1db9076643f82ac815f07648b880ae90bf15c44a8450795f2217c4f2444592aa1b8c38a435f86be116c22241878a0e14240c38c3a9107031c067802a8f0f1b6c370866b0f0d21ae267848a90bf0b6c5d84839a7c60b243b782db21291a2e8e290eb0d163e4416548038a8e200a41ac835239e411241acbe31df6105477f41d383f207cc0e9481d847202821e7d341079d206622991008feb204c7d047ef976a2e2c1a78a9e88831d7c12b8bd500ca1102078c60d107103b607680f08f4310fc0768500872b1c041ca4799923624221b2c6ff06c91d463a889a28f0f184c3f9440da13e1034790429b8b760a6a3acc1af1e711d464e1834f136d1cbe01d8eea8e2b1c1c386871108051c0e451931680b7016c2a846f9961e2bcc58982e9150105be1d4816e8d1b417424c9070885b29fc05f89b888530d0c1644265801a0074132868d0e6a244a132c601052609943468735001a00741c98821006a4dfc42b43bb8d4216941dd441d885a) (ReplayFast.packedGroup 6 0x3db2122cae1166e498441688630e464cfc34282712559090e1d88312845713ac2738393224623e2113cc990012091210fc639106501fe01e88a5260e01fc3c8421383fe23c2108c5a707d905a62cf8168837307fc26841a587ae255a00cc00d003106861c5894883271c7c1b6418f84c2228a0b4c5910d0d051611587b4815f0694364821e8127117c2248bf280df4a4c14a405d815e024c108805d001a2cfc71a81d9019a2eb454f80b7001a2ec40a2806f02d22e9c22381a082d307640628501087905165d681d9019a2a7c0c78a4d040e031405b8557001a2ec4306892b176a1c7496586b317160e1c0c98ba70b3205a447881bd0289064e223882282d31cc410d8964828b2da41c18a4d17661a1421a86fb057e1ef418e40af80ba024c1088a4d001a2ec471a81d9016e033454f82070c1e2ed438e92cb17160ef428180af0529024e108805d03b201740068169176a024c54f8193171606345d88baf0e4a084452680b70efa476409e81450d822ea20c9c19300ba003410880190779064e02e800d02d22ed40498a9f149a2ebc1078bb10e4a08445d68515031e064c5d48145232220ac35e81b9016e07620c9c05d001a05a45da8093153e2eb40c78baf0a2a2ec439282110cfa07643be80b710f604f4189416983262e2c366805d149a00345d7820f17621c94108893103b22a7c05b85290efa15b441586bd0fe2108c20f83a707de084c5d6854d031e1acc27c81b90eea05a4235813d04862ea2109c3bd0e5a475414e8551096212bc19f419380ba29340068baf041e2ec43928211126207640c98a9e84230dd410883771769084654f8531153e01740068bb10e3a2934103834d167e18341c1892d06ba2e2c2d186b5031a032443c887710de211c0a180b7017620c43e183c51f722ebca058ba70ab6356c113883a83b3003400c82b6830b16fc274405d80ba31544f28b3f05d603644308bb30c02180c2fe8bb5030a2a7c803871b175e11742b3855f105a01c43dc828f09d208e42df831c830b0bac5d98c550c062ed438d89e5030a2eb41548baf042611742b38b6903b220b4342886311f21a920c2cc550c062ed402e82eb10c22794359851b200e2ebc108818503b30bac5d98c550c0607645da42a985520dd41ae89e5153e2e2c29880bf04120bac6428bb285d7315400e83488553315402e82a910c2401a154c735003a1a244559131052a1fe440f835284272ecc0ec8baf09d627941088157037a2e2c35a85250309076632986591752055c6ae4195801a28220c5c207041226620b8c17120d60f8474d417187be0fac74a41138bee0a4a00cc11300320acc89941138226006a0aac4d507a1044e00c82a5056211b41158313061a04b436b8294803311b400c82b30562044c4bb8295010e15e45064113856625dc15882b308da045c1868313015e0ecc990808e815f08ac15482f6814f1c543484019815a0ac400c80e70716084c11582b302260a9400d86d71096065200cc46d014e006415881550225029e2f9893905660ac421540198566084c23685f30456006415880af0ae2202c4c0801b0316502c7598d5300c22214053812f11ce0bac27340198566084c2f984e3003214840b880e3023105c611581710f9e006c15982130be60ac436b82ad07f204b424941718be6004402284a505590066109801901ca05c40ec452185620acc10985f30a9202ba236c5f30b62181c2d885f304561b8430985a10a42199423682390c8617dc159940b09d511b64c0846c8c271b8436d846d0c262602236c9170b621b8436d82b3022a17cc115846d080625fa3a5c1c105191c4625a92708e171e0c0464705975e119c5d845479eca0f947b744f389e63f442d38fbc89e716a42d790a4886727fc5a982d516210cfe187833f262d0cd608b89fe84eb3e0413a8f73082e4c4c770427584ea333472742d384c2006a13acf5504ea324c77042759f0a03f405b807104ea3e0408b83eb0c5627fa13acf5505a609d472782831ec50b4e1698ee119263dcc19a8f8085a710cc7c282751c9e00341698f8088670a5413acccd1ee600341d384331ef2018c13a91811dc110ce7a48f731f0a189c7aa8361808216a413d823524520fb219ac335082e3b8219ac5fd0c020d843138951001a0acc7a48f55066a393c082827907ef0a544dd433580823d541b080431f0a09ec34685b70b7216ec20485a11ef23d2c7bd8547122a02a419a436187ca3e1213ac4171f01072621981c9110d01f613a85bb00a600cc11a87890f2a09143c587410f221d342d483e909e601f41fb82670e420d82361ce3712c63cc2355c96b21a20f8c85b46918f8a13a232ec4b90cb91a1e34886c28ac307fc028406d8b6201b42e483d509aa0f4c6a682290d5617bc2d086450c921584311888c8c632e544ef86311671196e25c84d28b0b12e4712448f91a626d212ccaa92576269a0ffc2b503fe1fb405b807b061907fe40e8259061207fa12ccdb31a2602846408d6f0d0e1db20ffc389060e21743a587a1091e028411c81ff0e160e1c382871107160e1448283a50cea19dc46482c90cb6073c2c2801b04b214f42958d828f43123c0508389070a34546e18da51b1e16ec8c789b9062e1d3c51a80750122320a3a5c85d0f42241433b8711074a0c2424780f701420e1c1c280cd0592080c2628d151196)) (q (ReplayFast.packedGroup 6 0xf743f2879303ce31cc1838c7e83cf19fc01d801b060e098406d8d1083c720243ef81d18782178209fc49b1941049e940829481eb0c2415b4001827e148c000803b0cfe0c1c2cd80f50aae1564093864108ee20443c98c710b1900060008523027f03d41d3813f01ea00ec2a281d1082214fa0e8c5f11c92008424640018a8a03d401d849b194220343eb85b103a21b9c208853f262a17c4006801d0bc20e5c6b085f5090a1fe466080630bf200041a485712441074607a83a7027d03d601d819f0c2100be01782be817b190409380bc813f067c01dc487007616cc8ef90f5092200b42c685ad046e1e244038cb70952148a01dc5e101ea027c2a28611090e104429f803b0b2a0d84242813f0caa04a4291413f8a8a170c20d861081eb195c04f84870c2203d424f85c281eb151424c813f01ea148c20883730a7d04fe24c84a3093e16ac37b81e703c61bcc04b8403027e1bb42c6867f0a46074433881170bea03f424a83390752280a201c29711210d861ed842f224e34e204fc65706c20acc2aa8403192603d42c686110b2a31c413b87890fba027c29f8c3b238a108c037826a88470ad48ab806f0a79100e2f0858d090e0ad409f82b301ea032c066827b0a661e243c787dd100e20f404f853f0be228342488cb70a46341c2e186cf03ee1a842ca43c187b634e21b0c6571926184415980f5001a189c24382b50b1a01043e887890fba027c29f8c3b0c2e471490a85e100ba0d841f484850bea018c11d43a58ab6156402a83dd078108ce13c823286cb068c339836507490fe68ef8de087df1a849968cc8828f00f40a3823687db243427882b900510f5e4308632878b19ec3358728876b1c749654109872613aa014c3d7078a4b445a1810907da1cc40068029076a1ab21f6c0e70e1a0064880410987ae0f149688b4302120f7e00c91c482130f5c1e292d116860424014c019005104261eb83c525a224c4551862f07ae0f14968800d17922f1c107844f267620a440d8bcd001a113c5db8bc70212065c5e28b8f003202ba1ebd2ab0d3618bc0068b4317921c845d485d507ae4d2c5b6932710e2219c11c884924ee20145db8609089a18b21ebc4eb0436200a1e2d2ab17950cde7e981b11e850be62598033066d000600082f880d7000403543bd8002257a1dac001112d0ece00084448717000442f405b8002016a098c00102610e260008954855700041554387800223421c2c00108050db600088d886bf00042e043498002164a1a1c0010bdd0cfe00087e6866b000427d431f8002363218ec00111090b8e0008562859700046ce429f8002192a14dc00110e90a66000871682e305c446b429386ea0a620cac61d23a106060ca818084e3084c00d4263840e4ce2100c011040109062d4829a847b19b4206423ba3020ada113c75d1dc9080601082ca83ff248432641fb86d225120bfc23b0429025631b882d10c6183441888290a521554390832f13561a140b18483264e4bcc87c809502fe16ec2e986b10c7507d61ba857921cd0726130843305b60b8a0c5c62b066904560c58e45199a3d9408a8f6d082a3daa08acf411e9e3dbc08a862b1ed504567b7818b1c8a33347b28f4f06c23d9c08a80011e9e062c7228ccd1ede09ec7b280411ed6151c204868d1ed216dc2f88c3b251a07220c5c18b0b660eb4138818b19263b4c20c8f6a83173d3c0c582791e81062e7b2818b056607d406281dd1ed63d3c1f3840900ba3da42de91d083eb01c47a78f6b07ce04141fb418b9eca045676984171ed503c605f8a8081bb19dc21d40b9a5e20324437813d0f861a5418740a18dda45d204ac38301e101f6151834303f21c0a03dc92f154d015e82385b92071014600086e7112d00de42a85890f6500160c58ee91455000642e83850716000400287db0a79001600d8200800335bc6c38001014208e41c381f503f60e1413980051ada00dc0288305051a35c41da82c90ce62412028c0051ada00dc67093191afe362c2d286a10d76216c3c9869d1a1500de0508239060e0a3401b40058002001426280a1062e09cc11c83891b1619bc350828d15dd0016050831705ca0144002830e80a33384050827300f5001698080018142000402b8d6f04e60014028407b84720e24149858318f50016002803b0002028402b8d6f04e608e468582350f161d044c080571ade001400085a7014223ec63d835f00a64cbc03e405780ae028411c8981014208e41c583850526099408a853c800301ec02b8001000a0e1c1c582b72642125a02bc0b70ac100060008309014208e41468db3006f19bc4824001814200146c38d2f047a1e3c41e87910eca1e243ca879b04c6037467f807b18d6025471384a3006e0ac46b38097057602e414f800900ae00042be85810bca179c695820704821da44898660812b02846c38d2f04c608e41c48385060a36841468db3062e2b9a03dc56119a1014605085bb000a01ec04a87ab00a2010411a81ff0f1233546598795062e089a04ac56101290bde32387b285df133c64a42eb81c6006c0d686d6844b014c1124129899e04a215fc0fd018104a62538489004204a20d9c2bf036606c478b42bf8eb2423a154c12505dd06be0d78efe848b091415482d7139e0c7c4e242a993ba0c7c5104245913a0b5416d8244853b26ec2248b0a851f1d142174271896a) (ReplayFast.packedGroup 6 0x89637682250af213aa112c6ed0112068a0f3c6d7021e04c20f1c743102d074e5a689c916962d3c5488b390e421e120e8c18324a2002c1fc4183830607440c08711001a074c0edcba7089227920e9c459272d07460c184b50952002c0bd81830016062e21c86170995061e7888f0f1e26078c7724183830e060c47e41878306060400588590e1a324c0c3800b0306060442c84bb102d061e9d18850830712d4005871103064b9c380885902d22ec42238ba683071c4432f845908ae27c20bdc6af0a0a14240fc9137118105a622b8443177d040e82190491f42078c7a840ff82fa44d400d8187010a060a03bcec11246432a02cc51103ce2c8a01ac4cd165214ac58d402f87c60f847bf400b992621343f681d3033e16cc8ef8ccd21ea1244007822b001625ac01a82b10d1600bc081805910160f5426d84dd00ee1cec14a893b06b6045c33140598d16040c39a873701fe0162081c2610ebe2b0a07fc00d052a069a02cc0ff1c5a10840bd402f8b6643d4007822b006a00bc88f8e130c65002e2d990f5001e08ac00580358dca1b7c1de836d09aa0e1c30b86ea801716cc87a800f001600bc18085b321ea003c005802f002a477c3f6819f09b601642c8803480b30f4c3d78617053e05a44cf8786805f202c30383d509aa0d0a005c5b321ea003c00a822b05621a2c0058ccd23be074c017839b1016229c1ea84db09ba1e1c49d873a805f1bf400687350e6e0744286802f08323b8a017c45900b9002e0cf87ed020609d4115800b0b6643d46668e2d03160ac42ae8125073a076c02c81b1046608d43c487910eaa00bc80682251fdd00be0178419012e405a119d00b209e406402982ce83b7157471f8f3d1e0e3bdc77a8053057609020c5c2950315040e115800b0b66477c248810303c6098400b818b85622382081c7ed03b6333411581031dae102c76c41039dbe38ac2d990f5002217c420284311db20fac15881031d9e062c8e2921500b9076e00591df09221fb4119863903b508ce3f684191efd08ae49291de83b7144c063400b83a6002c3f68f83033e3f4c8ef8491199a16cc87a896b21a2431c1f587b120f1002e66681d300163cdc71c8f2d07d6074c6668e391e6e1fb476d8eed23be12443d88f0e80171fb466691df0922074c20c90c91f9a3afc7be85a9050206c42598d2b0f22002c3aa802f2085074e26784a90895069e30d82fa8333059c145416b868213fa027c2af009d051e0c680bd0f920cf2082c38106fe2d92068c27b0b522442063cf5b018e034472140c7818e3d5c0b58f4c818f3d340688e4307ce041431383a71e7e031c4098417081210547688f591ebe17c4683880f0aa5041679f80410b5e3d340688e43020a031c27b823281a33d6c6668f571ec20f9420b84091e9a3b447ac82b500860acc61d80a901a2051a0b5cf611eb60fac082828700e205ac1fb40c784f20a0c79f405f8de2017c06384e880bf017c006806f0de21cd48048d691d7a0f5c31991df08020952063c05f001a01bc35788210de200740d3819909020d8c1a3828d052a018486d92810f5e031c0ed85c9258d069e02f800d00de1fa402f85fd001a01bc30086f1015a0ac4146829500c24a043fc81d3055a08f4394405f8de2006c11581a704ca16cc006801d06ea17f464983b100be0c9a0d3d22f034e1d7c1ba8601113e006c6f0824309760eb20d3c22b04a2094c006801d06ea08dc1528151034e1eba11bc619001a007488081fd1d161eba115c93b10ad07b65cc8b0283d7455c275873307e507a600c91d080ff1694140807e829f40947438f512066053c82141138c461a2c71e811283cf149459041038cd2041408141e3807a22943c887650f12201c1e483bf0a3e448203bc07710fe078c4528789100e079c0928639259e11ca0f3d04b01fa3cd20f1ceef01fa3e8a0e8c8691c3e24642938531144505ee006862713de279422a904512d23f3a0adc3030455051e8e2805c827f0b6c233872300e60cc40f4929c826f252c5834133857207ac30e412f824a051a093c28d052a018448340018002228208fc0010869046600092f281db00043c040c3800205ea05ec00103d9027e0008746810322a41e6403b8492049a013c11901d222ba011c6190d262f5413240038336075a000c003090a1784013809f0c220fa42c685a90b2a01c401183cf000200ec05e852305ee022c33f811f02f202047ce80f701d902f6097867f03ce036c98e80bc811712ac17740278b2a17d400080430bc20744001803b090a163403180270cfe1a743c48807027e148c25584cf05de178c0998137063e022a013c001003600ec25f9281004e056c061821283a300ec0e893010c210746000803b25d6321a097c49b1aa20e5a076c1a91a6d000e01d85b1013e184400183db0bc1000e0f185f503a21cfc41f8001008600ec00185230956027c30883b70aae15542f085b905a645ac34d84c101da2fe45fb860f23ba350a076c03b0956191c00084c106a21ba42e18089081e128429f867f015221f4097878301d9078e2f0809f0c220e943f28793096616320e8c09f03a21842001c0010006012c2da803a80071844001849b046e078c05e41e783ce00ea11bc03b0cfe079e183859a8007000c3e9873f03a1000e01d855b0aae15640f18ca1017a11c42378003001215ec2bf83ab078e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c12000c0450132194434d802d05b60004523833316d201d43e0846501d9000609e8045001e0054008815302a201f404c865100fe02740268049000103b63c7822f1cbd000616d8005052a141c26183ed14fe119403a8163031a0fc400081ed01f2137c1e887a2813b194414a86d915e1026603e800f002a00440a98045009a0a54084850710ae23fa03ec045052a013413288ed001e0054008815102a6012403e86f11ca6026402e875f0859026612987af06363a2a03ec603008a0a54026826511da003c00a801102a20124729825d21d2095c2e38099126a0c2418382b700fa0a5c164847f0689026642b841d15f1022e60a8a0305b22d5a03fc2950a79010617a815c807301fc02080391e3901fe3978fbc80af43a4436875e808f2f04151826e806f003416080e900f500c638e895280531d7c5ea843e801304743ca831704e60bb400485da802701fc01b8f510062004c82484a3001640ca009c0471d0e411c7d08f51005212cc3c8808b002616d40e54031806e01fc7a890471f4216a41108047079e3a1c81c83e300aa0e64018802908d635e4259879d05f21e243c8878b041a05040ba873f0e9a1d0439e837d01aa027404c80ec806f411c03f84910052011c7438fa1079e00cc81280572066013401b903907c603c407ac6a1265503c62da904880ff01fc7a880f5009a00a425683ae80ff011c743807f02f2409203fc0471d0e00c401480f10ec63e8407f90490296048c80d90470cf201fc254886b207101fe1f1807e81ff03c43b180471d0e00c40a581490246406c07f8305206640ac97581ae81e31e3c0238e871f4212cc8234029808e3a1c08180f1209212fc7a880310976124482383cf005103c60238e8701e204a47d040f18f221f6432981030922011c7439047079e0e5c81984bd096a03c2081d043008e3a1c08190490c723e8401985ad020e3d44092849d02561e243c8878f100e1d9441e8475029a1c4c27681a90a3e1b342a7904482573e840819049008e3a1c094c3c32049041e0238e871f42411c25990470206412482180471d0e1e443ec87ed19e240ca081c1031ea2015c26290328207011c7438fa100660f3c812813d02f2053c823869d0f221d346ac800b207103fe1d380f5808e19e2078c1032089011e07a930120923e842d680f11ea2409402390470d3a1a843c7883d0d764bf482140f580ae40ca078c0f1097a40cc248801b208e09847d08041005103c602b8cd92065015e07883a7007e2604030805701ea073415980cd047503d602b80f1074e00fc00d81ad008a19c40dc80f50ad217c407f40f58972080c2c2405781e20e9c01f898100c2011410290471f420104812883504aa12e4095810706f2015c094867109a6410c014887d0bf2126494890490ff603d2094c4b91f42017c0288e5d245503c61d3803f040a3e842d790251d0e152c14a8129039e3bfc41a8255097203c4056881300be01440f0822281e303c49f841cf825208141d3803f0a960a5474390471f4216bc0208049039e44b4054865b0ad1073e05681cf16264114295802882533a1c02980551fd240e414a875f074e04a441a8569250e30ea094c3a7007e0a5410290471f4201041d390e903ee095409490430052059c24c9123060e41220fbc4b9056a19740e7804920560774929801901421f2c21441b9874e00fc0838980807f081401f410782ce13542e4928d21d608a40318045250203a400c891501021fdc32d81b9106900a6014803f807e3d42014d0330fea152c1bc896f2066041c82484bf060e00a47d089810572204c46f8378820f40cc81286a10faa0de47d09025046a26043c7859d107a087c821403f9f4240cc06d8791039600fc08341cba08e40943a68fa1027a3a1c14a814f0a9619e40bc889510823e4c81c8fe9099e04a40e541079f4240cc06d878f107a07dc824813d04561a6c08384911f26126c3dd9042820f1a6c81980db0f12201c2d7881306f233746559043099204948558471020e147431a9045096e0d42115cfa12066036c3c7883d208e07dc824878b0e821e2440385af0746337465590430992049424d8471020e34ac2bf851d0bba41143138225896e01420fbd047204a40cc7d085af0d421aec25183a32086337433c403fa08e40947d0903301b61e3c41e85af007e16dc11290490d420fbc25181f70c4e1b344054225844a17244c042258b22411c7d0903301b61e443ec813d074640e434d8d6109220d447c940a784ee09f4740403b814e028437186dd0dce0c64093803b0519029e05086ed0dce0a544c0824d019d028636e86e301061bb491f80890bfe18140d183890e1a23540f4812710ad020e3768083011218142ff80a10a82029c1c440a181061bb404481a30c0a17fc1d984e68107213411286ed0112068c30285ff0c061b8c36e86e70142020c2a084f509ce0e141159025203e24042048d45204508ae283805d00de188c31f823e8107028442686ed0112068c30285ff0c06089437386cd11fa029c8879077204a417419f80c70106017430e803f0c6a0a3a112c6050bfe1bb404486e30dba1b9c366884d108623fc1af928d19ba32ac8bf894d09920e1431a8761086e08942a091dd0ae6353c0638553045608cc831906520be169409285cf08e508ce1f288be8457154c063907720ba41c439385cd1131) (ReplayFast.packedGroup 6 0x2424298825882473abc0bc8f70823b0ddc1b2410f81fa26ea085c9a3137a14a44e141098b66060c1d640eb834e00340e140e38ebe01de04c805c80472084006801d003601dc4878f25126a19240cf802280ef038c00d897901d614d404c884d03a2000c03b40eb92f2038c00d800d02e226ec0dd8c93056a17a408487e3201203aa084c1a709d6124442940e38036038c005826481d70a7402e801281c718043af90e911c2059c0a281731d15019690f86328053095c032802880b30e4c1b484e908a60e32026ca3d01d62c940268b2d021618dc41688630ed62c14084804f0e3e038c4df841315ea0e441ac8aed0d0a26ac19785df00b1042e545893b160904263288b04809b000c07580e311d20424048804d1d81042608488f70345042607580e311d20ee4048804d1d2d03ae1c98b0481c72c141b481dd1609032638d820702fd02f65018c1114ca23b460a8467200a04fc4148b13228602f43b3882704722d5c04582c2817b30449d08b7e816b0d24340409986f2010e0428de10086460440a8de08087378440a80851bc24a0402185f301320ac4189801b0e96503204ccde10de21804301801b0562218420683130af20bfc04780990995010e0428de12502007415b801b00861c0405a88ab07ad02d62f6801b06ee1dfc375940d2472028c9a580c88087378400d828d056e0ddc1ba835d06d20d34421821d04ee0214940893d008602d412f929101d6440404781f9017a1dfc11280c9923e0b1205ec6af0fc624a205ac843043a09dc49e82b7069a0da41ae837506ee378400d828d0086021400e80710b221edc48783d7200e1c648be864f03ca233a021cde100361e3c3e08843010a091c0718043200e327c484871b000a298c12c81d30c620634298873907061c3c0648877057a05dc05e40439bc2006c02186010bfa0612021c7890f36021464f89090086290c76380b481c70c54421869b066502d6272856f11d6149441585e70d6a1fc48b3915d083d02166f0801b04c2021442181ad016a1a6c10e828d005a4e8c0ec810301c60c541fd8303073e24f2071c1d9001a1edc12f40b59bc2006c006828d005a3acc0ec80b501c6086c8aa87b70639040e00681e9131618840f140e3816a040c6f080871d66365ca0581ad05d6038c43e808f0f2e0bcc46284e68207006c6f040b59bc20de400c84e909d64e8c759801b035a03fc1aa84d9016a12ac256847908f60b149a580a3099503fe37f87070e1a1a640f4812681e3165c17e82ac815b1ccc88b405f84fe00cc259826707961e2419783f480b30cbc1314035841202fc1da400380fa02b403e850f01e2000c01a821700b2066c08181090a56270c51f80ff0ede006c02f81d516260ea403a8e9281ff28fc4e1819b042e07545898091075203fa084c10300062bf2081c07d00064eb401a40ff80ea3a0a02cc00300b22c7428b8b2280b314ac28d8b18800701f407f93ad00fa03fc287800300b103fe07f8525160603fc28d807d1602055c14940ff81fe0e4c58440ff80fa143c02c819b03ae2c22078c93100fb01f4458850f01fe01f4458839312ce01f60788109160603c408181090f3214b403e8b1a82130e4c081852d15fa040c28e81090cfa041a084c3931601041e1bb84f4820703c4544850f01ff49c453f40f18a4e3ac453f40ed80aa056206cc6150329024e22c8092806300c400d404b80961aaa058c803064102a6134824081372054940409982f611a4a06404f809e2c9c1c98b06809f02a4595845b009e2a3404c8b2f0136065c57b40a9809e2a3404d8af7031a0264597834f0e3e00340af89c08137026c05489c1160e0d6c0ee40a995c60264597804f151a042c06c8b2b251623b409b409ba43a2c1a04cceb1160d01f635f853b036d013e49d8b06809b28f44df80751621012633386750e51010e0218180808b0f8c3d8404390b223f2017c02f1ee900b600d81ad005a026c0628212805b06b40888085021e04c43ab402b808602a40be810f010a044401881ad051a00ac10980450bf6441c01682cb02da1e92022c37b008a16f48804045808a163c2cb88bb0b0e02c2022c02b080a1ffc42c813b03bd00c6088822d03cd00b61578936803f096c3124015a1ae004a007c04d008a00042a580450f8e0134000800f002a00440a881530092240414a8b0d150214b400f89bb017e3c0c016815b12ea227a016c65115f1007e022804903b248cc9558303113e0fec8d04001808a012408b800f002a00440a88153008a0134024813d00fa00040188099005a0d9c1e8868b003e49dc0b99123052e3a2c0278307028a181472981eb000a0fb4078876e81330124022800f002200540a9807d00020544026809906060c2489180ec81e32bc453f852f07b103b627184e7013b1cc445e409980620d4c00f80990d2e094c31085ca813301fc04c83930ca213aa04cc507107211fa03fcba50fe500c61c8875300fd00969af835d004900b6000807d008a0124008835306060da489181990a79000603e804500920264328807f0ea600040dd80450132394c32882951371000609e8045001e0054008815302a201f404c865100fe027415c8005009a00b400089e913ae26644d389f1065626e416e87a70f1608bc076852d00623efc01d89f481db0ea44f24001808a01f404c86510002295c5b9832b052a)) (q (ReplayFast.packedGroup 6 0x435c90e8077149624ec75880a1145901de2b290d701464874413893b1d620da49d08077128a2ae450b8c16814748744138b6712763ac454c819716fd02860cb8a6480fb24ec75883930ca20da49bb838d0dfe1bf40f7807d1336022c02c805f04da0104909834705ca01fc04b82d9182626ac5be409793b20324500407f96aa26ac59a407da4ee237492b823900fa299460a8c170c7a120c5bf407da38a0a5c93b823911ba01f46078b9d156a298490d8b7a80fb471414b88dd11fa01dc1748ab915324e84516407794962e849d08b6680bf30344fe82d916a101664d48ab705b22a4a020cb9f13c20b6459d4039808201c408b804100e247d40ee8039008201c41e78059192622d202cc29515f100e60208039008201c48fa804100e20a54020800d0026077457c80590006324c00f83a907da15e4865405987d20162020c04100be333400f405f822e0164020c04100bd00ae14d802a808300b4020406784e20c2a020c01b010e0b4c1d3898100ee010404c801b035a4e8c00980190be2236c6cb88ad00ba4d2c08191d111f21c3496381c480832604875819d28160b4c00d808700ee33040b3806703b20e9c00680190be203fc1c3804106f650340f0869b060601f44b04041a1d60674a05816700ce076400983a7001a00642f880ff03d20e1c1bd940d00ba078418183a900fa1674263804080fb15440b584dd015d01de0d68013074e003411f808f0a16037c00c80a101b61b540f0878b0e8201dc2d885430d424c1419689150f2e059a03bc1ad074e036438590eb01320174409839312e5019e4568a1111b6163c033405f9cbe16bc1d380f7003247d474b83cf03ba39e400982310f1a1ea43b882dd1ce20ae414a80e280b3324c00f40558baa17640274053905e0472008c19f0021012e3f6801e807309e40094033a2b202d2012c00f1151007e012801f004617f4300804b051a35242df8166804b007c31390a50096004c15c84fd1e3a0b7c7de401fa14a012c00f8013004a0ae40198f1d20ba1a2c14282b121063ef427982310f1e1e343e687a905ba03f4757840700c60a3401c86cd017e0d5a01cc2c704960ac494080cf111601244124033804a13f40254025a0ba00cc13090a50096004c7de828d1a92059c18a9123004a014c15a80591e3a0e7c684402580aa012c019828d1a92059c8918fbd214a007c009802505620ad48088f1d0072025c68487890f36016464f80d109be15f452188e306ea0a84484819704b10166182893e804b01540258033051a35240b39123062a093c14a806309e63ef482e8261003e007484182310f1e009403f82f30f824f8c199888303ea1a6c2f5893e80ab012c019828d1a920c542798fbd20ba0984852801300aa01742ea839f046101561b4805380960a346a48167224643ac127829500c6007c00e823b12861fe407881c7019d00ce852804b003e004c203875f0a7a3abc7fe801700a6013482e8eb112760e4c7de84f3006602a402f82d90baa198c1b5804e8097417402a804b003e004c852809900460a140b089ba80ab012c009807704c20da41c786ff1f7a19447589093214a02642dc874f127e16c417f805880970154025801f00dd01567de801320ba09dc02a804a80b726e423e8af880ab0ad4159894501322be2025c09900963ef4009905d04ee3c7400f8055021e3aba02ac01b009701547de801320ba09dc01c8f1d0572424c00f90a509e60264025934b052a0a3411a80f50d4623bc34f87890f1a1e2c40387a90e8233b4314809b0b623dc416e810100b631e43a981c117162ed417f81190d6a4284437812f0da606d4368405ba0ba1a7c477801f1b9e3ac41c982ff21420494274888f09d6132405e8193092211c202acfbd0026417413b80390d36012e84990a501324caa00fc0131f7a4aac025826100aa01f408890a500724174146801f010a424c02e85b9048e1adc915401f80960a340d690eb0162028c4ae807d00960a3405880a31a921a3c2e4801f02ce015408880391f7a098485282350f221d540ec8f1d043607cc0f880f70562404404b80c109ba048402d90a28163012c006811303d1028e03e804b051a059c87581ad00aa044400981d9043607c48fe92ab001a3524051889b224602343cb82f11d160ddc1ff83fd0d9602be39d829880fb0a54025405580960a5401692ab00263acc9d1915505c6017404c90eb1301012e9558fbd001a004c00d89771d5e4e9406280cb04f24174025913f0436166409a82c10246039445480b110ae2bec26f8adb15f206ac573404b802625dc0668fbd00363abc13c807d21464aac15a80190142420c2a680af0591011659c8941172900460848011199a324c2d991df21ea12a44994011a3be011466687ed0016324c24884a9096a41ec008804b1f5e1a9c094404b9c5a02ec0258fd900aa3f6a05dcf471e8a01561448128809705e40258eed1faa3f1419b828907c603b2025c17907760aa47eb84ed09de14047e540458d4e477c6668129096a060c8658033199a1fb40058c93050216a4095813923be124425a804520f6012c02a863901760f0c97d88328177031c0c380bb215504ae1408ccd02530a540014045a0fe42ec022827480ab012c02a80c71eee0f8c07a40558442229402a87888097012c83c80f5216d01561ce812507761cf402a9068824f) (ReplayFast.packedGroup 6 0x58c57484df15d5008618680250625003e007877900420202042c093088e0212016c45f010d0036006802c80b7003402d4045801a0112085c00d024d0426006891a82070034085409b801a026a00ac00d0029040600688e4800b0034002406f801a01ba07fc00d048903f6006848e81f3003412c40f7801a1dba00ec01d02dd03d600e895a81e300340d240ed801a251a074c00d12b1039e006891e81cb003448440e3801a198a070c00d11f9036e006857681b3003448540d7801a09aa06ac00d0ea10346006820a819f003447a40cd801a23ca065c00d118d032600e8836818f00344b840c5801a213a061c00d0985030600e87f2817f007414840bd801a14f205dc00d1cd902de0068c9e816b00349ab40b1801a1fe2057c00d134102a600689c6814f003444440a5801a26ca051c00d1345028600689b8813f00344f14097801a26da048c00d1349023600689c4811700344e74089801a2792043c00d1375021600689f681070034510407f801a27c203ec00d137901ee00689cc80ef00344cb4071801a270a033c00d135d019600689dc80c700344e8405f801a266202ec00d13e500e600689f48047003412c8909148609b4022401d803a00369558023007200343be402380ba008c14a405d92f6008c2cc800d00f600e202cc023103d01460118d428093008c048801d0e621aa414680070b620d0c0b7403d82ce0a32015c007004d002672c80110011002e003804c80133a8c74e8e91082e10542048e311d4e3a84004858b00563a02004c1151d46029c01e800b046a1e2c3a0878f107a1e242d4804900a23aac35086bb1d4a129c267848b1d1e00242ce8e6a80a312dc00380508093002c2d480a71d3e34ec740402d91fa004a013cbb10726009c606845d00b1009e4ff92ab1761008e011801b0072060c02f4023805600e4016801b04c2009c00682550be2236c6cb877c801742340248ccd210a008c0248ccd210a423400584150812001c847908b02fa351429c88fc80933edc846800b000e00444939085123a012420a8409211e422c2c585f1022a203c44990908093423400890850047105c78b400b805640b2003c0110092002c00686270132018c0c084250c2e017490a8023000e3c949b6846280c70e4c005801100920264006900903b50176005818a800f098400c901f20524084108883f108a1cfc3c98007046a3e6a017cdd9009600bc72540498092016600c801280930044024800b1bc10126666800b006e004a005c04921d6002c4c082648093185c02c801b00ba3c940b385c9001a018c9408603003a18042fe87af0b7e012411e405d9302016614a802280930a34020c2b1122900de04c801880634a44014402b805600e401880e71b2e0f7c457403180560f7c015803901ce00640c0913f1002324c021402b92f6009c01c802b022e003400c8981199a0214875940b0ef900ae4bd802b004f009c0ee402b801a00e4015801912f6115c14a804c805700ac006897b0072006422b804d019a02dc0888a5715522d2c103838300620d741bb8b9517ce0634298879f0ee61f0c90c82bd013e058c0b28b73014a2f4a018c0c500620224033402b801a00e40b4801992f6010400c8041005602240ee805d01ce47448e991c5006e086c89f8d9710060e8404380c50f5a019a015c2b1008200ac02e80e7238a00dc15a8d96806f060401c402b8082009e9508701072608640068039006e0dbc01380c50302296404680e9023600ac36b4041808201640114041808201fc5b48049176627942838a4d00ca2ebc38293a080cb0104283807f009223e45b48bb30d0a01740328bb500de1d4c5c586b500e20dd475c80e1175a2ea432c938b0a321d6a038c0410a0e01fc024806f00ca23e45268bb316d225b44f2807d153e2ed40b1820d04c224b402e875317161fbc191807701860b9c06a80f901ae050c11340658082141c03f804911f20174038860500ca4be414a4077869e1ad40c681630e42051c08f82970c1647145d34049808201240298bb4809301040248a9f149a27941068097171601f438e834f00ee01040248a9f0a5e14a40418ba880ef1f8405c867717510126020850700ba022c124801d00ee0dd43df87e900920a940a88d5c812f010402e850700de1d4a045c041051a141a041c4e1175d01fe020805d2696141a020c07d008201fc4dd82d915ba48741c988e91d620da48b68945052e1be203fc07d05b6072490e89e107263ac449d89fd140626a40fd8297015501f64ff8bb100822c440e4921d173e01f48e28eb1182a0e4c49d8c0d21ae488c55b407d93fe2ec40208b11039248745cf829707263ac449d8c0d182a2adc1a7818880e301c41e280ef00ef460414a407186ee0c34189812d000207fc01d839480cb020c0e2405fa4a20a5202cc603008201743f1804100ba016430c835d00c9016602c804100ba00741ba8295051a0184940824b019e0c2c32487ae80b301043f7804100ba46ec38c829500e22a7c4f281e5175d0106476807d00820e4c86b404180be010403b865100b1017e02088270726017a03bd3bf243a017a02cc04107262e74607893b1d620da44478ab518220d3c82a40418ca201f42b290d700ee266c49d8eb126ee0da402c808b0dfe1bf41c6819703de01049098347012e0b9403f82d916fa4e8460940778aca))) (q (q (ReplayFast.packedGroup 5 0x17cc1588902801f001c012800f048e093c14a8ccd013606f4014800d01c2006400f80430752059c26b80bb1d16030403781f50045003e0038025001a004400c8009008609440aa816709ae1a2c3fe800f1d160ac435c8312804b233400ec007004a001c006828d0032007400380e10022078404c801f117243ac0b3806d075202b440b80bb0eee1a2c92b82b108c1007600386050bfe0034000801d051900a614a81bd06d201bc0588352804b0004006402180120adc64984fd006d0026004802105b20b54005402180660004010804f019a17a402e4021804a1b3400480330042029c00380a1009a455c1c7893b071a035c37f86fd0146036c0f88215012a20a407e87c324260c9407480d505ca4b62010c0250e36002401982d70042455c2f4893b0106019c068801b015e0854194882d069e109c04f839100c900960198025005203143018038805317a48ba80ce804b01c475880a08013001c0128033017a455c004889d0115002601980bd22ae00040658025008e0b6c522800901fe11445ad8029002d002601280bd00a600cc00d8047004a0b6c5228073001202f41c8893b167a0d3c0c74047817a24ec01280bd008e014e75880ce808f024403b820f0002032c012833100c6175c39180bd042a14a4416882901da109c3e186f50d06023403d8391224602a4172818d069e0cea012c04715be02940198001009e0094003804d08ce036c93088290f860b844698eb107220e3c49d838d01b203a437f8a7b03e21ad40c6834f24ba0cea023c03322ae0092019c369004b001c05e4021800e0312000c0070002194405e400180420004333867502660d22010c0010e1200843a480250ad60322012c001033e001c0109277002e1c2416881f903e601ac1db86fd22720b340fe81a1009a006c00c88ff15f602840f68db90e4a49fc96940218002008425d88b9006d00864618001000e19d401086c70c0d008602380011186008433a86450e1200cc8c98024808f000436280c90b9200960cf80368043471400086451186001c33a8145262a1102000c021000e1944061801b00a603dc40b897b004a0c3418982e5027a0004096805710da20643bc8297054e0a8c0348af108c24c5c19a81050b1203d43988ae901e2011c06e810c808f1ad41648a7f0012051c9c680fb02050096003897b00421944061805301ee205c45b834d06ba0dd45788a7f031a00948808297243202ac3e4877b06960fb42708b02804b001c07780f305561cc42e881971605008600386510186014c07b8817116e080400b82cd05a2011c14b80d303fa03bc578837106fe1ad4010834d06ea29fc00281470156) (ReplayFast.packedGroup 4 0x1cac29b857503e607bc3f586bf0022041c33586e9017e008c1af83fd006e005400940238d7e1bbc33580bf10fa187c1af843e8043026c001c2950f8e008c0108011052a1f1c011800d0012000400c803700aa000c22b868b07a213f40aa80df219602cc88384cf09ae1d841c54021804200b400940218042004a01cc0550015001e00380448067001c0854031800e03e2017c007037d00a600380e4803f001c00f4027800e02da012c00700fd0056003801480470a543e3800a804307442a5401f8002031a00ec0071015005e1a780b8802b04240428026801f0e4c006c007003a0054146801b002e070c026800f027a00340088019001200bc02a820112fa13f406f400f803e003c189830b0c92001c37080c10db60034008835f006d007e00783130b620054007828d000e00349708020801f0054146836906ea0d741bb82b5002a003c00e801b002e013c071918f03750056007801d000e007c00d90e90f8e070c0268025002a008c00c82b506ea0da404c802f00aa1b0c53f884d0362432a012d0e90061008e003801f003a006c3e3804d0386003c87480150032376404c8171005e01540258c93109a06cc4cf85c4803f003c003800d00220064011801f052a0784335809b0631008e2e48042803f0064008800701820a54021809b122a)) (q (ReplayFast.packedGroup 3 0xb401f400981ce0124189835d061e205c398809d0669000600f8393004a006c00f8015001e002c05a80eb0026002400c921d000201d4080807100fa008c04b40018032000401c80eb1d85004e0758012804b24ec00f400f801a003c8ab801e801f007c0088a3f001e002c1b7835b145200d451b401f804a007c102802d88ae117c04440258056009400f84590409007e57c80a10016119400f869b005e016c00d8ec2803f0284005801f08be004a007c00f00bd008e432882b108e1af441487c30a521ad41a78fb903224584172813d0ca60da41884015801a00460018011002a477400d8051016200ec280808e802b) (q (ReplayFast.packedGroup 2 0x1640308009000e0dd40068011130201640308005001306f43a9801d04bd001602c80b101ce0b4c0008005000f0d4c9a58f8e800b00341c9800500b22604169800901620004005809900824d2c1c98011013200f444d8079001e00a40188007004e00cc38d8016801f026441a825519820e2a005c0190056) (ReplayFast.packedGroup 0 0x300423334006801105a6000407380b11302)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29359 : (runProg 6 (evenMask 217) (s29359,get4 s29359 0) p29359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h86 h88 h90 h92 h100 h102 h104 h108 h116 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R Z7367 u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R Z4866 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),(R Z5777 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6619 u116 116),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨Z166,Z3885,Z7688,Z166⟩,⟨Z986,(R Z5063 u100 100),Z986,Z986⟩,⟨Z2121,(R Z5982 u92 92),Z2121,Z2121⟩,⟨Z3012,(R Z6795 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z367,(R Z4326 u32 32),Z367,Z367⟩,⟨Z1287,(R Z5263 u32 32),Z1287,Z1287⟩,⟨Z2330,(R Z6159 u116 116),Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R Z6953 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4698,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5628,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6379 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,(R Z7157 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R (R Z7503 u88 88) u92 92),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4898,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u38 Z1949 38) u54 54),Z5824,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u127 Z2850 127),(R Z6691 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z218,Z4034,(R Z7748 u104 104),Z218⟩,⟨(R Z1048 u22 22),(R Z5140 u32 32),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2154,Z6027,Z2154,Z2154⟩,⟨Z3086,Z6831,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z411 1),Z4484,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1388 u92 92),Z5303,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u38 Z2359 38),(R Z6203 u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3269 63),(R Z6998 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4748 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5670 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6438 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R (R Z7543 u88 88) u116 116),(R u1 Z45 1)⟩,⟨Z939,(R (R Z4955 u32 32) u76 76),Z939,Z939⟩,⟨Z2029,Z5853,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6731 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4104 u76 76),(R Z7799 u104 104),(R Z268 u22 22)⟩,⟨Z1153,Z5168,Z1153,Z1153⟩,⟨Z2179,Z6070,Z2179,Z2179⟩,⟨(R u127 Z3154 127),(R Z6865 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z463,(R Z4536 u32 32),Z463,Z463⟩,⟨Z1480,(R Z5456 u32 32),Z1480,Z1480⟩,⟨Z2386,Z6255,Z2386,Z2386⟩,⟨Z3320,(R Z7042 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z704,Z4782,Z704,Z704⟩,⟨Z1787,(R Z5730 u32 32),Z1787,Z1787⟩,⟨(R u113 Z2632 113),Z6519,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,(R (R Z7254 u82 82) u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R Z7648 u92 92),(R u65 Z117 65)⟩,⟨Z970,(R (R Z5017 u76 76) u100 100),Z970,Z970⟩,⟨Z2047,Z5891,Z2047,Z2047⟩,⟨(R Z2990 u26 26),(R Z6760 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4184,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1205 u22 22),Z5219,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2280 108),(R Z6114 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u118 Z3214 118),Z6900,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4578 u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1533 90),Z5506,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6326,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3413,(R (R Z7115 u92 92) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z728 15),(R Z4839 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1825,(R Z5748 u32 32),Z1825,Z1825⟩,⟨Z2671,Z6566,Z2671,Z2671⟩,⟨Z3647,(R (R Z7308 u88 88) u92 92),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3699,(R Z7392 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4879,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1925 38),(R Z5781 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2806,(R Z6631 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z188 u76 76),Z3983,(R Z7702 u116 116),(R Z188 u76 76)⟩,⟨Z990,Z5069,Z990,Z990⟩,⟨Z2131,Z5994,Z2131,Z2131⟩,⟨(R u127 Z3045 127),(R Z6802 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z375,Z4362,Z375,Z375⟩,⟨(R u90 Z1333 90),(R Z5267 u32 32),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2344,(R Z6174 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R Z6972 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4716,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5649,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R (R Z7176 u82 82) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R (R (R Z7509 u88 88) u92 92) u116 116),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4904 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,Z5828,Z1989,Z1989⟩,⟨Z2866,(R Z6707 u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z227 65),Z4044,(R Z7763 u116 116),(R u65 Z227 65)⟩,⟨(R u86 Z1057 86),(R Z5145 u32 32),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2164 108),(R Z6035 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3100 108),(R Z6836 u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4512,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z5309,Z1393,Z1393⟩,⟨Z2364,(R Z6211 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3292 127),Z7012,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,(R Z4758 u100 100),Z671,Z671⟩,⟨(R u38 Z1723 38),(R (R Z5710 u32 32) u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2545 49),(R Z6455 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3547,(R (R Z7227 u82 82) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R (R Z7551 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z949,(R (R Z4991 u32 32) u76 76),Z949,Z949⟩,⟨(R u38 Z2034 38),Z5859,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2947 113),Z6740,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z284,Z4122,(R (R Z7820 u104 104) u116 116),Z284⟩,⟨Z1168,Z5177,Z1168,Z1168⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨(R u127 Z3166 127),Z6880,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4544 u32 32),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1497,(R Z5460 u32 32),Z1497,Z1497⟩,⟨(R Z2395 u102 102),Z6278,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3335,(R Z7052 u82 82),Z3335,Z3335⟩⟩,⟨⟨Z712,(R Z4802 u32 32),Z712,Z712⟩,⟨Z1808,(R Z5735 u32 32),Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6535,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3595,(R (R Z7265 u82 82) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R Z7656 u92 92),(R u65 Z128 65)⟩,⟨Z974,(R Z5031 u76 76),Z974,Z974⟩,⟨Z2055,Z5931,Z2055,Z2055⟩,⟨Z2997,(R Z6767 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z335 79),(R Z4209 u32 32),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1248,Z5241,Z1248,Z1248⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6130,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u118 Z3221 118),(R Z6909 u82 82),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z531 15),Z4638,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5598 u32 32) u100 100),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R Z2476 u44 44),Z6346,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3433,Z7120,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z735 15),(R Z4852 u32 32),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1834,(R Z5752 u32 32),Z1834,Z1834⟩,⟨(R u49 Z2719 49),(R Z6575 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3656,(R (R Z7313 u88 88) u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R Z7446 u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z4884,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1931 38),(R Z5785 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2826 63),(R Z6651 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4006 u32 32),(R Z7731 u116 116),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R Z5091 u32 32),(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨Z2136,Z6007,Z2136,Z2136⟩,⟨(R u127 Z3056 127),(R Z6818 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z390,(R Z4428 u32 32),Z390,Z390⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5274 u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u38 Z2350 38),(R Z6183 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3259 127),(R Z6978 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4728,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1656 u88 88),(R Z5657 u32 32),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2531 113),Z6410,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R Z7184 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7523 u88 88),(R u1 Z37 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4920 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2015,Z5833,Z2015,Z2015⟩,⟨Z2884,Z6720,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z238 65),(R Z4072 u76 76),(R Z7778 u104 104),(R u65 Z238 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z5151 u100 100),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2169,(R Z6047 u88 88),Z2169,Z2169⟩,⟨(R u63 Z3126 63),(R Z6845 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4522 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z5431,Z1414,Z1414⟩,⟨(R u38 Z2368 38),(R (R Z6223 u82 82) u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3296 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z689,Z4767,Z689,Z689⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5714 u32 32) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6478 u92 92),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3557,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z88,Z3831,(R Z7590 u104 104),Z88⟩,⟨Z960,(R (R Z5005 u32 32) u76 76),Z960,Z960⟩,⟨Z2039,Z5865,Z2039,Z2039⟩,⟨Z2961,(R Z6748 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z295 u102 102),(R Z4146 u32 32),(R Z7837 u116 116),(R Z295 u102 102)⟩,⟨(R Z1180 u88 88),Z5186,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2218 108),(R Z6090 u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3198 u54 54),(R Z6889 u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4550 u32 32),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R Z5469 u100 100),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R Z2400 u102 102),Z6291,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3370,(R (R Z7088 u88 88) u104 104),Z3370,Z3370⟩⟩,⟨⟨Z716,Z4810,Z716,Z716⟩,⟨(R Z1813 u100 100),(R Z5739 u32 32),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2657,(R Z6542 u104 104),Z2657,Z2657⟩,⟨Z3620,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R (R Z7667 u92 92) u104 104),Z141⟩,⟨Z978,(R Z5043 u76 76),Z978,Z978⟩,⟨Z2105,Z5958,Z2105,Z2105⟩,⟨Z3003,(R Z6772 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z344 79),Z4224,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1262 90),(R Z5247 u32 32),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2303,Z6138,Z2303,Z2303⟩,⟨(R u63 Z3234 63),(R Z6918 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4658,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1541 86),(R Z5604 u32 32),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u108 Z2492 108),(R Z6358 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3439,(R Z7130 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z743 79),(R Z4856 u32 32),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1873 38),(R Z5764 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6590 u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3672,(R Z7332 u92 92),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R Z7487 u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z792 79),Z4893,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1939 38),Z5817,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2841 127),(R Z6663 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4020,(R Z7741 u104 104),(R u1 Z201 1)⟩,⟨Z1037,(R Z5117 u100 100),Z1037,Z1037⟩,⟨Z2144,(R Z6018 u116 116),Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R Z6825 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4469 u32 32),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1355,Z5293,Z1355,Z1355⟩,⟨Z2354,(R Z6195 u82 82),Z2354,Z2354⟩,⟨Z3264,Z6992,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4740 u32 32) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5662 u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6422 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3501,(R (R Z7202 u82 82) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R (R Z7532 u88 88) u104 104),(R u1 Z41 1)⟩,⟨Z917,(R (R Z4926 u32 32) u76 76),Z917,Z917⟩,⟨(R Z2024 u104 104),Z5844,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),Z6725,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4084 u76 76) u100 100),(R Z7791 u116 116),(R u38 Z251 38)⟩,⟨Z1129,(R Z5155 u100 100),Z1129,Z1129⟩,⟨(R u108 Z2175 108),Z6062,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3140 63),(R Z6853 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4528 u32 32),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1455,(R Z5443 u32 32),Z1455,Z1455⟩,⟨Z2378,Z6242,Z2378,Z2378⟩,⟨(R u127 Z3300 127),(R Z7031 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z693,(R Z4773 u32 32),Z693,Z693⟩,⟨Z1770,(R Z5726 u32 32),Z1770,Z1770⟩,⟨(R u49 Z2597 49),Z6498,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R Z7248 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3848,(R Z7643 u92 92),(R u1 Z101 1)⟩,⟨Z965,(R (R Z5010 u32 32) u76 76),Z965,Z965⟩,⟨(R u38 Z2043 38),Z5870,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2977,(R Z6753 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),Z4172,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1192,Z5210,Z1192,Z1192⟩,⟨Z2241,(R Z6102 u82 82),Z2241,Z2241⟩,⟨(R Z3203 u54 54),(R Z6894 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4564 u100 100),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1527 90),Z5484,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6314,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3393,(R Z7110 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z721,(R Z4828 u100 100),Z721,Z721⟩,⟨Z1819,(R Z5744 u32 32),Z1819,Z1819⟩,⟨Z2666,Z6554,Z2666,Z2666⟩,⟨Z3639,(R Z7289 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z161,Z3879,(R Z7674 u92 92),Z161⟩,⟨Z982,(R Z5053 u76 76),Z982,Z982⟩,⟨Z2110,Z5970,Z2110,Z2110⟩,⟨Z3008,(R Z6786 u104 104),Z3008,Z3008⟩⟩,⟨⟨Z356,Z4244,Z356,Z356⟩,⟨(R u90 Z1268 90),(R (R Z5258 u32 32) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,Z6147,Z2318,Z2318⟩,⟨(R u63 Z3242 63),(R (R Z6947 u88 88) u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z579,Z4684,Z579,Z579⟩,⟨(R u90 Z1545 90),(R Z5612 u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2510 49),(R (R Z6373 u88 88) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3455,Z7144,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z748 79),(R Z4862 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R Z5770 u100 100),Z1897,Z1897⟩,⟨(R u113 Z2743 113),(R Z6602 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3683,(R Z7346 u104 104),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,Z7373,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R Z4867 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1919 u102 102),(R Z5778 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6626,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨Z167,Z3886,(R Z7690 u104 104),Z167⟩,⟨Z987,Z5065,Z987,Z987⟩,⟨Z2125,Z5986,Z2125,Z2125⟩,⟨(R u63 Z3024 63),(R Z6796 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z369,(R Z4328 u32 32),Z369,Z369⟩,⟨(R u90 Z1320 90),(R Z5264 u32 32),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2338,Z6166,Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R Z6955 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4700,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5634,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6386 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,Z7159,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R (R Z7504 u88 88) u92 92),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4900,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u38 Z1950 38) u54 54),Z5825,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u127 Z2852 127),Z6698,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4036,(R Z7750 u104 104),(R u65 Z221 65)⟩,⟨(R u86 Z1051 86),(R Z5141 u32 32),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2156,Z6030,Z2156,Z2156⟩,⟨Z3089,(R Z6832 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u1 Z414 1),Z4496,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1389 u92 92),Z5306,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2361,(R (R Z6206 u82 82) u104 104),Z2361,Z2361⟩,⟨(R u63 Z3270 63),(R Z7002 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4751,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5694,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,Z6447,Z2541,Z2541⟩,⟨Z3543,(R (R Z7211 u82 82) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R (R Z7546 u88 88) u104 104),(R u65 Z62 65)⟩,⟨Z940,(R (R Z4956 u76 76) u100 100),Z940,Z940⟩,⟨(R u38 Z2031 38),Z5854,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2940 113),(R Z6736 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z275,(R Z4108 u76 76),(R (R Z7800 u104 104) u116 116),Z275⟩,⟨Z1154,Z5169,Z1154,Z1154⟩,⟨Z2181,Z6071,Z2181,Z2181⟩,⟨(R u127 Z3162 127),(R (R Z6866 u104 104) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z470,(R Z4538 u32 32),Z470,Z470⟩,⟨Z1494,(R Z5457 u32 32),Z1494,Z1494⟩,⟨Z2387,Z6262,Z2387,Z2387⟩,⟨Z3323,(R Z7047 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z706,Z4783,Z706,Z706⟩,⟨Z1788,(R Z5731 u32 32),Z1788,Z1788⟩,⟨(R u113 Z2633 113),(R Z6522 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,(R (R Z7258 u82 82) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R (R Z7649 u92 92) u116 116),(R u65 Z118 65)⟩,⟨Z971,(R (R Z5018 u76 76) u100 100),Z971,Z971⟩,⟨Z2048,Z5903,Z2048,Z2048⟩,⟨(R Z2991 u26 26),(R (R Z6761 u82 82) u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4188,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5220,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6118,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u118 Z3217 118),(R (R Z6903 u82 82) u88 88),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z518 15),Z4628,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 Z1534 86),Z5507,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6334,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,(R Z7117 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z730 15),Z4846,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1828,(R Z5749 u32 32),Z1828,Z1828⟩,⟨Z2700,Z6567,Z2700,Z2700⟩,⟨Z3649,(R Z7309 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,(R Z7396 u116 116),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z4880,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1926 38),(R Z5782 u100 100),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2814 63),(R Z6639 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3990,(R Z7709 u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5070,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2133,Z5998,Z2133,Z2133⟩,⟨(R u127 Z3049 127),(R (R Z6803 u88 88) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z377,Z4366,Z377,Z377⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5269 u100 100),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2345,(R (R Z6178 u82 82) u88 88),Z2345,Z2345⟩,⟨(R u127 Z3256 127),(R Z6974 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4718,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5653 u32 32) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6398 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,(R Z7177 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R (R Z7515 u88 88) u104 104),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4910 u32 32) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1999,Z5829,Z1999,Z1999⟩,⟨Z2878,Z6713,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z232 65),Z4048,(R Z7767 u116 116),(R u65 Z232 65)⟩,⟨(R u86 Z1058 86),(R Z5146 u32 32),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2165 108),Z6038,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3109 108),Z6838,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4514 u32 32) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1402,Z5310,Z1402,Z1402⟩,⟨(R u38 Z2365 38),(R Z6218 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3293 127),(R Z7013 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z676,Z4762,Z676,Z676⟩,⟨Z1736,(R (R Z5711 u32 32) u100 100),Z1736,Z1736⟩,⟨(R u49 Z2549 49),(R Z6458 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3551,(R (R Z7228 u82 82) u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R Z7553 u88 88),(R u65 Z68 65)⟩,⟨Z950,(R (R Z4992 u76 76) u100 100),Z950,Z950⟩,⟨Z2035,Z5861,Z2035,Z2035⟩,⟨(R u113 Z2953 113),(R Z6741 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4124,(R (R Z7827 u104 104) u116 116),(R u86 Z285 86)⟩,⟨(R Z1176 u88 88),Z5179,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2212 u44 44),Z6079,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,(R Z6882 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R Z483 u26 26),(R Z4546 u32 32),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1499,(R Z5461 u32 32),Z1499,Z1499⟩,⟨(R Z2396 u102 102),Z6279,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3352,Z7067,Z3352,Z3352⟩⟩,⟨⟨Z713,(R Z4803 u100 100),Z713,Z713⟩,⟨Z1809,(R Z5736 u32 32),Z1809,Z1809⟩,⟨(R Z2645 u116 116),Z6538,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3596,(R (R Z7269 u82 82) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R (R Z7657 u92 92) u116 116),(R u65 Z129 65)⟩,⟨Z975,(R Z5032 u76 76),Z975,Z975⟩,⟨Z2083,(R Z5943 u116 116),Z2083,Z2083⟩,⟨(R u90 Z2998 90),Z6768,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4210 u32 32),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1256 u26 26),Z5243,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6131,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3222,(R (R Z6910 u82 82) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z550 79),Z4640,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1538 90),(R Z5600 u32 32),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2477 u44 44),Z6347,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3434,(R Z7121 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z737 15),(R Z4853 u32 32),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1837,(R Z5761 u100 100),Z1837,Z1837⟩,⟨(R Z2724 u54 54),Z6578,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3661,(R Z7316 u88 88),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R Z7454 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z4889,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1933 38),(R Z5786 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2834 127),Z6658,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4008 u32 32),(R Z7734 u104 104),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R Z5092 u100 100),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2141,Z6013,Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R Z6819 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4440,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5276 u100 100),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2351,(R (R Z6186 u82 82) u92 92),Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R Z6981 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4733 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5659 u32 32),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2532 113),Z6411,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R (R Z7185 u82 82) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R (R Z7524 u88 88) u104 104),(R u1 Z38 1)⟩,⟨(R Z887 u22 22),(R Z4922 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2016,Z5834,Z2016,Z2016⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6721,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4076 u76 76),(R (R Z7779 u104 104) u116 116),(R u65 Z239 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5152 u100 100),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2172,Z6050,Z2172,Z2172⟩,⟨(R u63 Z3127 63),Z6848,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4524 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z5432 u32 32),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2371,(R Z6230 u82 82),Z2371,Z2371⟩,⟨(R u127 Z3297 127),(R Z7021 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z690,Z4769,Z690,Z690⟩,⟨(R Z1762 u100 100),(R (R Z5715 u32 32) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z6482 u92 92) u116 116),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3559,(R (R Z7241 u82 82) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,(R Z7634 u92 92),(R u1 Z91 1)⟩,⟨Z961,(R (R Z5007 u32 32) u76 76),Z961,Z961⟩,⟨Z2040,Z5866,Z2040,Z2040⟩,⟨Z2965,(R Z6749 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z300,(R Z4148 u32 32),Z300,Z300⟩,⟨Z1181,Z5188,Z1181,Z1181⟩,⟨(R u108 Z2219 108),(R Z6091 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3199 u54 54),Z6890,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4551 u32 32),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R Z5470 u100 100),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨Z2401,Z6306,Z2401,Z2401⟩,⟨Z3375,(R Z7091 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z718,Z4811,Z718,Z718⟩,⟨(R Z1814 u100 100),(R Z5740 u32 32),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,(R Z6543 u104 104),Z2658,Z2658⟩,⟨Z3632,(R Z7279 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z158,Z3875,(R (R Z7669 u92 92) u104 104),Z158⟩,⟨Z979,(R Z5044 u76 76),Z979,Z979⟩,⟨Z2107,Z5959,Z2107,Z2107⟩,⟨(R u90 Z3004 90),Z6775,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z346 79),Z4238,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1264 90),(R Z5248 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2304,Z6139,Z2304,Z2304⟩,⟨(R u63 Z3235 63),(R Z6925 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4660,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1542,(R Z5605 u32 32),Z1542,Z1542⟩,⟨(R u108 Z2493 108),(R Z6362 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3451,Z7136,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z744 79),(R Z4857 u32 32),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1874 38),(R Z5765 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6591 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3675,(R Z7333 u92 92),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R (R Z7494 u88 88) u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z4894,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1942 38),Z5818,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2846 127),Z6670,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4022,Z7742,(R u1 Z207 1)⟩,⟨Z1043,Z5122,Z1043,Z1043⟩,⟨Z2145,(R Z6019 u116 116),Z2145,Z2145⟩,⟨Z3071,(R (R Z6826 u92 92) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4470 u32 32),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1364,Z5294,Z1364,Z1364⟩,⟨(R u38 Z2356 38),(R Z6198 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3265 63),Z6993,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4741 u76 76) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5666 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6423 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3517,(R (R (R Z7203 u82 82) u88 88) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R (R Z7536 u88 88) u116 116),(R u1 Z42 1)⟩,⟨Z922,(R (R Z4927 u76 76) u100 100),Z922,Z922⟩,⟨(R Z2025 u104 104),Z5845,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),Z6727,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4092 u76 76),Z7793,(R u38 Z256 38)⟩,⟨Z1130,Z5165,Z1130,Z1130⟩,⟨(R u108 Z2176 108),Z6063,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3151 127),(R Z6860 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,(R Z4530 u32 32),Z455,Z455⟩,⟨Z1470,(R Z5444 u100 100),Z1470,Z1470⟩,⟨Z2380,(R Z6246 u92 92),Z2380,Z2380⟩,⟨Z3316,Z7033,Z3316,Z3316⟩⟩,⟨⟨Z694,(R Z4774 u100 100),Z694,Z694⟩,⟨Z1772,(R Z5727 u32 32),Z1772,Z1772⟩,⟨(R u49 Z2598 49),(R Z6507 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R Z7249 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,(R Z7644 u92 92),(R u1 Z104 1)⟩,⟨Z966,(R (R Z5011 u32 32) u76 76),Z966,Z966⟩,⟨(R u38 Z2044 38),Z5871,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2987 u26 26),(R Z6754 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),Z4174,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1201,(R Z5211 u32 32),Z1201,Z1201⟩,⟨(R u108 Z2269 108),(R Z6103 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u118 Z3208 118),Z6895,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4566 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u86 Z1528 86),Z5485,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6318,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R (R Z7111 u92 92) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z722,Z4833,Z722,Z722⟩,⟨Z1821,(R Z5745 u32 32),Z1821,Z1821⟩,⟨Z2667,Z6555,Z2667,Z2667⟩,⟨Z3641,(R (R Z7291 u82 82) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z162,Z3880,(R Z7677 u92 92),Z162⟩,⟨Z983,Z5058,Z983,Z983⟩,⟨Z2112,(R Z5974 u88 88),Z2112,Z2112⟩,⟨(R u90 Z3009 90),Z6792,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z359,Z4250,Z359,Z359⟩,⟨(R u90 Z1271 90),(R Z5260 u32 32),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2319,Z6154,Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R Z6949 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z586,Z4692,Z586,Z586⟩,⟨(R u86 Z1546 86),(R Z5613 u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2511 49),(R (R Z6374 u88 88) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3456,Z7151,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),(R Z4863 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1911,(R Z5771 u100 100),Z1911,Z1911⟩,⟨(R u113 Z2745 113),(R Z6603 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3684,Z7349,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R (R Z7380 u104 104) u116 116),(R u1 Z6 1)⟩,⟨Z758,Z4876,Z758,Z758⟩,⟨(R Z1920 u102 102),(R Z5779 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6627,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨Z173,(R Z3930 u32 32),(R Z7694 u116 116),Z173⟩,⟨Z988,Z5066,Z988,Z988⟩,⟨Z2128,Z5990,Z2128,Z2128⟩,⟨(R u63 Z3025 63),(R Z6798 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z372,Z4354,Z372,Z372⟩,⟨(R u90 Z1321 90),(R Z5265 u32 32),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2342,Z6167,Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4710,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5643,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),(R Z6387 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R Z7171 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3749,(R (R (R Z7505 u88 88) u92 92) u104 104),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4901,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z5826,Z1977,Z1977⟩,⟨Z2855,Z6699,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z225 65),Z4038,(R (R Z7751 u104 104) u116 116),(R u65 Z225 65)⟩,⟨(R u86 Z1052 86),(R Z5142 u32 32),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2162 u44 44),Z6031,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3094 u44 44),Z6833,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4500,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1390 u92 92),Z5307,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u38 Z2362 38),(R (R Z6207 u82 82) u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3272 63),(R Z7006 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4753,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5700,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6450 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3545,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R (R Z7548 u88 88) u104 104),(R u65 Z63 65)⟩,⟨Z941,(R Z4963 u76 76),Z941,Z941⟩,⟨(R u38 Z2032 38),Z5857,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2943 113),Z6737,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4112 u76 76),(R Z7802 u104 104),(R u86 Z276 86)⟩,⟨Z1155,Z5170,Z1155,Z1155⟩,⟨Z2182,(R Z6073 u104 104),Z2182,Z2182⟩,⟨(R u127 Z3164 127),Z6870,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z472,(R Z4540 u32 32),Z472,Z472⟩,⟨Z1495,(R Z5458 u32 32),Z1495,Z1495⟩,⟨Z2390,(R Z6266 u104 104),Z2390,Z2390⟩,⟨Z3324,(R Z7049 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z707,Z4800,Z707,Z707⟩,⟨Z1789,(R Z5733 u32 32),Z1789,Z1789⟩,⟨(R u113 Z2634 113),Z6531,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3593,(R Z7259 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R Z7651 u92 92),(R u65 Z126 65)⟩,⟨Z972,(R (R Z5020 u76 76) u100 100),Z972,Z972⟩,⟨Z2049,(R Z5907 u92 92),Z2049,Z2049⟩,⟨Z2992,(R Z6763 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z331 79),Z4206,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,Z5221,Z1235,Z1235⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6126,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u118 Z3218 118),(R (R Z6905 u82 82) u92 92),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z519 15),Z4634,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1535 86),(R Z5587 u32 32),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2454,Z6335,Z2454,Z2454⟩,⟨Z3418,Z7118,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4849 u32 32) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1830,(R Z5750 u32 32),Z1830,Z1830⟩,⟨(R u49 Z2713 49),Z6570,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3651,(R Z7311 u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R Z7410 u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),Z4882,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1928 38),(R Z5783 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2815 63),(R (R Z6643 u104 104) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z190 u100 100),Z4000,(R (R Z7715 u104 104) u116 116),(R Z190 u100 100)⟩,⟨(R (R (R (R Z1018 u82 82) u88 88) u92 92) u116 116),Z5071,(R (R (R (R Z1018 u82 82) u88 88) u92 92) u116 116),(R (R (R (R Z1018 u82 82) u88 88) u92 92) u116 116)⟩,⟨Z2134,(R Z6002 u104 104),Z2134,Z2134⟩,⟨(R u127 Z3050 127),(R Z6805 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z378,Z4424,Z378,Z378⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5270 u100 100),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2347,(R (R Z6179 u82 82) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R (R Z6975 u92 92) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4720,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5655 u32 32),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2529 113),(R Z6399 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,(R Z7178 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R (R Z7519 u88 88) u116 116),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4911 u76 76) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,Z5831,Z2001,Z2001⟩,⟨(R Z2880 u54 54),(R Z6714 u82 82),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4052 u76 76),(R Z7769 u104 104),(R u65 Z233 65)⟩,⟨Z1075,(R Z5147 u32 32),Z1075,Z1075⟩,⟨(R u108 Z2166 108),Z6042,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6839,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4515 u32 32) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,Z5311,Z1403,Z1403⟩,⟨(R u38 Z2366 38),(R Z6219 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3294 127),(R Z7016 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z682,Z4764,Z682,Z682⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5712 u32 32) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2550 49),(R (R Z6466 u92 92) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3553,(R (R (R Z7231 u82 82) u92 92) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R Z7563 u88 88),(R u65 Z70 65)⟩,⟨Z951,(R (R (R Z5002 u32 32) u76 76) u100 100),Z951,Z951⟩,⟨Z2036,Z5863,Z2036,Z2036⟩,⟨(R u113 Z2956 113),Z6744,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4130,(R Z7829 u104 104),(R u86 Z287 86)⟩,⟨(R Z1177 u88 88),Z5180,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2214 u44 44),Z6086,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,(R Z6884 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R Z484 u26 26),(R Z4548 u32 32),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1500,(R Z5462 u32 32),Z1500,Z1500⟩,⟨(R Z2398 u102 102),(R Z6282 u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3357,(R (R Z7083 u88 88) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z714,Z4807,Z714,Z714⟩,⟨Z1811,(R Z5737 u32 32),Z1811,Z1811⟩,⟨Z2655,Z6539,Z2655,Z2655⟩,⟨Z3602,(R (R Z7272 u82 82) u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R (R Z7660 u92 92) u104 104),(R u65 Z130 65)⟩,⟨Z976,(R Z5038 u76 76),Z976,Z976⟩,⟨Z2084,Z5954,Z2084,Z2084⟩,⟨(R u90 Z3001 90),Z6769,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4211 u32 32),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1259 u26 26),Z5244,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,Z6134,Z2295,Z2295⟩,⟨(R u118 Z3223 118),(R Z6911 u82 82),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4644,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1539 90),(R Z5601 u32 32),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2478,(R Z6350 u88 88),Z2478,Z2478⟩,⟨Z3436,Z7124,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z741 15),(R Z4854 u32 32),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1843 u44 44),(R Z5762 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6586,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3665,(R (R Z7317 u88 88) u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R (R Z7471 u104 104) u116 116),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),Z4890,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1935 38),(R Z5787 u100 100),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2837 127),Z6659,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z194,(R Z4012 u100 100),(R Z7738 u116 116),Z194⟩,⟨(R (R (R (R Z1022 u82 82) u88 88) u92 92) u116 116),Z5099,(R (R (R (R Z1022 u82 82) u88 88) u92 92) u116 116),(R (R (R (R Z1022 u82 82) u88 88) u92 92) u116 116)⟩,⟨Z2142,Z6014,Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R Z6820 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4456,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1341,Z5288,Z1341,Z1341⟩,⟨Z2352,(R Z6190 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R Z6985 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4734 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,(R Z5660 u32 32),Z1659,Z1659⟩,⟨(R u113 Z2533 113),Z6414,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R (R Z7188 u82 82) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R Z7527 u88 88),(R u1 Z39 1)⟩,⟨(R Z888 u26 26),(R Z4924 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2019,Z5840,Z2019,Z2019⟩,⟨Z2912,Z6722,Z2912,Z2912⟩⟩,⟨⟨Z244,(R (R Z4078 u32 32) u76 76),(R Z7781 u104 104),Z244⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z5153 u100 100),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u108 Z2173 108),(R Z6054 u92 92),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3128 63),(R Z6849 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4526 u32 32),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R Z5433 u100 100),Z1452,Z1452⟩,⟨Z2375,(R Z6231 u82 82),Z2375,Z2375⟩,⟨(R u127 Z3298 127),Z7023,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z691,Z4771,Z691,Z691⟩,⟨(R Z1763 u102 102),(R (R Z5716 u32 32) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2575 113),Z6494,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3561,(R Z7244 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R (R Z7636 u92 92) u104 104),(R u1 Z92 1)⟩,⟨Z963,(R (R Z5008 u32 32) u76 76),Z963,Z963⟩,⟨(R u38 Z2041 38),Z5868,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2966,(R (R Z6750 u82 82) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z302 15),(R Z4152 u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1188,Z5189,Z1188,Z1188⟩,⟨(R u108 Z2223 108),Z6098,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3200,Z6891,Z3200,Z3200⟩⟩,⟨⟨(R u90 Z502 90),(R Z4552 u32 32),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5471 u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6310,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3378,(R Z7094 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z719,Z4812,Z719,Z719⟩,⟨(R Z1815 u100 100),(R Z5742 u32 32),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2664,Z6546,Z2664,Z2664⟩,⟨Z3633,(R (R Z7280 u82 82) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z159,Z3876,(R (R (R Z7670 u92 92) u104 104) u116 116),Z159⟩,⟨Z980,(R Z5047 u76 76),Z980,Z980⟩,⟨Z2108,(R Z5962 u82 82),Z2108,Z2108⟩,⟨(R u90 Z3006 90),(R Z6776 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z349,Z4240,Z349,Z349⟩,⟨(R u90 Z1265 90),Z5255,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2316,(R Z6142 u104 104),Z2316,Z2316⟩,⟨(R u63 Z3237 63),Z6931,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z567,Z4678,Z567,Z567⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5606 u32 32),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2504 u104 104),(R Z6363 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3452,(R Z7138 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),(R Z4858 u32 32),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1879 38),(R Z5768 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2738 113),Z6598,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3680,(R (R Z7340 u92 92) u116 116),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R (R Z7501 u88 88) u92 92),(R u65 Z26 65)⟩,⟨(R u79 Z794 79),Z4895,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u38 Z1945 38) u54 54),Z5819,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u127 Z2847 127),Z6671,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4028,Z7744,(R u1 Z212 1)⟩,⟨(R Z1045 u22 22),(R Z5127 u32 32),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2146,Z6025,Z2146,Z2146⟩,⟨Z3075,Z6829,Z3075,Z3075⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4471 u32 32),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1366,Z5297,Z1366,Z1366⟩,⟨(R u38 Z2357 38),(R Z6199 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3266 63),(R Z6994 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4745 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5668 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6426,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3519,(R (R Z7204 u82 82) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R (R Z7539 u88 88) u104 104),(R u1 Z43 1)⟩,⟨Z934,(R Z4934 u76 76),Z934,Z934⟩,⟨(R Z2027 u104 104),Z5847,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2927 49),(R Z6728 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4098 u76 76),(R Z7795 u116 116),(R u38 Z260 38)⟩,⟨Z1132,Z5166,Z1132,Z1132⟩,⟨(R u108 Z2177 108),Z6066,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3152 127),Z6862,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,(R Z4532 u32 32),Z459,Z459⟩,⟨Z1471,Z5451,Z1471,Z1471⟩,⟨Z2381,Z6250,Z2381,Z2381⟩,⟨Z3317,(R Z7035 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z695,Z4780,Z695,Z695⟩,⟨Z1785,(R Z5728 u32 32),Z1785,Z1785⟩,⟨(R u49 Z2606 49),Z6510,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3579,(R (R Z7250 u82 82) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R (R Z7645 u92 92) u104 104),(R u65 Z115 65)⟩,⟨Z967,(R (R Z5015 u76 76) u100 100),Z967,Z967⟩,⟨(R u38 Z2045 38),Z5879,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2988 u26 26),(R Z6756 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),Z4176,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5212 u100 100),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u108 Z2271 108),Z6106,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u118 Z3211 118),Z6897,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z512,(R Z4570 u100 100),Z512,Z512⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5486,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6322 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3399,(R Z7112 u92 92),Z3399,Z3399⟩⟩,⟨⟨Z723,Z4835,Z723,Z723⟩,⟨Z1822,(R Z5746 u32 32),Z1822,Z1822⟩,⟨Z2669,(R Z6558 u116 116),Z2669,Z2669⟩,⟨Z3642,(R Z7293 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z164,Z3881,(R (R Z7682 u92 92) u116 116),Z164⟩,⟨Z984,Z5060,Z984,Z984⟩,⟨Z2113,Z5978,Z2113,Z2113⟩,⟨(R u90 Z3010 90),(R Z6793 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z365,Z4318,Z365,Z365⟩,⟨Z1274,(R Z5261 u32 32),Z1274,Z1274⟩,⟨Z2326,Z6155,Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z6951 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4694,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1553,(R Z5614 u100 100),Z1553,Z1553⟩,⟨(R u49 Z2514 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,(R Z7152 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z751 79),(R Z4864 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,(R Z5774 u100 100),Z1912,Z1912⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6607,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3688,(R Z7355 u104 104),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3697,(R Z7382 u104 104),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),Z4877,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1922 u102 102),(R Z5780 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6630 u104 104),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z179,Z3980,(R Z7698 u104 104),Z179⟩,⟨Z989,Z5068,Z989,Z989⟩,⟨Z2130,Z5991,Z2130,Z2130⟩,⟨(R u63 Z3037 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z374,Z4358,Z374,Z374⟩,⟨(R u90 Z1324 90),(R Z5266 u32 32),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2343,(R Z6170 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R Z6958 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,Z4712,Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5644,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,(R (R Z7174 u82 82) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7508 u88 88) u92 92),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4902,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1978,Z5827,Z1978,Z1978⟩,⟨Z2859,(R Z6706 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z226 65),Z4040,(R Z7753 u104 104),(R u65 Z226 65)⟩,⟨(R u86 Z1053 86),(R Z5144 u32 32),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2163 108),(R Z6034 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3096 u44 44),Z6835,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4504,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1392 u92 92),Z5308,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u38 Z2363 38),(R Z6210 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3291 127),(R Z7009 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z669,(R Z4757 u32 32),Z669,Z669⟩,⟨Z1712,(R (R Z5709 u32 32) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2544 49),(R Z6454 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3546,(R (R Z7214 u82 82) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3809,(R (R (R Z7549 u88 88) u104 104) u116 116),(R u65 Z65 65)⟩,⟨Z948,(R (R Z4980 u32 32) u76 76),Z948,Z948⟩,⟨(R u38 Z2033 38),Z5858,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2946 113),Z6739,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4120 u76 76),(R Z7819 u104 104),(R u86 Z281 86)⟩,⟨Z1167,Z5174,Z1167,Z1167⟩,⟨Z2187,(R Z6075 u104 104),Z2187,Z2187⟩,⟨(R u127 Z3165 127),(R Z6878 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4542 u32 32),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1496,(R Z5459 u32 32),Z1496,Z1496⟩,⟨Z2393,Z6270,Z2393,Z2393⟩,⟨Z3325,(R (R Z7050 u82 82) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z710,Z4801,Z710,Z710⟩,⟨Z1791,(R Z5734 u32 32),Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z6534,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3594,(R (R Z7262 u82 82) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R (R Z7653 u92 92) u104 104),(R u65 Z127 65)⟩,⟨Z973,(R Z5030 u76 76),Z973,Z973⟩,⟨Z2050,Z5915,Z2050,Z2050⟩,⟨(R u90 Z2995 90),(R Z6765 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4208,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1247,(R Z5236 u32 32),Z1247,Z1247⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6127,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u118 Z3220 118),(R Z6907 u82 82),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z530 15),Z4636,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1536,(R Z5588 u100 100),Z1536,Z1536⟩,⟨(R Z2475 u44 44),(R Z6338 u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3420,Z7119,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z734 15),(R Z4851 u32 32),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1831,(R Z5751 u32 32),Z1831,Z1831⟩,⟨(R u49 Z2718 49),(R Z6574 u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3654,(R Z7312 u88 88),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R Z7423 u92 92),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z4883,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1929 38),(R Z5784 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2820 63),(R Z6650 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4004,(R Z7727 u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5072,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2135,(R Z6003 u104 104),Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6807,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z380,(R Z4426 u32 32),Z380,Z380⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5273 u100 100),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2348,(R Z6182 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3258 127),(R Z6976 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4724,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5656 u32 32),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2530 113),Z6406,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R (R Z7181 u82 82) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R Z7522 u88 88),(R u1 Z36 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4913 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2002,Z5832,Z2002,Z2002⟩,⟨(R Z2883 u54 54),(R Z6719 u92 92),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4062 u76 76),Z7772,(R u65 Z237 65)⟩,⟨(R u86 Z1110 86),(R Z5149 u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2168,(R Z6046 u88 88),Z2168,Z2168⟩,⟨Z3124,(R Z6841 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4516 u32 32) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z5312,Z1404,Z1404⟩,⟨Z2367,(R (R Z6222 u82 82) u116 116),Z2367,Z2367⟩,⟨(R u127 Z3295 127),(R Z7018 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z688,Z4765,Z688,Z688⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5713 u32 32) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2551 49),(R (R Z6467 u92 92) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3555,(R (R Z7234 u82 82) u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3830,(R (R Z7565 u88 88) u116 116),(R Z87 u82 82)⟩,⟨Z952,(R (R Z5004 u32 32) u76 76),Z952,Z952⟩,⟨Z2038,Z5864,Z2038,Z2038⟩,⟨(R u113 Z2958 113),Z6747,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4140,(R (R Z7831 u104 104) u116 116),(R u86 Z290 86)⟩,⟨(R Z1179 u88 88),Z5183,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2217 108),Z6087,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3196,(R Z6887 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z485 u26 26),(R Z4549 u32 32),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1510,(R Z5463 u32 32),Z1510,Z1510⟩,⟨(R Z2399 u102 102),Z6290,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3359,(R Z7084 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z715,Z4809,Z715,Z715⟩,⟨(R Z1812 u100 100),(R Z5738 u32 32),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2656,(R Z6541 u104 104),Z2656,Z2656⟩,⟨Z3613,(R (R Z7274 u82 82) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z3873,(R (R Z7664 u92 92) u116 116),Z139⟩,⟨Z977,(R Z5040 u76 76),Z977,Z977⟩,⟨Z2104,Z5955,Z2104,Z2104⟩,⟨Z3002,Z6771,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z343 79),(R Z4212 u32 32),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1260 u26 26),Z5245,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,Z6135,Z2300,Z2300⟩,⟨Z3226,(R Z6913 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z555 79),Z4648,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1540 86),(R Z5603 u32 32),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2479 u44 44),(R (R Z6354 u88 88) u92 92),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3437,(R Z7125 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z742 79),(R Z4855 u32 32),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z5763 u100 100),Z1871,Z1871⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6587,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3671,(R Z7319 u88 88),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R Z7473 u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),Z4892,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1937 38),(R Z5788 u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2840 127),(R Z6662 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4018,Z7740,(R u1 Z200 1)⟩,⟨Z1023,(R Z5116 u32 32),Z1023,Z1023⟩,⟨Z2143,Z6015,Z2143,Z2143⟩,⟨(R u127 Z3062 127),(R (R Z6822 u92 92) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4468,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1343,Z5289,Z1343,Z1343⟩,⟨(R u38 Z2353 38),(R Z6194 u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3263 127),(R Z6989 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4736 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5661 u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),Z6418,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,(R Z7191 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R (R Z7528 u88 88) u116 116),(R u1 Z40 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4925 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2022,Z5843,Z2022,Z2022⟩,⟨(R u49 Z2917 49),(R Z6724 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z247,(R (R Z4080 u32 32) u76 76),Z7783,Z247⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5154 u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 Z2174 108),Z6058,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3139 63),Z6852,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4527 u32 32),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1453,Z5440,Z1453,Z1453⟩,⟨Z2377,Z6234,Z2377,Z2377⟩,⟨(R u127 Z3299 127),(R Z7024 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z692,Z4772,Z692,Z692⟩,⟨Z1765,(R Z5725 u32 32),Z1765,Z1765⟩,⟨Z2594,Z6495,Z2594,Z2594⟩,⟨Z3572,(R (R Z7245 u82 82) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R (R Z7640 u92 92) u116 116),(R u1 Z100 1)⟩,⟨Z964,(R (R Z5009 u32 32) u76 76),Z964,Z964⟩,⟨(R u38 Z2042 38),Z5869,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2976,(R (R Z6752 u82 82) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z305 15),Z4160,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1189,Z5209,Z1189,Z1189⟩,⟨(R u108 Z2224 108),Z6099,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3201 u54 54),Z6893,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4562 u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R Z5472 u100 100),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6311,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3392,(R Z7108 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z720,(R Z4827 u32 32),Z720,Z720⟩,⟨Z1817,(R Z5743 u32 32),Z1817,Z1817⟩,⟨Z2665,Z6547,Z2665,Z2665⟩,⟨Z3637,(R (R Z7287 u82 82) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z160,Z3878,(R (R Z7672 u92 92) u104 104),Z160⟩,⟨Z981,(R Z5048 u76 76),Z981,Z981⟩,⟨Z2109,(R Z5963 u82 82),Z2109,Z2109⟩,⟨(R u90 Z3007 90),(R Z6779 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z353,Z4242,Z353,Z353⟩,⟨(R u90 Z1267 90),Z5256,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2317,(R Z6143 u104 104),Z2317,Z2317⟩,⟨(R u63 Z3239 63),Z6945,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z568,Z4680,Z568,Z568⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5607 u32 32),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2509 49),(R Z6371 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3454,Z7141,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z747 79),(R Z4860 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1887,(R Z5769 u100 100),Z1887,Z1887⟩,⟨(R u113 Z2739 113),Z6599,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3682,Z7344,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R (R Z7502 u88 88) u92 92),(R u65 Z27 65)⟩,⟨(R Z810 u76 76),Z4897,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R u38 Z1948 38) u54 54),Z5823,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u127 Z2849 127),(R Z6690 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4032,(R Z7745 u116 116),(R u1 Z213 1)⟩,⟨(R Z1046 u22 22),(R (R Z5138 u32 32) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2153,Z6026,Z2153,Z2153⟩,⟨Z3080,Z6830,Z3080,Z3080⟩⟩,⟨⟨Z406,(R Z4472 u32 32),Z406,Z406⟩,⟨Z1381,Z5299,Z1381,Z1381⟩,⟨Z2358,(R Z6202 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3267 63),Z6997,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4746 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5669 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z6434,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3521,(R (R Z7207 u82 82) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R Z7542 u88 88),(R u1 Z44 1)⟩,⟨Z935,(R Z4936 u76 76),Z935,Z935⟩,⟨(R Z2028 u104 104),Z5849,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2929 49),Z6730,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4100 u76 76),(R Z7797 u104 104),(R u38 Z262 38)⟩,⟨Z1135,Z5167,Z1135,Z1135⟩,⟨(R u108 Z2178 108),Z6067,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3153 127),(R Z6863 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z460,(R Z4534 u32 32),Z460,Z460⟩,⟨Z1478,(R (R Z5454 u32 32) u100 100),Z1478,Z1478⟩,⟨Z2384,Z6254,Z2384,Z2384⟩,⟨Z3318,(R (R Z7041 u82 82) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z702,Z4781,Z702,Z702⟩,⟨Z1786,(R Z5729 u32 32),Z1786,Z1786⟩,⟨(R u49 Z2610 49),Z6518,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3582,(R Z7253 u82 82),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R Z7646 u92 92),(R u65 Z116 65)⟩,⟨Z969,(R (R Z5016 u76 76) u100 100),Z969,Z969⟩,⟨(R u38 Z2046 38),(R Z5887 u82 82),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2989 u26 26),(R (R Z6757 u82 82) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z317 15),Z4180,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1204 u22 22) u32 32),Z5218,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u108 Z2274 108),Z6110,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u118 Z3212 118),(R Z6898 u116 116),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4574 u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1532 90),Z5503,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6323 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3412,(R Z7114 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z727 15),(R Z4838 u32 32),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1824,(R Z5747 u32 32),Z1824,Z1824⟩,⟨Z2670,(R Z6559 u116 116),Z2670,Z2670⟩,⟨Z3644,(R Z7307 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z165,Z3882,(R Z7684 u92 92),Z165⟩,⟨Z985,(R Z5062 u32 32),Z985,Z985⟩,⟨Z2115,Z5979,Z2115,Z2115⟩,⟨(R u90 Z3011 90),(R (R Z6794 u88 88) u92 92),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z366,Z4322,Z366,Z366⟩,⟨Z1277,(R Z5262 u32 32),Z1277,Z1277⟩,⟨Z2329,(R Z6158 u116 116),Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4696,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5616 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6378 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R (R Z7155 u104 104) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z752 79),(R Z4865 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1913,(R Z5775 u100 100),Z1913,Z1913⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6615,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3690,(R Z7359 u116 116),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29359 ok29359)
