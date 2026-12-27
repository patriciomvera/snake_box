import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s30338 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 7896071240443822080028) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027366541) (lf 12819300408) (lf 14027366541) (lf 14027366541)) (node (lf 16040714415) (lf 15838576676) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 131954482479120) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 6715398563727063498796) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 990906280049344592) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896633) (lf 127554758180906) (lf 16577896633) (lf 16577896633))) (node (node (lf 10182981046450943836164) (lf 878307492936286266) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772813353) (lf 864793387331960884) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766813) (lf 9002812823478508863496) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 134155183489116) (lf 2105567) (lf 2105567))) (node (node (lf 14832345243) (lf 95663149137936) (lf 14832345243) (lf 14832345243)) (node (lf 1663171) (lf 105012487553032) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040680) (lf 93468420816916) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3211559))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 774711498374479912) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920481182758551566) (lf 15570821224) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9445818464107210014928) (lf 107758045659172) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10537246859) (lf 819747502097350696) (lf 10537246859) (lf 10537246859)) (node (lf 30240126951443) (lf 7600878308063751618604) (lf 30240126951443) (lf 30240126951443)) (node (lf 102762974726248130400632852) (lf 6567671468958578475016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615675) (lf 134152364916786) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 1080969471201902627) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909034) (lf 1135039055815114804) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 106994141370981130044981282) (lf 81373255860236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056881) (lf 8117450199120411656248) (lf 1056881) (lf 1056881))) (node (node (lf 188431) (lf 981890277923356688) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 12818939916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 7748434233061047418900) (lf 16040943819) (lf 16040943819)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 837761893560385576) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712209) (lf 1062954527366152242) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 134148203937828) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 981879287706239020) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 981879282807242796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401685) (lf 9127100424) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419804) (lf 127556503011396) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101165808402568) (lf 1080981569252753494) (lf 101165808402568) (lf 101165808402568)) (node (lf 16980074669) (lf 981886979388637242) (lf 16980074669) (lf 16980074669)) (node (lf 7047258149) (lf 7674611223571009454092) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 8707809066472044118084) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 7895963154052764991516) (lf 2214830097) (lf 2214830097)) (node (lf 7046995977) (lf 1004418175557320724) (lf 7046995977) (lf 7046995977)) (node (lf 139104396091627) (lf 945837291514511380) (lf 139104396091627) (lf 139104396091627)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 107214061027344) (lf 13356032135) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 8043645199630836695080) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 63228026200147) (lf 1004417079401119814) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980549875) (lf 127554489745446) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 10939433012) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 7600923345159537033262) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191345281055680184474) (lf 107761266884616) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050845) (lf 13959364688) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698111115) (lf 864783491727163408) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 9298239982621621616704) (lf 1581247) (lf 1581247)) (node (lf 7986798631) (lf 8707745985290935238668) (lf 7986798631) (lf 7986798631)) (node (lf 3277077) (lf 1062964968028831826) (lf 3277077) (lf 3277077))) (node (node (lf 29140078370853) (lf 783712102706954268) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893197963) (lf 122609640030244) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007368016167084) (lf 11408850980) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162451)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 927827290783072284) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906611397) (lf 13289119814) (lf 15906611397) (lf 15906611397)) (node (lf 62129722695761) (lf 891810587452260388) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624369291) (lf 89620667072540) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 8043564137036567134252) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 122609640079442) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443580601) (lf 8707755008982864412714) (lf 16443580601) (lf 16443580601))) (node (node (lf 10182981059645553156100) (lf 1080966176089964602) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12953526455) (lf 105558753935412) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 7748515291257270468616) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 7231952437086679138354) (lf 2056415) (lf 2056415))) (node (node (lf 10805813389) (lf 113254932578320) (lf 10805813389) (lf 10805813389)) (node (lf 125357547602052) (lf 1004400582565707784) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241449) (lf 108861583835156) (lf 15638241449) (lf 15638241449)) (lf 3309867))) (node (node (node (lf 872488965) (lf 3277173) (lf 872488965) (lf 872488965)) (node (lf 10920940896786378440712) (lf 7600833269868454576168) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912858300559) (lf 16376389748) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731804368) (lf 108857557303332) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11610988677) (lf 927833893154439208) (lf 11610988677) (lf 11610988677)) (node (lf 63225878470707) (lf 7084387488397454164012) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426915254343) (lf 6272559592575707807752) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599019) (lf 114361557975096) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 1135014321366990912) (lf 14429905047) (lf 14429905047)) (node (lf 12550824091) (lf 864791189650931766) (lf 12550824091) (lf 12550824091)) (node (lf 1876131) (lf 882782497342259212) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 945857082723811384) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 981897974504865808) (lf 1319055) (lf 1319055)) (node (lf 4765294601) (lf 1004418175020449804) (lf 4765294601) (lf 4765294601)) (node (lf 15772246187) (lf 7674674278363839266836) (lf 15772246187) (lf 15772246187)) (lf 3391803))) (node (node (node (lf 4764803079) (lf 92369916026920) (lf 4764803079) (lf 4764803079)) (node (lf 32438747488267) (lf 963862685005807656) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583965263) (lf 1004418177973239864) (lf 7583965263) (lf 7583965263)) (node (lf 16309182643) (lf 1062977062656868388) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 819750800632234030) (lf 44531361882121) (lf 44531361882121)) (node (lf 29140480991253) (lf 8855401020266358947884) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278219) (lf 891787497707962376) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025498824900700) (lf 13288276038) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3959660571) (lf 1135039060579942512) (lf 3959660571) (lf 3959660571)) (node (lf 16980123805) (lf 8043708263219759530048) (lf 16980123805) (lf 16980123805)) (node (lf 7852564549) (lf 107761535320076) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1062957271447437380) (lf 3293449) (lf 3293449))) (node (node (lf 270353) (lf 774704901304713244) (lf 270353) (lf 270353)) (node (lf 7047159817) (lf 1098983322371915796) (lf 7047159817) (lf 7047159817)) (node (lf 139104127639725) (lf 1044916484390453268) (lf 139104127639725) (lf 139104127639725)) (lf 3342661))) (node (node (node (lf 9740061023700435124228) (lf 105557411520528) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 8855364989270316662824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222074355730) (lf 1062972120894373958) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 828753596807315494) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 131952334995508) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 8855301942174068244526) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 120955406614536) (lf 1810525) (lf 1810525)) (node (lf 16980484317) (lf 134154378182736) (lf 16980484317) (lf 16980484317))) (node (node (lf 51129237020685) (lf 1080956277062172688) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 1135020364117213262) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 1062926485121859596) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 1044956066809086040) (lf 3473693) (lf 3473693))) (node (node (lf 88255274378863047984037892) (lf 864776894657495068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027415749) (lf 134155384815652) (lf 14027415749) (lf 14027415749)) (node (lf 7584211023) (lf 93464394285092) (lf 7584211023) (lf 7584211023)) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 981870486714220572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472298791108) (lf 13960208464) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13577380161132323209296) (lf 1044932977064558628) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 15944059559947) (lf 878307490923020316) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384938639) (lf 864785690750517292) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076821) (lf 122610311200856) (lf 51133264076821) (lf 51133264076821)) (node (lf 140753999134904) (lf 108863597101106) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1237015) (lf 105558753935395) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 1135012667535654964) (lf 1515703) (lf 1515703)) (node (lf 1585317652275527712) (lf 936823495189987336) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 2023615) (lf 9002893911361545863218) (lf 2023615) (lf 2023615))) (node (node (lf 14832345237) (lf 138546787024912) (lf 14832345237) (lf 14832345237)) (node (lf 98531217821735768159698950) (lf 891817738707189768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 9932832788) (lf 7449976939) (lf 7449976939)) (lf 3457327))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 8855211866882985787432) (lf 128105521160329) (lf 128105521160329)) (node (lf 113813078204559) (lf 1004411580500721714) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 114355115524132) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973579) (lf 94568939159596) (lf 1140973579) (lf 1140973579)) (node (lf 102816619585683) (lf 864785692092792876) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 7453151213295266594824) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 127555697705016) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805747849) (lf 1080977171206242382) (lf 10805747849) (lf 10805747849)) (node (lf 102816351084699) (lf 981884780365381686) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 990868890009763852) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 1098979471933505592) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 119852807913488) (lf 1269903) (lf 1269903)) (node (lf 7047159879) (lf 12819005460) (lf 7047159879) (lf 7047159879)) (node (lf 68726792478765) (lf 882786896731209748) (lf 68726792478765) (lf 68726792478765)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 107215269134371) (lf 9597689991) (lf 9597689991)) (node (lf 102816082665643) (lf 819747496795750440) (lf 102816082665643) (lf 102816082665643)) (node (lf 663569) (lf 1004413780731969604) (lf 663569) (lf 663569)) (node (lf 68727329300533) (lf 97867675353126) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10035389081661512728588) (lf 95663149309998) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325255864357) (lf 864786790262145070) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765696388745191374874) (lf 1098953083654012936) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067180253) (lf 134153707094086) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107389979) (lf 864776894657298448) (lf 6107389979) (lf 6107389979)) (node (lf 138551351525532) (lf 981890277923520576) (lf 138551351525532) (lf 138551351525532)) (node (lf 16443580645) (lf 120955675049996) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 9003056050843736145988) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 7600833263271384809500) (lf 1335331) (lf 1335331)) (node (lf 12101532535098593296392) (lf 1826852) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 132507057823917) (lf 11140382756) (lf 132507057823917) (lf 132507057823917)) (lf 3162443))) (node (node (node (lf 1138699) (lf 113260637044752) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 1134999473396285480) (lf 59926403964941) (lf 59926403964941)) (node (lf 981902380672499858) (lf 1004418179181199434) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023639) (lf 8707908129171172032550) (lf 2023639) (lf 2023639))) (node (node (lf 14161436819) (lf 864791194952532022) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 981880382318870574) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294557) (lf 6789203534629336137736) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 129756465823826) (lf 1056879) (lf 1056879))) (node (node (lf 10478164982626875817996) (lf 819749693805658128) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1153027620231119008) (lf 1080981565829988436) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 882786895388770324) (lf 16577781959) (lf 16577781959)) (lf 3473695)) (node (node (lf 30239724216359) (lf 1080949679992504348) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722117) (lf 1099000915765919782) (lf 14832722117) (lf 14832722117)) (node (lf 16175194347) (lf 13153894436) (lf 16175194347) (lf 16175194347)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 8855419025868775440412) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970471896088716) (lf 1564760) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507192074449) (lf 990893079265738788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887652990688889487364) (lf 1080953531236483100) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664227982) (lf 981879282806980652) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 1099008066416705644) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 11946098738) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 981890277923356707) (lf 1237139) (lf 1237139)) (node (lf 1515689) (lf 119852807913524) (lf 1515689) (lf 1515689)) (node (lf 876645) (lf 1044909887320686600) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 1098976173398622258) (lf 2105473) (lf 2105473))) (node (node (lf 270351) (lf 102260219002896) (lf 270351) (lf 270351)) (node (lf 1035945575865442498) (lf 1004418174752014344) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040960235) (lf 134150351650836) (lf 16040960235) (lf 16040960235)) (lf 3326259))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 7600842277067709333544) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8191291231262545068174) (lf 1004417078058942514) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 1098993765584617508) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239499) (lf 878307491996762156) (lf 3154239499) (lf 3154239499)) (node (lf 837769598262853778) (lf 927836086876094508) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 999917328870719638) (lf 8117233999950018412552) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 114362363281476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828750302433935496) (lf 119857706909780) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953542829) (lf 864793388674187322) (lf 12953542829) (lf 12953542829)) (node (lf 8929278100447367282850) (lf 8560036924712169029644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 936856480538820676) (lf 3227907) (lf 3227907))) (node (node (lf 1564823) (lf 1135039055815114768) (lf 1564823) (lf 1564823)) (node (lf 7047094341) (lf 860288693830090772) (lf 7047094341) (lf 7047094341)) (node (lf 13429734148749317144620) (lf 891794095985967124) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3473729))) (node (node (node (lf 11208351879) (lf 107212852920336) (lf 11208351879) (lf 11208351879)) (node (lf 129205167038635) (lf 8855274917277769089064) (lf 129205167038635) (lf 129205167038635)) (node (lf 16107839694) (lf 1098986074036666436) (lf 16107839694) (lf 16107839694)) (node (lf 13724936101522781667380) (lf 114360350015526) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1543675923) (lf 105564055535668) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741415444) (lf 837765193840148526) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 121510733439131) (lf 8560036922513145774088) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719069) (lf 127556905664586) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698127515) (lf 1080949679992307728) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 8855401031261475225664) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 7674647252368028483596) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 990900775847395398) (lf 3457297) (lf 3457297))) (node (node (lf 417827) (lf 8855211860285916020764) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 122608700391460) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484325) (lf 891803990382395428) (lf 16980484325) (lf 16980484325)) (lf 3440975))) (node (node (node (lf 5033517067) (lf 117660831105040) (lf 5033517067) (lf 5033517067)) (node (lf 130303739125901) (lf 8855419032465845207080) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133264076883) (lf 1099000918181838922) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781975) (lf 108863060230186) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465157) (lf 100066497560630) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 9298239972726016966702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 7748434226463977652232) (lf 8389369885) (lf 8389369885)) (node (lf 14093889000144529899582) (lf 15838576728) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10537361557) (lf 94563637493776) (lf 10537361557) (lf 10537361557)) (node (lf 614467) (lf 1135039055815114836) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 81369766330388) (lf 1908841) (lf 1908841)) (lf 3227941)) (node (node (lf 30239724199943) (lf 7084387479601361141788) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832722061) (lf 1004413778987139114) (lf 14832722061) (lf 14832722061)) (node (lf 16040943823) (lf 14093533220) (lf 16040943823) (lf 16040943823)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 8043645193033766928412) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611409) (lf 14966784056) (lf 15906611409) (lf 15906611409)) (node (lf 8855513644349823500462) (lf 16375513124) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 138549404860432) (lf 11476787339) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 6862972516317008347180) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327672045651) (lf 1062972121565462608) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577798329) (lf 129753781469226) (lf 16577798329) (lf 16577798329))) (node (node (lf 10182981059645553156114) (lf 927843788759089210) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 35737953558569) (lf 102260219002932) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 8117396129536604045320) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 129757942218856) (lf 2105535) (lf 2105535))) (node (node (lf 88521223348365) (lf 1080959575597105168) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 122604673597448) (lf 1728707) (lf 1728707)) (node (lf 16175145191) (lf 97866467393556) (lf 16175145191) (lf 16175145191)) (lf 3326247))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 6715389554328785485864) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920481182758518798) (lf 15571083368) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1153054011731837160) (lf 1044942872669356068) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11610988683) (lf 837761900606865448) (lf 11610988683) (lf 11610988683)) (node (lf 63225610018867) (lf 819749695819005996) (lf 63225610018867) (lf 63225610018867)) (node (lf 102762974726248130400518164) (lf 7453115184498247565320) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8255332443) (lf 107764488110136) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642899) (lf 1080969474624847936) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 7084387493895012302902) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892581) (lf 747674506507878412) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 8560172056890246201400) (lf 8657969217) (lf 8657969217))) (node (node (lf 10551816850932691550222) (lf 1080969471201902608) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 5436399685) (lf 14966423564) (lf 5436399685) (lf 5436399685)) (node (lf 16040943787) (lf 801722103438393364) (lf 16040943787) (lf 16040943787)) (lf 3506487))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 58827026571307) (lf 864783491727261736) (lf 58827026571307) (lf 58827026571307)) (node (lf 663631) (lf 1099000916571226162) (lf 663631) (lf 663631)) (node (lf 16577880243) (lf 1044956066809085988) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 1080958479508570156) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579237) (lf 1080958476085788716) (lf 31339638579237) (lf 31339638579237)) (node (lf 729175) (lf 801715503818375176) (lf 729175) (lf 729175)) (node (lf 14020102025499227619436) (lf 129755526299716) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 101165808386184) (lf 1080983768276009050) (lf 101165808386184) (lf 101165808386184)) (node (lf 16980074653) (lf 1080966172667183162) (lf 16980074653) (lf 16980074653)) (node (lf 7852630117) (lf 765688908372852748) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 9002956971651933814852) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 8855193845887406506012) (lf 4362346525) (lf 4362346525)) (node (lf 7047159889) (lf 122605479329812) (lf 7047159889) (lf 7047159889)) (node (lf 16175177963) (lf 8117513229723985657876) (lf 16175177963) (lf 16175177963)) (lf 3227973))) (node (node (node (lf 1122313) (lf 10939170832) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810658) (lf 8855301938875533361192) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033618214931) (lf 1004418178912763974) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549861) (lf 129753513033766) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 117658683621428) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 864786791604420654) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 108860778528776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 120960238452816) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698373275) (lf 927833887449874448) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 963883575726997582) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 891789697939456012) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 1098993765584666706) (lf 3293461) (lf 3293461))) (node (node (lf 55528357437477) (lf 8855220867485170778140) (lf 55528357437477) (lf 55528357437477)) (node (lf 15772377291) (lf 14965997604) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 882798990016725028) (lf 1957999) (lf 1957999)) (lf 3277139)))) (node (node (node (node (lf 1106053) (lf 3260771) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447522) (lf 8043708243428550230044) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832672909) (lf 14966898758) (lf 14832672909) (lf 14832672909)) (node (lf 111225898279995991999184976) (lf 936846584397053988) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624500363) (lf 819744752848519196) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 9297942734051098345516) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 1004423677276291154) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248886969) (lf 1062942977796276266) (lf 17248886969) (lf 17248886969))) (node (node (lf 10537312403) (lf 1135009371618508858) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 963875879145439284) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 882780299661443080) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 7674674294856513683506) (lf 2056383) (lf 2056383))) (node (node (lf 14832378013) (lf 5637570576) (lf 14832378013) (lf 14832378013)) (node (lf 1630279) (lf 860288693024784392) (lf 1630279) (lf 1630279)) (node (lf 16175145129) (lf 111060607123476) (lf 16175145129) (lf 16175145129)) (lf 3326251))) (node (node (node (lf 1409359877) (lf 3309941) (lf 1409359877) (lf 1409359877)) (node (lf 10920940896786378424328) (lf 774711500521963560) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 131405666967751) (lf 860288695843356722) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011597586640) (lf 1044943972181000228) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 11611119757) (lf 981877088682983464) (lf 11611119757) (lf 11611119757)) (node (lf 92487031319406406334308386) (lf 837764094328520748) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104419557713788998) (lf 81372987424776) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980599003) (lf 115461069619256) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659209) (lf 113260637093966) (lf 10134659209) (lf 10134659209)) (node (lf 16845856947) (lf 7896071254737473241142) (lf 16845856947) (lf 16845856947)) (node (lf 1925351) (lf 891789696731217932) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 8117513249515194957880) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 1080977167783411728) (lf 1564833) (lf 1564833)) (node (lf 5973352519) (lf 122604942458892) (lf 5973352519) (lf 5973352519)) (node (lf 9224444023324234301610) (lf 7748461254658811691028) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440955))) (node (node (node (lf 2617434119) (lf 94568939282476) (lf 2617434119) (lf 2617434119)) (node (lf 58827831894059) (lf 981877083783725096) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465169) (lf 1099000916973879352) (lf 5436465169) (lf 5436465169)) (node (lf 9224480056519836713138) (lf 1099005860212703268) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 864786796906020910) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64324987412517) (lf 9298140892434703007788) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626206978123) (lf 74772696563720) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245805) (lf 120959567364166) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 774704900767711248) (lf 6107144219) (lf 6107144219)) (node (lf 16979959965) (lf 8855365002464456196160) (lf 16979959965) (lf 16979959965)) (node (lf 7852564517) (lf 114358605185036) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 1098986069003272260) (lf 3178765) (lf 3178765))) (node (node (lf 532513) (lf 6715389547731715719196) (lf 532513) (lf 532513)) (node (lf 12101532535098593296452) (lf 1099000914557960212) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15906726061) (lf 1062930883168370708) (lf 15906726061) (lf 15906726061)) (lf 3162439))) (node (node (node (lf 11342520455) (lf 105564055535632) (lf 11342520455) (lf 11342520455)) (node (lf 1417261) (lf 963862685006069800) (lf 1417261) (lf 1417261)) (node (lf 133605361377491) (lf 1099000917913403462) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 8560118003799113007142) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 131948912074804) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 9298023799943902789678) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869909) (lf 127552476479496) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131228) (lf 14093582418) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10477894764999764770828) (lf 1134999473395925008) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441187619047669792) (lf 9298140911126400680014) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15638257831) (lf 747678904554389524) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 1098999263142838360) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414891845003001860) (lf 85767544537116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14832771275) (lf 12819152934) (lf 14832771275) (lf 14832771275)) (node (lf 7584210991) (lf 990885382684229668) (lf 7584210991) (lf 7584210991)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 1080949679992766492) (lf 1384489) (lf 1384489)) (node (lf 990906280788394124) (lf 14966980688) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13577380161132188991568) (lf 882806686598234148) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 15944059559941) (lf 927831143905607708) (lf 15944059559941) (lf 15944059559941)) (node (lf 855780147877691534) (lf 927836086473228332) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 129757338239064) (lf 64327403610181) (lf 64327403610181)) (node (lf 135256306679992) (lf 111062620389426) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3691175955) (lf 107215269298240) (lf 3691175955) (lf 3691175955)) (node (lf 12953526441) (lf 113255335444532) (lf 12953526441) (lf 12953526441)) (node (lf 1585337443753328672) (lf 8707800026287440527368) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1958111) (lf 9002902918560800620594) (lf 1958111) (lf 1958111))) (node (node (lf 14832345229) (lf 864791188308672528) (lf 14832345229) (lf 14832345229)) (node (lf 127008023109831) (lf 1004411577682149384) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 120956211920916) (lf 7315742795) (lf 7315742795)) (lf 3506479))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 101166412513416) (lf 9297933724652820332584) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405532717199) (lf 909832140035276850) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 1098992666072973348) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 819749701120606252) (lf 1140973575) (lf 1140973575)) (node (lf 133603213631667) (lf 7896071249239915102252) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 7674512142180183867400) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 129754720993336) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416458901) (lf 1135020366734786638) (lf 12416458901) (lf 12416458901)) (node (lf 138001260109995) (lf 1080963973643927606) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 1044912086343516172) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 8560280143281303289912) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 131948912214032) (lf 1564827) (lf 1564827)) (node (lf 5973270537) (lf 14966489108) (lf 5973270537) (lf 5973270537)) (node (lf 68727060930661) (lf 8117450179329202356244) (lf 68727060930661) (lf 68727060930661)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 105564055560256) (lf 10134560903) (lf 10134560903)) (node (lf 96218878664843) (lf 7896026211044618059816) (lf 96218878664843) (lf 96218878664843)) (node (lf 7583965201) (lf 1004418178778546244) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 101166210285606) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035389081661512728584) (lf 100066497314868) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64325255864341) (lf 95663149187118) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696388745191309338) (lf 91268592222216) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980599021) (lf 114362765934666) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537361555) (lf 927827290380009488) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671697289372) (lf 1080969471202066496) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 15638241477) (lf 127552744914956) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 9003074065242245660740) (lf 3326221) (lf 3326221))) (node (node (lf 303139) (lf 774704903452196892) (lf 303139) (lf 303139)) (node (lf 12101532535098593280008) (lf 122607492284452) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16980517101) (lf 801731996492808228) (lf 16980517101) (lf 16980517101)) (lf 3244363))) (node (node (node (lf 2885787659) (lf 113262784528400) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 8043744278822639026216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089988771729391762) (lf 122609103208522) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023607) (lf 97867943788586) (lf 2023607) (lf 2023607))) (node (node (lf 7748434236364146507923) (lf 864791188510081078) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1080959575597416494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 7231925392399170682888) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 134154512400466) (lf 1007735) (lf 1007735))) (node (node (lf 10478164980977407000588) (lf 837764092583575568) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 1135024762163740756) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 891794094777729044) (lf 16577781927) (lf 16577781927)) (lf 3490079)) (node (node (lf 56628003282983) (lf 1134992876326256668) (lf 56628003282983) (lf 56628003282983)) (node (lf 15906463941) (lf 12819185706) (lf 15906463941) (lf 15906463941)) (node (lf 16175194343) (lf 13288128548) (lf 16175194343) (lf 16175194343)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 9298140883638609985564) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472298741900) (lf 1826904) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 141303419347177) (lf 1044936275599491108) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887652997286160605194) (lf 1134996726765027356) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8781505959233624260750) (lf 1080958476085526572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 5460866824533992112136) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615731) (lf 120958225186866) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237127) (lf 981890282822516800) (lf 1237127) (lf 1237127)) (node (lf 1531963) (lf 131948912214068) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 1098953083654438920) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 9003056040948131495986) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 927847081589604368) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 122604674023432) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846266603) (lf 7231925398996240449556) (lf 16846266603) (lf 16846266603)) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468488) (lf 783718699776720936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125297806) (lf 1004418177570586674) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 120952453791780) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 927836092177694764) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376620322978) (lf 8043708252224643252268) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553951382) (lf 8707529810309797806088) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 115461874925636) (lf 2072701) (lf 2072701))) (node (node (lf 87970997764232) (lf 131948912214051) (lf 87970997764232) (lf 87970997764232)) (node (lf 12953542813) (lf 8043645209526441345082) (lf 12953542813) (lf 12953542813)) (node (lf 7315726437) (lf 93467883945996) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 8707800059272789360708) (lf 3260675) (lf 3260675))) (node (node (lf 1826967) (lf 6346436651858344083484) (lf 1826967) (lf 1826967)) (node (lf 5436383241) (lf 1004410478975811604) (lf 5436383241) (lf 5436383241)) (node (lf 13429788193594314407980) (lf 9002902902068126203924) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506497))) (node (node (node (lf 13355835527) (lf 92369915805712) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 7600923341861002149928) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 1099000917779185732) (lf 1728595) (lf 1728595)) (node (lf 13724904574675183108148) (lf 115459861659686) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3422724115) (lf 105557613084724) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 8043618181331607306286) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 93467615510536) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050869) (lf 129755928952906) (lf 17249050869) (lf 17249050869))) (node (node (lf 12550627475) (lf 1134992876326060048) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 9298122889031309770816) (lf 516155) (lf 516155)) (node (lf 1099008067021611204) (lf 801717705391882252) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490065) (lf 1044943972181147718) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 9297933718055750565916) (lf 1368227) (lf 1368227)) (node (lf 12175328519691862294538) (lf 122608834625572) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104127590573) (lf 91265370996772) (lf 139104127590573) (lf 139104127590573)) (lf 3457359))) (node (node (node (lf 9597722763) (lf 119857706909712) (lf 9597722763) (lf 9597722763)) (node (lf 15906218125) (lf 9298140890235679752232) (lf 15906218125) (lf 15906218125)) (node (lf 48933972369477) (lf 945870283775557712) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 114360618450986) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190509573) (lf 963870386754863158) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653868811560468630) (lf 864791188308672564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 801715506368626696) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 16375513176) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230805) (lf 1080958476085461008) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 9298140915524447191126) (lf 680003) (lf 680003)) (node (lf 62129454227497) (lf 1044916484390027284) (lf 62129454227497) (lf 62129454227497)) (lf 3260709)) (node (node (lf 56628540203047) (lf 837755298235498524) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906463885) (lf 1004418177033715754) (lf 15906463885) (lf 15906463885)) (node (lf 16040943791) (lf 720932) (lf 16040943791) (lf 16040943791)) (lf 3408225))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 8855301932278463594524) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832771213) (lf 13154902084) (lf 14832771213) (lf 14832771213)) (node (lf 1974385) (lf 828760191729549348) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 756694358065217564) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 7084333445201925619756) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132995624981) (lf 1098992671106433104) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248985321) (lf 134151828045866) (lf 17248985321) (lf 17248985321))) (node (node (lf 10182981059645083369476) (lf 102265520816186) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953542185) (lf 1080966172666970164) (lf 35737953542185) (lf 35737953542185)) (node (lf 138553297944732) (lf 8560117987306438590472) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 134155988795496) (lf 2056439) (lf 2056439))) (node (node (lf 10805813397) (lf 1135002771930857488) (lf 10805813397) (lf 10805813397)) (node (lf 1613893) (lf 860280996443275272) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 101165002326036) (lf 15638257833) (lf 15638257833)) (lf 3424553))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 6862963506918730334248) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300615) (lf 15839256684) (lf 114912858300615) (lf 114912858300615)) (node (lf 1085498367919587536) (lf 1062957271447273508) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 95118293049477) (lf 864783498371137576) (lf 95118293049477) (lf 95118293049477)) (node (lf 32439150206995) (lf 8043600165833586163756) (lf 32439150206995) (lf 32439150206995)) (node (lf 1761367) (lf 8707493781512778776584) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 108863999754296) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 1080971125838446656) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532957843482) (lf 837769591886659638) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925349) (lf 9395535884) (lf 1925349) (lf 1925349)) (node (lf 1056833) (lf 9002893914660080746552) (lf 1056833) (lf 1056833))) (node (node (lf 1319067) (lf 1135012667535654928) (lf 1319067) (lf 1319067)) (node (lf 5973270597) (lf 1004411577950584844) (lf 5973270597) (lf 5973270597)) (node (lf 16846250187) (lf 8560090972305744085012) (lf 16846250187) (lf 16846250187)) (lf 3277113))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 32438613270539) (lf 927833887449972776) (lf 32438613270539) (lf 32438613270539)) (node (lf 7583965263) (lf 1004411580903374904) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 1062970465587003428) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 1135001675037114412) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579221) (lf 1135001672419541036) (lf 31339638579221) (lf 31339638579221)) (node (lf 729173) (lf 828737101985251336) (lf 729173) (lf 729173)) (node (lf 14020102025499227619420) (lf 134153572876356) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1269787) (lf 1135026963804553306) (lf 1269787) (lf 1269787)) (node (lf 12953428125) (lf 1135009369000935482) (lf 12953428125) (lf 12953428125)) (node (lf 7315693637) (lf 97865930522636) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 990899676335767620) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 9297915703657241051164) (lf 270365) (lf 270365)) (node (lf 5973352457) (lf 1044940126843371540) (lf 5973352457) (lf 5973352457)) (node (lf 132507057873069) (lf 8707809040083765051412) (lf 132507057873069) (lf 132507057873069)) (lf 3260741))) (node (node (node (lf 22541129293831) (lf 100066497314832) (lf 22541129293831) (lf 22541129293831)) (node (lf 8633859947400709554314) (lf 9298023796645367906344) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438002440724053245970) (lf 122608834773062) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554908754148) (lf 134151559610406) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12013707411) (lf 119857706909748) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 7896071250339426730030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 114358336749576) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549869) (lf 127557308317776) (lf 16980549869) (lf 16980549869))) (node (node (lf 8043618171440365453450) (lf 92364614205456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 981897974504915022) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 8707754992490189996044) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 9003002015344788996178) (lf 3326229) (lf 3326229))) (node (node (lf 29139809902597) (lf 9297942725255005323292) (lf 29139809902597) (lf 29139809902597)) (node (lf 14698504331) (lf 122610311200804) (lf 14698504331) (lf 14698504331)) (node (lf 7584211051) (lf 891806189405683748) (lf 7584211051) (lf 7584211051)) (lf 3293523)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 8855364982673246896156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906414733) (lf 13557555274) (lf 15906414733) (lf 15906414733)) (node (lf 13577312605488510992464) (lf 97862440861732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7453250302387237781643) (lf 837759151358033948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 819749693805723692) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076869) (lf 1062972121699680338) (lf 51133264076869) (lf 51133264076869)) (node (lf 140753999134952) (lf 101167015591986) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10537312389) (lf 927847087293972544) (lf 10537312389) (lf 10537312389)) (node (lf 12416639145) (lf 981890277923356724) (lf 12416639145) (lf 12416639145)) (node (lf 6241853521) (lf 9002893888271801679880) (lf 6241853521) (lf 6241853521)) (node (lf 2023663) (lf 828760193877082162) (lf 2023663) (lf 2023663))) (node (node (lf 10537312397) (lf 119852807651344) (lf 10537312397) (lf 10537312397)) (node (lf 5839118407) (lf 882810539452432392) (lf 5839118407) (lf 5839118407)) (node (lf 1080992019110461608) (lf 114359142055956) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359023))) (node (node (node (lf 2483101701) (lf 3342709) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160359) (lf 7895981175048344272936) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858267791) (lf 882810542271004722) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 1062958370958917668) (lf 1990771) (lf 1990771))) (node (node (lf 774704907278172292) (lf 1080956280485314600) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 92487031301390908245950482) (lf 8855274919476792344620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104419557713788950) (lf 6567707497755597504520) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980598971) (lf 12348751928) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416376981) (lf 963883580894396494) (lf 12416376981) (lf 12416376981)) (node (lf 12550758555) (lf 8043645207327418089526) (lf 12550758555) (lf 12550758555)) (node (lf 1990887) (lf 936825693676011532) (lf 1990887) (lf 1990887)) (node (lf 2105585) (lf 9002956965054864048184) (lf 2105585) (lf 2105585))) (node (node (lf 1826977) (lf 1135020364117164048) (lf 1826977) (lf 1826977)) (node (lf 7047094343) (lf 1099000914021089292) (lf 7047094343) (lf 7047094343)) (node (lf 1941613) (lf 828743701202665492) (lf 1941613) (lf 1941613)) (lf 3506491))) (node (node (node (lf 4764917767) (lf 10939293748) (lf 4764917767) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 1080956277062271016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434513) (lf 891820491177246788) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 1099008059235991588) (lf 2007157) (lf 2007157))) (node (node (lf 82209907356971112272592904) (lf 878307492130979886) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64324987412501) (lf 9298239971626505338924) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398212635) (lf 990866690986508296) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245789) (lf 127556637229126) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959644179) (lf 783712100156669968) (lf 3959644179) (lf 3959644179)) (node (lf 105565599924380) (lf 9298086860234290741312) (lf 105565599924380) (lf 105565599924380)) (node (lf 6778560549) (lf 115458116829196) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 9003002007648207601732) (lf 3244301) (lf 3244301))) (node (node (lf 1319069) (lf 6862963500321660567580) (lf 1319069) (lf 1319069)) (node (lf 12101460473105837752328) (lf 122606955348004) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 139104396091621) (lf 1098959680724205588) (lf 139104396091621) (lf 139104396091621)) (lf 3424585))) (node (node (node (lf 11342520453) (lf 105557613084688) (lf 11342520453) (lf 11342520453)) (node (lf 24741897609229) (lf 981877083783987240) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605092909203) (lf 936859785985917002) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023667) (lf 8560172046994641551398) (lf 2023667) (lf 2023667))) (node (node (lf 12013756563) (lf 138549404860468) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 927837186387722286) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369947) (lf 129751499767816) (lf 8389369947) (lf 8389369947)) (node (lf 1056891) (lf 120960372670546) (lf 1056891) (lf 1056891))) (node (node (lf 85837127537679366701088780) (lf 783720896249823248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 9298239990318203011150) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 9932406804) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 1099008059235991640) (lf 3522845) (lf 3522845))) (node (node (lf 88255274414894044026257412) (lf 963856087936040988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15906513099) (lf 14966636582) (lf 15906513099) (lf 15906513099)) (node (lf 7449927727) (lf 11945787428) (lf 7449927727) (lf 7449927727)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 1134992876326518812) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062963874826322060) (lf 14094426194) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 132507192107241) (lf 936849882931986468) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 24740957921293) (lf 89620667334684) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 94563637559340) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 134155384815704) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753999036600) (lf 114361155321906) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 5838659603) (lf 963875884313002048) (lf 5838659603) (lf 5838659603)) (node (lf 12953526441) (lf 1080977167783411764) (lf 12953526441) (lf 12953526441)) (node (lf 1585337443753263136) (lf 945830694444744712) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 1958079) (lf 936846584934170674) (lf 1958079) (lf 1958079))) (node (node (lf 8117288054694580748428) (lf 100061195714576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 936853734980976648) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 127553281785876) (lf 7315742763) (lf 7315742763)) (lf 3162419))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 127555698237606) (lf 783718697629237288) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532684431) (lf 1004413779524010034) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896947) (lf 115454627168292) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 837764099630121004) (lf 3154255887) (lf 3154255887)) (node (lf 133602945163411) (lf 8043645201829859950636) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164759) (lf 7748299118475156291592) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846250171) (lf 134152767569976) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416360585) (lf 1135020368882270286) (lf 12416360585) (lf 12416360585)) (node (lf 138001260109979) (lf 1135007169977679926) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 91268860657676) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 9003002001051137835064) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 138546787287056) (lf 1826971) (lf 1826971)) (node (lf 7047012361) (lf 860285395295158292) (lf 7047012361) (lf 7047012361)) (node (lf 68727060930605) (lf 8707745989688981749780) (lf 68727060930605) (lf 68727060930605)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 138549404860483) (lf 11208302727) (lf 11208302727)) (node (lf 129204361732267) (lf 7084387486198430908456) (lf 129204361732267) (lf 129204361732267)) (node (lf 7583965201) (lf 122608700555332) (lf 7583965201) (lf 7583965201)) (node (lf 13724936101522781798484) (lf 107763280150566) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10035389081661512712200) (lf 102265520603188) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64324987297813) (lf 819750795330633774) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 6789149491433807593480) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599005) (lf 13556711498) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537361547) (lf 85767544340496) (lf 10537361547) (lf 10537361547)) (node (lf 138550948757660) (lf 1135012667535818816) (lf 138550948757660) (lf 138550948757660)) (node (lf 16443613413) (lf 129751768203276) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 936857580050448454) (lf 3375377) (lf 3375377))) (node (node (lf 319523) (lf 7895981168451274506268) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 105015708942372) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 828753594659684388) (lf 139104396091565) (lf 139104396091565)) (lf 3293515))) (node (node (node (lf 5033271307) (lf 10939432976) (lf 5033271307) (lf 5033271307)) (node (lf 11611234445) (lf 8855401018067335692328) (lf 11611234445) (lf 11611234445)) (node (lf 1089990970752647314) (lf 1062960575552520266) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 101166478721066) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 878307492667850806) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1135002771931168814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 7453286321284087955464) (lf 8389369941) (lf 8389369941)) (node (lf 1007727) (lf 14764703832) (lf 1007727) (lf 1007727))) (node (node (lf 10478164982626875768844) (lf 864785690750451728) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 565315) (lf 1080983764853276756) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 936830091722522644) (lf 15503777959) (lf 15503777959)) (lf 3178789)) (node (node (lf 30239321546759) (lf 7084369465202851627036) (lf 30239321546759) (lf 30239321546759)) (node (lf 13624713357) (lf 14966669354) (lf 13624713357) (lf 13624713357)) (node (lf 16175194319) (lf 13556596772) (lf 16175194319) (lf 16175194319)) (lf 3490139)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 9298239962830412316700) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 14765514844) (lf 1695823) (lf 1695823)) (node (lf 132507057856721) (lf 891820483057057828) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887652997285959254020) (lf 774711505823563816) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 1135001672419278892) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 630578717038575624) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615723) (lf 127555295051826) (lf 8389615723) (lf 8389615723))) (node (node (lf 1499287) (lf 981890277923381312) (lf 1499287) (lf 1499287)) (node (lf 32439015923739) (lf 138546787287092) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 8560280116893024223240) (lf 876647) (lf 876647)) (node (lf 1056893) (lf 7748515317645549535288) (lf 1056893) (lf 1056893))) (node (node (lf 221199) (lf 105558753935376) (lf 221199) (lf 221199)) (node (lf 1035941177349128326) (lf 1099000913752653832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726091) (lf 7305712375291212873748) (lf 15906726091) (lf 15906726091)) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 127555698237576) (lf 7895990182247599030312) (lf 127555698237576) (lf 127555698237576)) (node (lf 8781650092566125265038) (lf 122607492595762) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662547) (lf 127550328864804) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 94568939421740) (lf 11745222795) (lf 11745222795)) (node (lf 1089971177395601554) (lf 8855364991469339918380) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553853078) (lf 9002677715489687502856) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732084845) (lf 13154058308) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101165808402580) (lf 131952334995540) (lf 101165808402580) (lf 101165808402580)) (node (lf 16980123835) (lf 8855301948771138011194) (lf 16980123835) (lf 16980123835)) (node (lf 7852597349) (lf 7231889365801174908940) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 945863679793578052) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 7084306414808068325404) (lf 1564815) (lf 1564815)) (node (lf 7047159877) (lf 909832138022010900) (lf 7047159877) (lf 7047159877)) (node (lf 13429788191944845590572) (lf 936830092259754004) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522881))) (node (node (node (lf 11208417415) (lf 94568939094032) (lf 11208417415) (lf 11208417415)) (node (lf 129205167055019) (lf 864783493069537320) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618231379) (lf 909835989198389318) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676543674628493180980) (lf 11140792358) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570207763) (lf 107215269134388) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 8855274920576303972398) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855771) (lf 97865662087176) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224653533) (lf 134153975529546) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111123) (lf 774711497837576208) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 8855419045659984740416) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 8560117989505461846028) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 1098992666073038928) (lf 3522833) (lf 3522833))) (node (node (lf 1400995) (lf 6862972507520915324956) (lf 1400995) (lf 1400995)) (node (lf 14698537163) (lf 122609103093796) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 1044926379994693668) (lf 15906676909) (lf 15906676909)) (lf 3490127))) (node (node (node (lf 10403029131) (lf 119859854393360) (lf 10403029131) (lf 10403029131)) (node (lf 129753983303820) (lf 9298239969427482083368) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327403610195) (lf 1004418179583852624) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577650871) (lf 11409227818) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801187861) (lf 1080963977066709046) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 100061195714612) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 8117369107938839773192) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 127558113624156) (lf 2105591) (lf 2105591))) (node (node (lf 10537361549) (lf 837765192095219728) (lf 10537361549) (lf 10537361549)) (node (lf 1614019) (lf 9298239996915272777818) (lf 1614019) (lf 1614019)) (node (lf 7047258153) (lf 91269397528596) (lf 7047258153) (lf 7047258153)) (lf 3309861)) (node (node (lf 88859811120682653817520134) (lf 7600923335263932383260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832771269) (lf 1099000916034355242) (lf 14832771269) (lf 14832771269)) (node (lf 16040911055) (lf 14764703780) (lf 16040911055) (lf 16040911055)) (lf 3440993))))) (node (node (node (node (node (lf 155659) (lf 3162467) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 9298023790048298139676) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906513037) (lf 14966882372) (lf 15906513037) (lf 15906513037)) (node (lf 62129856946257) (lf 882803388063301668) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476885643) (lf 774708756574732316) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 783720898799976492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158341) (lf 1099000918584492112) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248985273) (lf 8707746001783609655338) (lf 17248985273) (lf 17248985273))) (node (node (lf 83418980840616371454885892) (lf 963872585778118714) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1405154423445291048) (lf 927847081589604404) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1827035) (lf 9002839845076273135624) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 134156257230956) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682645) (lf 105557411659792) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940565910645915652) (lf 12818907144) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145189) (lf 107762072190996) (lf 16175145189) (lf 16175145189)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 7084324435803647606824) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967755) (lf 16376127604) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731837136) (lf 1098986069003108388) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537246853) (lf 878307491728326696) (lf 10537246853) (lf 10537246853)) (node (lf 63225878454323) (lf 8855256905078282829868) (lf 63225878454323) (lf 63225878454323)) (node (lf 48934106587207) (lf 666607514057605128) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 111063023042616) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 1135012670153392192) (lf 14429642887) (lf 14429642887)) (node (lf 12550824107) (lf 7600923349557583544374) (lf 12550824107) (lf 12550824107)) (node (lf 1990885) (lf 828739301008506892) (lf 1990885) (lf 1990885)) (node (lf 2105597) (lf 9002947957855609290808) (lf 2105597) (lf 2105597))) (node (node (lf 1319063) (lf 113255335444496) (lf 1319063) (lf 1319063)) (node (lf 7047012421) (lf 1004413776973873164) (lf 7047012421) (lf 7047012421)) (node (lf 16846250155) (lf 7231952420594004721684) (lf 16846250155) (lf 16846250155)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 10939293712) (lf 2617319431) (lf 2617319431)) (node (lf 58827831877675) (lf 92364614303784) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465169) (lf 936853738202202168) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 1098999263142838308) (lf 16846315699) (lf 16846315699))) (node (node (lf 927837190347636870) (lf 95668450787374) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 64325255864371) (lf 8043744281021662281772) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 882780298319003656) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227553884) (lf 114362497499206) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1946378259) (lf 1135039058432458864) (lf 1946378259) (lf 1946378259)) (node (lf 16980123821) (lf 927847081992372288) (lf 16980123821) (lf 16980123821)) (node (lf 7315693605) (lf 101164465455116) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 1044942872669519940) (lf 3211529) (lf 3211529))) (node (node (lf 4362346513) (lf 6420241642551826022428) (lf 4362346513) (lf 4362346513)) (node (lf 7047094281) (lf 1062954525352886292) (lf 7047094281) (lf 7047094281)) (node (lf 16980484331) (lf 990873288056700948) (lf 16980484331) (lf 16980484331)) (lf 3293509))) (node (node (node (lf 2751602697) (lf 102265520603152) (lf 2751602697) (lf 2751602697)) (node (lf 8633913990596238000266) (lf 7896134297435675148328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020455122562727954) (lf 1062958376529264710) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 7231952430489609371686) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 131948911951907) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 8043645202929371578414) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 9127526408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549853) (lf 129756331606096) (lf 16980549853) (lf 16980549853))) (node (node (lf 1286173) (lf 963862685005709328) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 1080977167783460942) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 1044912086343942156) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 9003074072938827055186) (lf 3391773) (lf 3391773))) (node (node (lf 88253503491431971867082756) (lf 819740897712701468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634058124478159274122) (lf 129757338239012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211047) (lf 936842186350477348) (lf 7584211047) (lf 7584211047)) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 963856087936303132) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906611341) (lf 14966931530) (lf 15906611341) (lf 15906611341)) (node (lf 13577380161132323242064) (lf 990889780730806308) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1155085) (lf 864780749122306076) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 837764092583641132) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672078421) (lf 1099000918718709842) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153056760913526968) (lf 107764085456946) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 85771907383428) (lf 927848738507571264) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416639145) (lf 1080969471201902644) (lf 12416639145) (lf 12416639145)) (node (lf 1585337443753328720) (lf 891787498916200456) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 2023647) (lf 8117396152626348228658) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 131948911951888) (lf 121506572181645) (lf 121506572181645)) (node (lf 5302181895) (lf 1004410478170505224) (lf 5302181895) (lf 5302181895)) (node (lf 1925227) (lf 115458653700116) (lf 1925227) (lf 1925227)) (lf 3408175))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 8043555127638289121320) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967695) (lf 1004410480989077554) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986913395) (lf 1098987168514752548) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 1134999476013858856) (lf 1171471) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 7600923344060025405484) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104419557713690646) (lf 7231790284410349322248) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846315739) (lf 120958627840056) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416376969) (lf 981897979403911246) (lf 12416376969) (lf 12416376969)) (node (lf 16845856939) (lf 8855301946572114755638) (lf 16845856939) (lf 16845856939)) (node (lf 1892547) (lf 76971719819276) (lf 1892547) (lf 1892547)) (node (lf 2105537) (lf 1044936275599753272) (lf 2105537) (lf 2105537))) (node (node (lf 1269911) (lf 117653516222480) (lf 1269911) (lf 1269911)) (node (lf 5436399625) (lf 122605478903828) (lf 5436399625) (lf 5436399625)) (node (lf 68727060930667) (lf 7748515297854340235284) (lf 68727060930667) (lf 68727060930667)) (lf 3522875))) (node (node (node (lf 4765048839) (lf 102265520676922) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 7084369471799921393704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 925777) (lf 1004411581708681284) (lf 925777) (lf 925777)) (node (lf 68727329415221) (lf 93469628776486) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10035389073414974177288) (lf 95668451049518) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638464533) (lf 819750793317351470) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388745191374922) (lf 1044909887320260616) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16980599029) (lf 129755660517446) (lf 16980599029) (lf 16980599029))) (node (node (lf 3959644171) (lf 85765396856848) (lf 3959644171) (lf 3959644171)) (node (lf 138551351525548) (lf 963875879145603136) (lf 138551351525548) (lf 138551351525548)) (node (lf 15906709733) (lf 9395961868) (lf 15906709733) (lf 15906709733)) (node (lf 3260685) (lf 8707908145663846449220) (lf 3260685) (lf 3260685))) (node (node (lf 1581217) (lf 7084324429206577840156) (lf 1581217) (lf 1581217)) (node (lf 12101532530699875680264) (lf 1564708) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 16175177957) (lf 9003056024455457079316) (lf 16175177957) (lf 16175177957)) (lf 3457353))) (node (node (node (lf 92368171745412) (lf 107215269134352) (lf 92368171745412) (lf 92368171745412)) (node (lf 59926403964965) (lf 1080956277062533160) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970954113218) (lf 1004417079669555274) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023655) (lf 1044926379995103270) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 837769597188259894) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 963865983540953134) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 134149546344456) (lf 6241869853) (lf 6241869853)) (node (lf 1056887) (lf 127557442535506) (lf 1056887) (lf 1056887))) (node (node (lf 10478164982626875818004) (lf 94561490010128) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441222253865320480) (lf 981902372551442516) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911015) (lf 801722100888141844) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 9003074085033454960744) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 981870486713958428) (lf 1368103) (lf 1368103)) (node (lf 14027415693) (lf 1004403883113906214) (lf 14027415693) (lf 14027415693)) (node (lf 7449731119) (lf 12348489764) (lf 7449731119) (lf 7449731119)) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3260781) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 8043744272225569259548) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472298791052) (lf 14966997074) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 132507192107217) (lf 101160975794212) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9887580933094851559428) (lf 981874339434151964) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 963864884029063212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610133) (lf 1099000919389798492) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753864818872) (lf 115460666966066) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 5838921751) (lf 963877535526600768) (lf 5838921751) (lf 5838921751)) (node (lf 1581241) (lf 117653516222516) (lf 1581241) (lf 1581241)) (node (lf 1585337443484827680) (lf 9002956938666584981512) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 9445859000902036996286) (lf 9002947954557074407474) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 864793387331960848) (lf 270363) (lf 270363)) (node (lf 127007486173319) (lf 1004417075240370184) (lf 127007486173319) (lf 127007486173319)) (node (lf 7181262891) (lf 129752305074196) (lf 7181262891) (lf 7181262891)) (lf 3195187))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 127554691580040) (lf 7084333443002902364200) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125297862) (lf 936853737799548978) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7718199347) (lf 1044950569250865188) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 864785697394393132) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 8855301941074556616748) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553951430) (lf 666607517547266056) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 108864805060676) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416458889) (lf 117660831105108) (lf 12416458889) (lf 12416458889)) (node (lf 9224227823600260169882) (lf 9298140897932261146678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 6789149493632830849036) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 891820484265033796) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 1135026961187029008) (lf 1237135) (lf 1237135)) (node (lf 5973352517) (lf 1004400583371014164) (lf 5973352517) (lf 5973352517)) (node (lf 68726792429613) (lf 9002893894868871446548) (lf 68726792429613) (lf 68726792429613)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 89620666875920) (lf 13355786375) (lf 13355786375)) (node (lf 102815948431499) (lf 7896044225443127574568) (lf 102815948431499) (lf 102815948431499)) (node (lf 16174948559) (lf 1062972120760156228) (lf 16174948559) (lf 16174948559)) (node (lf 13724936101522781798452) (lf 111061815083046) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1204243) (lf 105557411659811) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741530132) (lf 7084387489496965791790) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138003542139091) (lf 747672310840082440) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719085) (lf 120959835799626) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550643867) (lf 981870486713761808) (lf 12550643867) (lf 12550643867)) (node (lf 138551351410844) (lf 8043744292016778559552) (lf 138551351410844) (lf 138551351410844)) (node (lf 15906676933) (lf 134149814779916) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 8707800060372300988486) (lf 3408145) (lf 3408145))) (node (node (lf 352291) (lf 8043555121041219354652) (lf 352291) (lf 352291)) (node (lf 50033081278475) (lf 122607894986788) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175177901) (lf 882796790993436708) (lf 16175177901) (lf 16175177901)) (lf 3359055))) (node (node (node (lf 2885902347) (lf 117658683621392) (lf 2885902347) (lf 2885902347)) (node (lf 15906218155) (lf 9298122875837170237480) (lf 15906218155) (lf 15906218155)) (node (lf 8929206034056095482002) (lf 1062972121162809418) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 107763548586026) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004465171) (lf 927841589735833654) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 9298140893534214635566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 7674647250169005228040) (lf 6241820701) (lf 6241820701)) (node (lf 974959) (lf 15570108504) (lf 974959) (lf 974959))) (node (node (lf 86322065875085) (lf 927836086473162768) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 1135026961187029076) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 945837291111481364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195173)) (node (node (lf 56628540153895) (lf 819740899725983772) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906611403) (lf 891817740988891178) (lf 15906611403) (lf 15906611403)) (node (lf 16175194287) (lf 13959299108) (lf 16175194287) (lf 16175194287)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 6420241649148895789096) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 14967079004) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419347153) (lf 945863679390810148) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9887652997286160605188) (lf 92369915904040) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 32439284441139) (lf 7084369473998944649260) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 76974940848136) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 129754318340146) (lf 8389615707) (lf 8389615707))) (node (node (lf 1761431) (lf 981891934036115520) (lf 1761431) (lf 1761431)) (node (lf 67623924949035) (lf 1135026961187029044) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 666609713080860684) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 882806687940509752) (lf 8658067521) (lf 8658067521))) (node (node (lf 516123) (lf 963875879145439248) (lf 516123) (lf 516123)) (node (lf 1035945575395639430) (lf 860280996711710732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 7674647256766074994708) (lf 15906726059) (lf 15906726059)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 819747494782468136) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 1044940128856637490) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 129749620555812) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 963864889196724268) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376418857106) (lf 963864884029325356) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 747672307484622856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 120959433146436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101165137297544) (lf 131948912214083) (lf 101165137297544) (lf 101165137297544)) (node (lf 12550774941) (lf 927843783457488954) (lf 12550774941) (lf 12550774941)) (node (lf 7047258181) (lf 7305676342096147333132) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 8117513256112264724548) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627507527822) (lf 756690504942682140) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973254153) (lf 936853735786283028) (lf 5973254153) (lf 5973254153)) (node (lf 13429788193594314358828) (lf 9002947938064399990804) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 95668450738192) (lf 13355901063) (lf 13355901063)) (node (lf 129205167022219) (lf 7896071247040891846696) (lf 129205167022219) (lf 129205167022219)) (node (lf 47834460741651) (lf 936857586962661446) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724936101521842143284) (lf 120957419880486) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5570453523) (lf 113260637044788) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 9297996778346138517550) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 101164197019656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050861) (lf 115462680232016) (lf 17249050861) (lf 17249050861))) (node (node (lf 12550627467) (lf 92362466721808) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 9298140903429819285568) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 882782498684698636) (lf 7986798663) (lf 7986798663)) (node (lf 3178773) (lf 990907372917162066) (lf 3178773) (lf 3178773))) (node (node (lf 1466531) (lf 7084333436405832597532) (lf 1466531) (lf 1466531)) (node (lf 15772278987) (lf 122609505796132) (lf 15772278987) (lf 15772278987)) (node (lf 16980484269) (lf 1062940778772611108) (lf 16980484269) (lf 16980484269)) (lf 3539279))) (node (node (node (lf 11476770955) (lf 131952334995472) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 783720896652492844) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 122609505861712) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577896681) (lf 120957688315946) (lf 16577896681) (lf 16577896681))) (node (node (lf 10182836931262867980292) (lf 864793393975787578) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 1080963973643681844) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 8707664918298619166728) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 129757136912476) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230797) (lf 864786790262095888) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 860264503768612872) (lf 1630403) (lf 1630403)) (node (lf 7584161833) (lf 8560036929110215540756) (lf 7584161833) (lf 7584161833)) (lf 3326245)) (node (node (lf 100617059377319) (lf 864776895999770652) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906513093) (lf 12819251250) (lf 15906513093) (lf 15906513093)) (node (lf 16040911023) (lf 15570108452) (lf 16040911023) (lf 16040911023)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p30338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77413144df8a0e137a1f3c38107cd3e0e0ef8f828873142c21c44378a1610da21ec50b08790bd61b282f485f30d9417c42fb86ca0bea237c38308dd0cde1b18336841f076c107420b83b6082a108c1db0421099e0ee82669eff020c7bf42b983be0ae215ec1df057911de1c1847688e30e0c238420983b608221cfc37f073d12fe28484be897b142425e44bb8a1212ea179c36505e50bde1b282f68583077c16042bb83be0aea15fc1df057d09a60ee826887430dfc1d0439d86fe0e721ccc37f07310e6e1bf839a88eb0e0c23a44b78a1212da25cc50909713e1e2fa8f8689cf141c27344e38a0e138a270c50709c1139628384e4a1170dfc84550878622421a830c38320c1414e0ee90529f8714247e14fef83be3fba7e9c3651fa516ee0ed85baa12b154484942978412083c2b782968ec71fdc3b181048f0b20c43c247a190621e82848d0910cb5424e2fb8622a1231f1c415508fa06e20aa846c05921120832148c717052206fa845c0610aea0e82844c0c1017a0092843c3650ce6047417b50858e4a144a841d08308fa125c2498daea107420c24584871b61420e6e0849f1e7911ce1c18472a103070c83fc14902dd41f60e2907b900a05bc3b6c7bf0ed941b60e5906ca0f30544352907788ba13421c4c03f071141d62f985f10a7141ce1b2811d05e52d665a98b5908ba2d72838c6fd0e0a1baa239c64908e53bce7628d9909123bca239c0f108e541be3948ff320be14e2836c7250a263ff47c2506b870216a429c5069834a06bc09c478b8f621e2a833c0e708e9419682f906297cb2f945f0847917c5418e02a820ea0c3141c284846ea0bf15cc2b78716855b0764156505d839a04e282dc38301ce11ca7f9c7291fe541661c184728e931fdc3a45057823a0be282ac37f0ad20e727d1c1db0ad6082a3c6c0b506ba17ac3908455200618443a2cfa30f1918d605a82888ac3158431a82df0a4207f43a2880ea0a716a4045826685330d9c14c5051852a413e2ff85fb0a713d6e0eb8073049d3d1e7ad8f47076a3cda3c3c2710f0d3d6e1e083a91eb541361f3842708353f9e2ca81d700e63f9c1278fa10e95412e38286fb0d29412608f84baa08f0d8c31d863f066d1d061bc85970e824102822c033207d410e0d281af027541060eb8079049d40fe2a283868f0f15142ca837503ae01cc019824f0f0e0e1a3e3c7f70f8d40f60d281af028140ee06e803505aa122c7e290399f82041281bc7f70ec51d963d88764a06b14ac29686b89f1315d47c4503381fa05ba818c5eb06be02d4143436f8e3a0d640e5836ea05f17ac2da860ea05b1c7c1b6502b8e42115428a4fe780e63f9a814c7950ebd409e80787270e2d4096341868b0e2d1e5641987948287050c2a585471ea5050e71285431c4d04fe09f81a70285408e078847685c70d741714f7186b23dc2810c7b3203f20fc3c6501d9ada085c6be501b8ff6406641c8766a02f073c80ac11f0281404e39085e908461844808cfa30fad403e35486a70a7140366fb8e59042e3392805c5a10c0508360ed820c9f13076c7c4437186c21cbc1858370a0130d841b850078296134a802c5eb0c21400e2f581f1051110ee28580c5087540060e58f711fff14547fec7bb1003200c4004ffb86ba0c0c7b84ff980823eac0124ff78d4a05441914ff586c61ad47f9c5f10e2d3fc628383630d6e1c5a7f7c64901e20af27f6c6390cde14e27f2c5211fca16f241ac54103d51d1e3bb88350e8d1a5e2fb86268d271a5c37e86929fd720543bc4fe9844a07a27f3c029019202627f2c8131066201a7f1c1d3006209cc0f64fe184e63f7e3048fdd8b2616e27edc59504e216e23b0c1cd02791cf63e2873d0ec204027ecc0ad02ee060c0df4fd7865a06fa3e1c5bd0f86205641788149fa3062405647879fa21e1a7eac73d105219727e9c67d02520bda7e7c07d1f9d3f4641987c08fa31f4441987749f9f01ec7e6c131025606fa7e5c549006e127c1c34fc98c36185438b4fc7891603740834fc58a960b540f64fc38cfa04a425d4fc18ef63efe40e87609f7b02747ddc7d110661d2a7dcc67f0d0a1c5a7dbc4571f6b17d43134fb38bee0a627d8c6ab09c516fe03f80ac8b7715ac11682ed00ba083a28cc5bf0a3216ea7d7c1330c5704b40df46258c4a1bfc3154fad8b2616f27d5c0e301c206fa21dc60108753ea61b382969f4f142c300843e9ef7077c7bd47838a1610ea3a2c7450f053e9637c8611107a3e8e41f881e8f9720cc3e847358e6a1f2a7d0c8330f0d3e7e2ca8f9e9023047c0df47e38e7a1f8a39bc73710213e7e40985bc8e830f643a087889f3b16f43eac7d11066204a3c0c8350f010a4e1b382928e831d043ea4f9b86fa0e227ccc0e7021d3e5e06a8f958ffe1d6641187589f27048c09380249f23049409080249f1f046c08c80249f1b1aac0ac84e29f1702d40694f8980c2083a7c3c50708ae0f7421d4f8586b20dba7c1c0e505793a0e69d82731d053e066928e0104e237827bfc1db051609827bec2731aad3dee072863f05793de60e6811d028114be0ed801b0a5e08427bbc49909023cb27bac3a707820ef468741e983a607a27b9c1db0a5a0acc1084d1f80b201740df4c9d8082043a64dc47b091a370a015c02b193600a40168d1e993700ac6538031193500ae015802f006a32727b8c1cb06d9) (ReplayFast.packedGroup 6 0xa648c4c1b705f1461e2ba8061073d46160f883011ca5460e12890b5818a42d28c0c7530f9145fe39f8788828f03dc0a3517d8fa61ce28bdc03d20de00928bcd0a10a2545de2d48782a2eb1aac8765173823a04f27ffc1cb1ffd45c63f687fc8fe71fcc3fd516f9f0a05c43b587baa2db02dc068516b8e52175434b5141829245028b4c15302aa00928b3c423076218423b7c7590edd459640f860ea2c715fc03390b2a2af17ac05a87f90ffe407c3ac88212062455c06851618ea6206a8afc6750e2d45762f78420a2b7190c38b51598bde0a1a8abc2710c1d45563dd88010a2d454e019809ca2a3169c134514f8e3e3e128a6c1c10bda451a8a5c0b501a145263009102a28f13e48a2c71d0a29450e3ff88210eb21fe480f80b50bd6401431a821f01a545063508324a27f167c131513d8ab23e6a408c509102144ee3988628a2733e14363913790521ed23e7c7cf0ffd44d6086810b004944ce1208324a2631fb4257512f8d5644b60ac90eca18b4314307512b87aa1082891c095224544a614982990bf6099a893c77f0f9144967ca8516a24702d412080d12062448680f8754a23f06dc09c511d84aa16aa88dc2fd0271446605d8422a22f13e48685115838613e488651138e6220ea888c6b709cd20ee0e7883a828f051c0b750d1838a115404a902b21a21ffc0ce875901a1443e2e885389fe7130c1c687958cd6045c25746698bae18922f6c6a102920d6c27c871d038a1fe43fd87a7203220a4192832302de05c436386c51fe601cc2ca863301b616e44098fa10f2a201c12682ad0cd217b4405510d88aa3ffa885c11d05ed43362f490cca21302dc21183b50c21441e05a91059f0a435c06842b78d62056c15b8336a20317ac880510384a23ea2880d0db21ff209c307483b862640223b6c76d107535061398d40a1fb054435283249a87350c1398e8aa1f706a40db813aa1f3015410650a3a146145287bc56b041943d60ac84e4a1e7019c06950f1829613cc877c69f09a5404e7d487a7202543b61ee84e4a1d7151c1398fe321d33fac2de50d1838a4342873c3e1011943961ee843aa1871a8442085eb0482207c80f87a721860a1a871c8250c2143861ee90df82c61adc27246138e1a12f2306c6130de2183286ec1c50a29436e0e190d98e463e1286bc75b0f7543563928f84a1a705a46ca50d1a056406c0b850cf8ba63eda7ffc7251ffe3e12866c0b70841432e05b909ca193208430850c78bd20e3421148278f7a209a862d0bb0a2d430e0ce8324a18341bc03750bf82961a7c83b50bd8a2a42ee4008824a1731f5c3aa50b78bee3ea285ac6011f51420e2f782889de7420c77950b381a642c68288610a15f05c4856c0d521571d643b450a98fc61f12853c69f09a142960db8140a1471b1c850c8290ff5427e815909d9f2a034a84dc21f1bfd1e2e3c58772a11b1d0c3fc506f80a2014c0df47718e7e1dc2832c1cf20113e5e22a8f972055415e0d1880ca0a31d74413504d8bea10f281fc0b701a540ee6f885491c0540be38e84f90a2540b62fb82948f5f1ebc4025013847e0c92800c0f10c920afa7fdc00b002e043a7f9c6c50a861b1a7f3c1db20dd0a461b382909fb301047ec4fd18702413214bc1db052d3f161b290568ac307542b04f8b86ce4142422c1db20c9210e0ed908c90831c6c817483f86b2400241ec449202520e61388fe6906f1aa47f9474180f21d0231ac35f0c6920d61ac902c9067074c81d483186ea40fa417c0351f89208e0e9883490071c947fd47f780763f423fac03b00dd079e0e981e6850f0d7c143424f83ae093a126c1d704991efe0e38f8a85cb0d7417241fd83aa07f2144c35f05110a0e1af828287b30de41ec432186b60c82142c35f050907ae0e981ea83db074c0f642af83b20aba155c1d905550db61ac836c86d70d641b5438786ea0e1a232c37b08c90e461bb839088d30dec23447bd8f7e1ef23d7c7bf0f5d1d763df875c8347200c0d1476b90061daa3eec8030fb91ec640187f48eb7200c3ad40098f6200223bfc7b10efd1d4e3d887528f331ec43cc473f8fee1cfa3a8c7f70ea11f963fb87e49043208c41047db90461f6a3e7c8230f9d1e4641187908fd320c43f4479d90621e723f6c8310fd91f3641887cc905320e441b47f390721fca3f3c8390fcd1ea641c87a88f3720e43cd480b907e202a3a1c83f0e851fc641f87f08fd720fc3f547d7907e1f5a3d3c83f0f4d1e7e41f879e903b207441447a5903a1e923e9c82f0fa51d36417874c900f20cc403473390661cca3f0c8330fc11be642086f8901f211437c480d90861be2405c83d0df114864058520901320242904807900e14823b9c80f0a411dc6406852083471dcc0d1476f8ee2068a3a1c76f034500263a180088e7f1cfc004473b8e76002239cc73900111cce39980088ecf071428a87fb10721d9c0a4816f106e1a8436287f9107e1e9c166832386b60c8a192c35b06490f6e1bc83da88cf0dec2334c9b892a326a842c1cb21090e261be83889f63141c7d8506383b6418a824c509209141ae0ee906aa0cf0e0c833502b839240aa84cc7251ee141062cb9040a04719248114fcb86ea3f2a7f1c5471fc53fde1ad8ff69f670d9c7d950978aa63e6a7c6c5011f190a561b3829485370d9c14d443f8a1610fa130c1dd04c109960ee826484c7)) (q (ReplayFast.packedGroup 6 0x31766028b9f176248fc62e849f05aa3f2c3e2881d0cb618c460a4c5f8b2a16e262ecbeb184d2fde5c881e897d70d8c1b29232977f007415c44af895e0e2c21e4b9f86c60d948d341fb83f6092c4034b958a5e07bc1194b91a48a1df25c6c27303d12e1603a84c907b52dfe7f585b88a5f2f3c5ca854116fe49c45c6852f008610041fa840b17222e140f48779102a2e7c1d68c6d19023eb435f913d19092e7e93892750a5d2e46938852f07ea10042068b8d16fe2f3c5ca854117d649546338c5f18ba18242c985b910361dfc0f48213044a482c5c8452f97d649545c2852f18112e165ca8bcf17d6084c11292788a5f2e545c68b7f179e15040f487750efa1de43e58751102a0eb42978b8d24e22dfc5e78b950a822e8460883e907fa303460e8fad0b264762297cc25174206f493883ff07e610245c68b7f179e2e542a08beb24aa0d941b3852f03b606cc5c2920b00aa00fc10981e90eea1df43e58751173e02340128bf300e648c45fb8c5f18da2efc2cb80e707b631ec1ec4bf780e62fac92a8c0924c230325cfcbeb04ee1cda5c2d27107fe2e345bf8bcf172a15041b18367170e089492c81e90efa1d449318099170a01c49354b85972a2fac92a8bf7076a2e125c6d271070a2f3c5f5927b171a2e7a93dcbeb04d61cdc5e7826d17e549e69058b86a4e330145ca8beb24aa0e9c60452618b2e107c1ec4b9f97d609ac39b8bcf173e09bc9384b8d881a0fd4930927096ff2fac5e78039004e0d941b38b7f00aa08442918f9b18092dfe5e7802d006200e45ca8beb24aa2dfc5c68b90a4a301d41ec4b95a4a230825c6cbeb24aa2e341da83ad08022e5293bcc0524eb10346124c4d813a45847d64b8d971a0ed462652738f121d44918527197d609ac39b8c05184a2fcc206826d174149be31e9058a4a30d945f583671f4608bc5c3926f17d649549288c04a4df2fac1b283670ad608440059096a4db06e40d58140a4d7167c1345251875230223c5c5970f16410239bc36306ca0d9c131925104c1160639b8580a4d3481c3a28634a4cf1f14319881d0cb5499631e905a98b31b943324c2d86c60d9462c92331859498e0398098a4c31c2c1b1871506ca0d9c13592610a5616ac108801504c149861b1836704d609bc1318bf2a4bf16a40458268a4bb165c1ec525b8e661dd40f54c7b883e32042648c7a977f32040b48bbea4b3032460852438a7a0b3492147478e8e07a292bc0bb0345490e3199242a4ab0d941b392538aea018410852518a560054108524f8a8e07b47f58faca3b301d48ec809ca49b01d4920524b80ae0e7a924c0790b2e0f6a923c075013949163e38386a487125c32d52418efa1d4404e46578ef6207432b523f86c60d940788649058148f60229096a47748bc04c52398c52101c311522786c60d9c913523786c60d9c89f5235820a423c32d511b837206ac88d52338c7e0aea918c073013948be3a68778a45b011489e522b8c7a1b8c33252298dd20d42913c07f04c1488e01a9222a44b15a41cf44658c6e037c2325223a07207aa910c1ed243f196c90ec81d0ef5486e35d921982ce0d4290bc0451f3548562ac8388a42718cc32d5211948e0c0c584520f8aa60e22906c63d20cd482e1b283672413015410452078bd6183a902c35b0d42202a3cfc1170cd60a7c17f82e3106a1e7c3d952038e4648060e39104a3ff07740ed8294a3fb1cb42c58622a2b7191c8ad4f279b523c9c16a8e14a31f0094844918ea3f73ea414c8255040614e28fcc5eb08a618428aec0bb22b946be08f813a8fdf1bf438686228fd713b434f871d038a42848a347db839202dc8d785168de302dc3f787eb0fb61fe421186f123dd47de3a381eaa3eb058c35b84e2a3471c748d150d7a1ae0db28f9c71d09da14528f8c72523dd45b60e4844b22d947be0e484510a2d0b96335811705c947b618a91e6a3d713e453851e9844237fa8f3c72f2011479670082231e05478e66f8eb1044a37ba3b4c8210ed13fe603f81dd1ff147866a982731bfd477e6a382731bdd47766fd8ef904e6353a7bec69f214503be7018f7d1e0d03ae07780eb037d476e2bf83d0a3b313cc1ed51d786c6055c0df51d582b20f8c272517784ca17e48bb51d38c02031421e51d184da2f3a873c155017e439a8cec1172339473e12090fca39b47347c250d584821a940a890d5064a47363d487b4a397167c13251c9a0420a1a8e3c1cb21a944be27e912ea38b071c8188723203e1ecc1b651c3812a34928e0c14b09e240ca8cac6a5232945964059164a37f02dc0e0844b237b451c8ddcf9501a11e8e08b866b03461e8c17142a7854e0a9439d87e308cd1dbe3b780d0a37300ec05650ada15a05aa8d8d1b102ba0ae28cfc601233d46de14981b705f546c67f791b1057546d62d382668d8f1a7c36351b3859633ba8d8c64709c546be21091ad8fb61ffa8d5c29f1fed46a614f8322a34f039415c51a5823e12f28d1c5132143428436250a38e3a428a8d0d089053113861c1838109c1467e0628298a32b090481891950649467633582e287cb0f940b084e4a2cf17a43aa875b0fae20948b35131a2621f6285cd0b901a5466e27281b10f0546663b68170a32f1dac3d651958f521e3a8c9c0410b7d464602080ac8ecf13e43b3518f84a63ea28c6c29d05ed46260ff829505261c348c4518b83fe) (ReplayFast.packedGroup 6 0x339c0648d4e9b9f0dac81086349b7736ec16482d51e2d36ee6df82cb1b3d36766ce82cb059236ea6cecd9d05aa3c4a6d2cdcf1e360b546d24dcf85960b246e74747842e1d1c03452f18a5e085c5c352efa0be347c10752ed836a06cc975d15b057d4ba614f82d6a21317a405b87bb0f721d6c3ee88212212034a973c5f90a7146ee05a8455237640aa41fc725107d4b9605b844d0bd2108a95bcbc90b26107495b85b8990300e464052e380fe099a970c6ff0e0e1baa96fc7270d1940e63979038a5bb17a493852a188fe125c24a8c5b24b2314a908c14b18e5324626090790fe6144263fc1c502dd31ce0e2817097fb20143de909897db00d416a92a0975b31e49488bfc942f0b541668bd290272fb40d681b50af22eb492c921125ba2eac64492a301ea204c96f81950af24a8c64881690a12141c2858c7f07d2285c6394c7f875a31fa96fc7130e02142c2bc83f108120ff46398c930c4231fc20f860916cd4b761d88beca5a31b941ab521197da0ec45d68bed071610049684465894e11927f0c18d00fe09d48c84c9785922f8a645c309027931d690b8bb297e32d9c22589b295fb484457e4b85899231d45c2481390262eb660383a717d92e6692c8be090272e64293855920c2204c5f4848b17c1204e5f68b990a4e41842ac8c8b0aae102c1f883fd1026122c5d64b9987122e625d6cc79175a32641398bf0902715045d48c7118fa323420f88131fc12e665f685090a0e4b741da8b9908fe2e6a645d2df192e122c64552df893a121464752dda56a11c2845c491090a3222605c1bb035a04ea5f6c5090a16302c8458beca5b7039408752d980163e6a96bc1ed01ff1df481b80fea5ab037423f8104a43b48740f54c45806a04125f7c5090a1631148458beea5a701fc1324c9d831a3272968cc7f075a3192967cb6509ea2daa966c5070a1602041f34f9783923e5a965c18d06ad31de15e833696fb31dc2648c8c943b2df450e52c98d7e19523c3c31b0f0d4b1e1d38c0696fb13bc5be4bf5a5222fd2962c071257601d40398bf8a3030e1c8c0809ca5870ff46304bf18a76321c5f88fdf083e204e40987cb17914b0694c8bdaa57f059c35d85049fd315047f452bd8a8207a2947c1910a0e4a3a95dc59f04cd1b8e31f86e2a5731f240b3875301394ade3028458a53b1424283929ca56b003c7cd5125889602dc0e4912501a51cee1bc8b0301be1cea951d2a325671c04387868ca563495462952af899a132c82b4bf18a12142c5f8908b18d54ab602292ab8aae3e6a951cc23176648b495152a98902301a953c59f0bc12c0e2648b02a54b18fc07282bea547301c1de8c1a985718fc61552a18c624a0c7e34a178992282c1c68a168e771f8c39d529f8e721f4c5e44fbd9f7a0f6a94ec47120c24a6e00785271f354a66284850b24554a5e7ea87c4a52b11245ba4a158a0e28542778b76a5270c6c1a852918a0e142c04585a907cd4a3e3738504a51b18fc15f473d805e03741bd84890e7a4112945c01501594a26284850720454a1e193834c97ef00e45fb5285820a4a0e847865ca20b112c0e480b722094a0605d9158a4ff101c375527d838a49ac28a527b9ffe2d3a93cc5d30c45472605d85ef239149d6864836ca4e31c8422a902b24d742ec308474d8e9a1ce2930c7231ee1432686487b8a4b7072c392869f09da20d489b86c4a4ab14242839254a4b318f4830525581ce11c2811c3832045491616a81eaa457015c1cd46c98e3a1b228ecca1522df13b450851398e3e1a7c89c5039839e0c5c804502983b608d27cec72d0d293d6e18682f8855f036c31982cd020a40a41574ca784e620ba642cc8505960b346534c85995a0b546614c758a3e119a3a7cfbf0e9d317635584de988314b41074c3f84ca14ac1064c3380ea0262615c327057d2f2603a8bc78b260f625e2c59504e23d6a5dec2e7041d2ee617382bc976b40e47f14b9180ea164c7ce83d8964b1df43e38247807215341c341fb827608c409e41f98e4a14520fbcc05179e30b40fc8ba083eb07540fa81f70ee107e60fc8bb10936127c0fd4245838645ba0fdcc27190a30720fcc1f917e609d491341f997fe07e45d881fb048a07e4613424581b6153401c83750a5e07541b183670c662e4441781eb04d62c940fa81f703e22b6412282470ee107ee16582c9179107e62a6803906c60d845de81f9176a0e1c3e4877f177209ac137834f0dca2f1a0fcc0790a5e0d9c6158bc50592036c0fd8b2515a6153401c837503aa07c40fc925a964b0d8c1b28367164a2b541208aa2978b0d8c1b08c5d18812ef65e2854d007230cc5de82c9187e31d41378c80987f0d8c1b08c5c978b2f141fd8c2483f7153401c837504d607ea5e2c54d007209bc6158bb517222ee2581c0df16052ee62a680390a5e07b40f482c304322ee43448bc4985709bc2a6803906ea30ac16481fb83da07ec3ba4c2b8a9a00e429783870f921dfc0f681e9059e08646158689187d32161b1836103261b9c1a84b038c6e119a371c6e30553155433241fb8a5e07541b1836506ce2bf45818ad3055207ea183c2db060d32065c881ec8b7b16542de47998aaa48aa3b9c7990ee531b61668c6c98f7041c7df87c5070d31b62a4803718da1f241c34c6d81b61d940824c6781ce327262ec6e504f60d3a616cbcf053a31742a6854b1859))) (q (q (ReplayFast.packedGroup 6 0x3ada7bacec91d7a0e9c77b4f479e8e3dd49decceb077e3b029ddd3bb1bfd3dd61e48f7519c14eee740826f1e054ee673b826f1be139e66f9826f1cf10eb69dc83ad1d820e8c76653b99d723b1c1d38ee4a76f1c84935538f838a4e3a864c7232192436a9dac7150e264ece075847098ff052c2778c7ea7631c8c1b653af8e46183a1d6c3ad07723ada85dd0bb0c19431639090c4a75b072c9d5c7250a2e3ff48e353a9904e436265ec26d1979450634f814b09e613423d7d1470f5e45028e0c06d0479465e7fb919723814e9e3ce92e8811b06bc0db808d1f1d4e9638a87130b4609a46888083037d4e8e0cd8322a743110c4c441fd809e07f29cfc4ed14054e760e58516a737176c29c539990521b029cbc23d046a01ac1084f959f2a14529cad0ab01994e4e0788474a7231c7497e538f829231ca688c0871a211f3e3e783d0a71b15b41d04f558c7e0af2688c5a304d1343e6878d111e720ea47aa538b8ada0e629c4ca0709de2d7a3cdc79b0f694d3e9ab934ea70f09f419f8268a70b077413e53758e2a1c1c38986ff26e94e0e19b83509fa33f4420c538180fa01ec0df536f808602b29a0c7150e260a3414793409faf1c54389936f268e3f5a9bfc00b001a031a4b1c44312c50ca6076832905714df602d839ca6f7168c1325379853e46729bbc087037d4dd682f8210a6e706c419b537183ba077c48d933911fd4dbe2d18262a36f07740ed81df236d4db60f882e4a6d71f743dd532d8ada4cb29b3c443071a4d9c28b53698aca16329b3d1ad223125de22889769b9302ec2218dc8a6cb076c11953638392112c28b4bfd89ea2ff29b0c52d0a66180a9aec5030ba64b827f3c7150e0e1c4c38690751fce07740ef935c824b0bdc17a812504194d769ae82fa8edb13ec3b6535f829240ca9aec1af066d4d6e2cc85e0a5cf168c9694dc58bfa4b9a6dacdc508f636d29acc6610dd512de17f9322824f12ec25b812707394d5e1c1837f096d4d560ef83830c9214e29a9c4c31b914d4637f870d023e1a3431e84ba9c1b0b34706530785924c1a9a7cf9309794d360ac8194a697031c0df5349838a2542250c65301fa12824bbc44312ed31ce6398510a0f7110c26281c509ee41ea9a3c08304c9372608b8dc88edb1b143b6816e86431a841904dc9871a19ac6e445018a0243d23a6c74d01394d161938262a6671d6c3d6507ba0f614428bcc12905f51b268bc86c8a0fb045c2564e4ba0fa14526d2c4551b493846185868e9b4b11244bb4d9d9b4a36747088e4a9b7736ec7198d75059a382a639d01b18e51f463e89332a687015c21c4e11859a0b5470851318e3a13d42894dc9a262108a6d8cdb11b720e9c6e444df89ca137c0ae9058a6631c8428b4d9d9b4a35ea6b9cd9d1ae53d1e7a39330a68344a40df51f7a3ee01a2997c44326453cee01c83869a273cec689460b8e42182c28b526382c6056c23a4747808e1d1a917c12905f13d5e01c81ea962b263c2238b149e773cec1d48f569f2b3e54066519981da4cba65ec03124c648bc0f44cbb99760b2467f4c858296466436347d1990a32f41648d0082eb1f441ed417382e6065c0ba533f85aa127c64047678e3a1d9a99ec39d01820a4a98cd33700c24c62717c9690892258a704c05d041d35ce7178d73059a3822994c07d265116fe971833b0b7d4cee27e86eaa673058c19b533780c20832664c05d19914cd637f883aa667321466853319a323dd46855129836244a4149532f86520afa945c00b2515374e1668dd2a65305f40564cc985da083a663d329265e331c1d28cc8a65f0ecc1df8e1ca647072c991532d885601841ce532b8f6e1e841725329999638841d48e28a64b4c9451447cf8f9e145a894c32d010e44a2993c32d04cd4c961c68a2c97fb2ff484253238e4a45568aa9098a6430074056409f81d611da04dc1ff1eb5000604f800101354c7e02b9054957b112c55e460b8ffe2084305473b80ea1cea98ec0e905794c6e02b839ca633180481053178856408298ac00701394c4e00a8264a6230a3413152f382a603ca3a3c02d0e8d442622991088e77076439d4bb580622ed23c5c3790f15463e8ff918ea3f7413c8fd5167888a459a7e8c5a11fa1373e0e38dce992313ac64852c98a864b227bec4ed1ef91bc622386f08fb7112c3ed52698bd649a28f0d1e11e0544063919100a20f071c8834845a4162112976c56525e5484607692eca37707248dd4c818a9a3202653c4ef24212e360188b8c83a7074c653530f80660e1a7d6c5451f593f7e29d8fdea4af0d7c92b50c7888a431a886c1c9221942fe27890bea0070d7c801424d84e20932986c7312011081609282049fd300b47f44f5b823a3d6a8eac4ff23a9453e0e1914ea28f07148a3517589fa45d2896c4ff225941161ba9044905f074c4174f8d8a0e3e32985c34f06ae055c19b53098022004c83a53078a9a126c6404bed89162fb2126c0730b2a0932982d12904c14c0e7d5810ea6030f8405f8438a5ff15942b38716860f08541618306a5fb14548d68422a5f7056427149a988a2110c4d452f98e1a1c1c32590749e6f017c1cd4d0f9a1e0eec1d78f369a1f343c1d18d0aa5ef06bc0d38194a5eb16841f352f38b32153c29c49ab88a2113c22189aaa3d313fc23a50218ada0e7278dc05b037d081610282f89e2f089c8f44f139dc2) (ReplayFast.packedGroup 6 0x3d242448f609b6b36d424a847f1e81527e18181f11ca51dc60ea8770a93b14242858160a43b152c90e93da8d931c74364549b81ba122c233c63108cd4e9e9d387aaa34713e40e291a2a93350f47fe93b08bff0d9c2ff8716873341d431441618ad20e620aec16102b951ce01d9472a92f047ca4ac1cd0275524e0e68194a26f44dc7c2549186a2523e1ee9110a91b1044a3d8416a91715a492554898ab23e6c0088538a90f18f48245485a8ae18f431c81b9097505760ae8024a90719c409354818dfe17d49b482310d2144460b19110a8ff1abc3598538a8fb17d43c146758ace19d429c547b80863e6aa3cc27f24a551de39686710d1951d624f82d500050aae31982cb055551ce0408024a8e301ec0408782a8df00fc118806e8e67039c012424f8ce2412203bcfa100ee093c0a68732855b18dc156546d89023202a35c59307b551a63908514a8cf19843318dc4a21f0d9433987168b8b1714887546380c2519a6b3c5870b0614e268fcd1f0421358ea3182d50596366a6afcd5f1ac60e9c6b354678aea0e72a32c679097946d619791b4a8c735c41668e06a8c3456c15d545f874a338a910c54b2441517600a80bd041e3eca320c6450c821c5aa2dc6750e2e191425f54598ad6083a8cbc29f232d515e31d86390e2d05c60e0809502e151563568336888f071c22390f2a8a71cb434b54518e3a13d432986a12142143a841c0bb2105513e2f781f10c69455639181cb089e4552a26c66f0cda14e2a25c4530e461efc82891f8a73717249cd54498bd2113430750d7838e435a798cf291e62121c78f50b3838e02dc39185e9089a42caa23c3111f89435e86b80d2a88b0c6411a54438ce6026aa20c2a105c550f6390943ca87f1c9c375543d8392115428b543b8cc24b7aa1cc671097950de2f580b522c550d60219096a86714ac2998475002e0e72a18d3bd19ce3bdc1e08ebca7e73bec780848d1d894ef69de83c9077a3382730d3f31cc2088c10e8dd08b3b16741f3538b87324e2ca17c5710e2d50b68218194a857105c9558412a8533e3435592650dd5509e8c382990c024e2aa12c10d02160d9c84481bf02aa44d2a11d1ff004a422402a8298962b076c14d4989802200640374445962a114c2228988a843071c71c541f87020df420c541d838e3e12a0dc1c70e4644247c25419823a04e29f2c63d08dd4f7e2f5880a9bc7378c9f293dea82f071c86b80cca6fb14b49be4de79bce3afc780849f1b25505624d8ebaa82701bc0288057087950462269202a7e73ac49f98deea81f0e7c02d8782a81b015c037540b9d7e3bb42448d92990b070404a8c84a813166c2f053a38f6e1ecc3d087a727460b8aa03c7070df6188aa02c7070df6189aa01c5870b06403aa00c11d05f54ffe940915d0fba1e4a409c813184543fe39190ff1ee104262c581038e5a18a2001c1090006040a9fec5690b194fee2cd9024a4fb1c8493e50d3a1a6354a7c0c37f1f014fe61468e3ea7ef1c8438e8b60a7eb13dc2758a02a78715fc30653b79aa609b47404bed8a962fb286ac1cb21a94cde2d693c2a23317bc88c53118b464c425c6c547171914063558500a45f19f491751d58aea4cda1bdc6b323a90a9e1bd82a68ec703743b1516388a6458a98cceb11d460e9c7524f2fa76e4cc2730ce61042a37fa734c56f2631385e7978e17043239a29e5c61527954fce10c8e52a7e34fc4111821d1bb54fc671e82151cdd3e062b685389d073e046a18e8304da35529f7c2191cc54fb62b285530b19378e9ef8493092a366269ecaa303e22a1a694cd2904e609c46f14d299a7a09bc69453eb80ae408292ec12f037d42f66fd8ef704323972745c9ff09de2d4271fc05527d137a66a982191a69379e6f38d990932361a6f3c49d09363b126b4cdf71dca086472c4d2f9a5e35a240dc81b0a3137762b7820a9a831c8485e860e9a5b37749d84d199a3209bc6a04d199a5a09c46f34cd79a32335c10c8cca9a873e041378e82976b036c5da4d2f9a8637a41388d2e9ad33a2c6b4826d1c7d39ae2b6842b0c0538e66ee90d89c374c8c5134ddd904e4eba6eac07924b9370e23f84911ec9341624b848f08fa370a3b8c04f0ee1336623d8e3899a708846694cd588161baa667c54b1e0d32fe6ea8cd5199e32fc10e8cc499ab3354111821519b1335666a8d049bab3754113821b044237726eace6b1baa087c70d4e6b844a085c73553e98ade083266ac21919a940ee81d854b0a9a3b1232ec6330cb94f9e1378d809cfb39f41378ef8a7cb3bec24f8d90a7bf3b1475e84971b0d426e84d8ceb27be330284dd3e5213637429f2c225042e39829f1cceb044633029f0c7c10f960f6a9efc2250432334a9eec81d27b718c432e53d999da33041378cda9a1f4f4c68753d799ce397410b8dfaa7ab3b2475e83a919cd4f4e9e883c5076e33829e8cce5077e3ae29e2d3c51dc14f3e773826f1cf54f360e28c72a79715949e4c54f0b190eee1dd8ce51dca0f0475c43bb87760ee41e38ce0877733ac1dd8ec0a78f339c6fd82251ded350e1378d42a78b339c1dd8ebc9edb3e3c0a04d1788f6124c68b4f679ece3d247a9847d1e813d9e7b6847b09263d9a7b6cf6d090e3d82874c27321d14e4e3249392a78715140a153c19d463a941d48cdea77f37dc1398d4a9eeb3dd49df8ecd074a3b029dfc3b1077a)) (q (ReplayFast.packedGroup 6 0x249443786c7119a033427491bb08be24a401084fd123d008643786c70012249485181c9119a17ac2748d4100421c84815915708be49c429d8b910ff2407c31a855d206216543f8892910a20dcc2818fe511221a8c80340d986862402066c86f2146072436388cd001224942f5941f0b5a546c862402190de428c0e48009124a1c8436388cd0bd602d4274902b24e24bf43ff8759076a034a004c6c7119a21bc05a845f12520d7c1be837f07020e0c394908d0ba6244c46e84e90a0613f4448891f0382052c8518009082a115c487951d0ff21f5c3a1842302220e3448b8509097e1c1438688f4801321bc22f89290026008446e85031226174c302808f080a02b4855826b121e117c49490a309fa247c281889102960704274908d0d8e233405a835f10a20dcc1be837f2a3a1fe43fd87ff0fae1d0c80c8759084610840b680cd071e0f5c06c80fb00c6002440d8d1291bb244c22f89290ba621bc1be838118ba507c208891f011e110422b81c909d6243c46e951b1122052c63948dd811e21bc22f89290d8e233405588b906864484120890088bf42fc22f90a111ba244a865c4572155117e22f889109d213b4a9050bf90de428e220845508962494855890ea1431c74851886f0392428428a50ab86fe0e04a8348dd8ca62372851c38107061a84a89508d8d8e23341bf83810bc617ac2f789252a0a243a22fc1c50e3a0e041c1891308be444448081490d421db446e445f92260e0c48f845f0fe713e40e2871d098242fc3f985129c8f02b4741487d839e47b2177c2ef041d21668558ca68e571cac83244e190b2138443e46c7a0721b1a707ce471c1e0b1c70c4c5d87020e0c62e45eda28e1d9c2f64f959ce635141368dec8d8f1b1c2fb951491eb443c33888f5122e130408b908d0a21229e11f87ae8d8f5454437950f121e02dc1be83810392112c86586c70832023ca8888b90156224485189290e3a13e44538f94a147546c1c08383214613bca8b5511aa2a0e041be90cb10de543c487844b0d8e546c20c808f0042004c13580ad09c2247c48984eb2147112c0e495190a211b1e0e485ad0bae174c45c89290e3a54443fd882921462244270891f09da1b1a851c4f9214554468a391f32a215486270891ea197543c487886f2a2a112c0e484e9219616b42eb85d3117224a438e85150ff620a4851889109fe1b1c48f50a383921c7428a87fb20320e041c18171190a428c0a2891f2a3f1a6427350cbaa2a21bc86588a780ce47f445350cb90de0724a87890f0896432ca8ec4e90a22546e2628912aa331ffc3ac916c8edb03f4329876caa2f317448f5515924a543c487886f0706431c22fc24f122d045608a845f09594d5e3389356aa1f1804a87551392021a7c888891eaa23247c27088909fe70e347f984c30de1543e1bf8381018a10faa86cf5f1e8a121c7b5550b84824482a84c72523e23ff67fe941caa0f17d421b44e182b21382a82c457086d44868b6912125013e9e0628fa6aa074a3480080ed1f615406291852d0b063582a7fc31122e553f67c4919ea9f713fc0ca51d7839a475a398c1cf0e620c24804534d839a4d328f4d1e903291b761279001210d1b4636e86d10e2d53e63208474a9ef497c20c54f58ae219f492554f3861241ca79ccfcd032936f679c8f5d093e36f2a78c1c509de392a851c4f9038a428aa77c08907cd53b62b88671249553ae2d3832f04d136de2fa93ea9ac7358c6db54e98b32166c38b534ba7024d2a6e6c63d0cc935e66e68d790596368aa73c5dd0b9614e2a72c6fb0c95538e3938694a9c314142094abd957a25eaa6fc44b14d153760788fc2a9b7388471a84891af153662608bfc8247048ca5854d78c7a11d2a6ac70d0dfe1a52a69c6610cc614e2a68c4550ecd533e0e694250279533678e847d1e49532e0a5869f2955532633982faa98b167ca6254c78dfa1c34314476388fe1d8aa62d2bb04c6020c14c54c39fde3a529c6c5f5271952c633884baa35b052ca5850c7816e130c86391ad287953062e98626a97f0714277851484f3167c13c92e2a3b7113c99887fd0f9a113c8ed54bd823a38228bcc67d22f152ee75082c91b3136de6db8e26a4e749cc5e254b98d6a0cdaa5bc587289952d61078fa300b23ea2a59c5590cc9511e3399446a963071427794690fe61342a24c5250a66199291ac499261d48a60c8922889ab1354906512b8f761f7422685e9016e44ac05b844d0f761ee43ad882101a2512404785ad082d457e284915e8583456c1604733889a38e20ccc63101ba48d206ac03d0e65033e067819901a952be248848f1b3152b628984a30fcf1f9c3fd42458e3e052c2798244a82302dca0850b9816e42e497254ab8a2a1fcc26954a98bea115c31443e387c6137aa53c2cd1c0552965d78a1717d14dde291852d0cc942ee22a90bb20550986130808326ed528e10a821719bd334e6698e52a4d717ac390943d08aa49aa891c721287a11548ab42ad8382448a06fc0df055952863868e3f05f13dbe2c586249e5316142c485389e23104c2ce841a9b6f358c78882c91b6d3c7e2a2853f0a923dba6d6cf1f1e5212246d64b1583ba2c527b0c2731b693a1e2c5872d061e1a52712c67305ed358683a86229a5334a47438e2504da35827a4c54716fe2e327a0c277246d372e01e930302f63f326dacdb51b96) (ReplayFast.packedGroup 6 0x32a858c1dd213b174c741505785ba235412088b0a05b084c00c81db03ba00446f08e4f042e01bc66d4e4782a2465270bc1df03b60444a644e1591fe052444747458bd61c8481887451251250e27c84ed112d250634c869f0d424dc2497c2e10345092e191824b0649245601992309117222c2b0c1df03b653ca125c24b0ac123de047909c919f4fc470b48c7823e50e2454c29f1bd921de39085e9216245b242fc26b003e07740088e46907712a443b431f81564e1216ec85f118e0b74865845885bb217c16e88cf125e112c865887e85bb385442f82dd03b607748ff902d10b61c342f186ff10fe46dc41d81dd10d6072c18f885d1cf637dc1378e38863f21ac432831f1106218c17f883f084713d443a431f8696218c42b82ff107e0b7e27b887485bb385442f81df03b607748ff82930e1a1c1c0d891b7066e0b7445188a1113e0a7c74a42dd90be0b748ff870d236e1bfc16f883b11e10b7e42f82dd063e385416f831903ba076c14981b7118e08cc814931f1fe650e448a431fa66a47fa16fd1ff0dfe231c486883b11510b760e48e1510be231c0ed81dd0e4a0c7c2118939238e0b7c8ff82930e1a178c05791b705ba23da211c92f219622b405b81c9118e076c0ee91ff05261c342f18707036206dc8db88fd08460bf41199029263e50e47f9894088471c941ac9099107e1eec27487dd084610841c583d5097a13944a089430cd6045c957431f90be0c7c0ef81db03ba47fc81682930e0e4dcc484492f918e076c0ee902d12610c7e39281c9118e3ffc8e382df1206344c49784ef09da224c1a1893285bf13a489542dd86ba077c0ed81dd0e46071c74a8e7b1cb20c7418f82dd05be415a865c1db03ba40b270ac85f03b607748168e14a14751541a64e1590be231c70a88cf10fe112c4984e158a5214c410981db0b1a35a2705c0b721ad233e42f88c708aa233a58ace0b1c2a0b146ba4939a21a3ffc467c44910e1232e27c8ffe9193232444b84eb1129232627784f7127121e62bf887890e7071c39188728e67071c39948c7818a180458a485fa14640e446588c711920dac3dd88012072232c46791f110bd233e26288cea17f352c1368df6a15717a422493aea14740e40e588caa14311447ff509d8b5a4e12464d0391196076c17f94471191423604793849a27058c689507d8a5214dc3325063898a4552803c157069d40162b5822f20c5376e10f82251bb5187e30b861f28ad3d5e2fb94a09e5b37ec23f8df89b7b153429f8dfe905f3644a578d9281ff0b54417803501fd31ce38686ff0d19218676f8ee91b1a20cc6fb45778cde15da052c009062e030c05f81bd036e06c4285872d0bea3cb47ab852d0a4e14dc336864128ae456c325900f226a093c07986b1004a02946de8c7308620fc4779900510c2358a802c451131536f600483171e5a3d5c29685370a1606f439685f528ae19048ad866d0c96149c80780c3017e44d435881b7036203cc01280a509d2093c17e845718e60fc46dd883f161213146de40a5835206c40ca80a5069d3f9601f806e9eaf00247ab85f50e5a0c6406184570c52160c2c3839f18e60f7c6b3801113123e6c6874f579e5a17d43968319037a06dc0d4850b0ce2093ca1c8717086210b47ab80110a5226248d790671f36135c0c684129eaf00240db9439085a093c2fa8f2d0632030c05f81a9036244d48d79413001e00ec8f44f2d88ae3cb27a1c0090d621ad46b34f2d8bea1cb4a608f2c9e7f228c03388669e5b17d4396831706ae175c3134e878ac61dc273ec8af00ce220a6e4c2cb244136be249847d1e7d35ce247848d08f23d0a6a1c5f50205344e0ef81dd0d6e0cda639c5f50186115c487c39f086d220600481b7017e030c0a080d5027921e6391927490e744249d84861874635ca18ac3150b1608d2363c72d212511762f78dc8870709d48da40cd845e1632009c66b08b9002600486c7002500261c180090d8e03340e5890f2755033600486c71a26033483643839a2631cc39380090d8e0e0c440824f0b16432c2e981cb0e4a21e4439890121262182689c009038e1b1c22893aa99a710fc22c4c73889e002436393ac98bb13dc9af4bf78e5a162c3474b7f816e112c84e9362929302541208d3a926f528c66949358ce60be222ec45d20f924a622a860e924b39d46f7826f1d65247e0e49122921f243c2278948922f39d46f7826d1a8d244e0e4909c921f110422190ab126924062f7936691eb15fc227900491bb4e643fd48cd86024db245cc47f1e7d1cce2f48732912311e46d7486f841e0a62428d4cd092611ec796481b835e04f2363c4c30d8d205e1c691188f2f09f419c82688f031c8c30846c7a6ae131449b46a38d3e1c7c362455d9cfa37ea1b9c1b50e2d037e2a68f5681b30b6c06f87970f02036200dd3dd102d004e1b9801b002601ba270c17303824e5225fc54d17ed117e1828c80801340e4004438fa0720d421c0c31105790dfe016854716fe07a21bec6731d0d0dce1be837f27a907f6373866482db15340f440fb8e0a1bec34840d98ac607f203cc0790b2e4f82066c4e909f213b427040218b5a350a004c45f1252033462e891f0042023c3638009124a233443780b50392428c8dd80d109de1d54448901f015640c445c824101b10336010808f0012249443786c7119a13a48dd40218012)))) (q (q (q (ReplayFast.packedGroup 6 0x65c0a782dd10ae21c442e81c50292090494087930f1e20043d491330dda0b7c28a4197803e053c00880ad0e72065c16e81dd1126252445d419786360d341aa801f002202b416e90b1032e1e4c8419113113a07c42b0419783921d6c81f8067222622720a7c73905ba0c7c1a2833b0692053c44188c5121624cc12081c925021e4c3ad903f222639f20a7c31f06760d1439c819706760d1416e81df03b6053c46a88b50336241c8bc88ef062a228c0f881e11ba1066e19d8345029e240c38e82dd03921e2a0a7c71d03920b7405a80190a621a8437c88bb11be09041ce88c7125a130c28b94510ffa1fe43ff87ed203e1e9c3ac828705060c9419080d101a61bdc0cd8151029e00a402382a709591be6350871d05ba0d7c0ef81db0bde1be43c9880d250209043c888bf22f222cca27831511391e4633585618ac222ca37cc2dd0e3a0724400875b0fba4d8ca39903e832f0b741af81df03b621c442e886710c617bc38e86a104824a043c9878f0f2220043ee87a90df244641909133053e065c432851722f220ea18fc73905ba0c7c438886b238e3ffc3dd87dd22ba0f544958423110524ae16e834306961404433885d21aa21ea18fc31f12560b740ee8725220e023c49889330696427445d4931a8fe0b72495c2dd121a249c1a1834b11fe22dc12093ff25020f543c785010f52473c48d431f85ba0c7c9d691c71ffe1eec27a875b0fba1efca39892a863f072416e890d063e23fc19f8d13116e246c8f98f7d0ff21ffc80f8759250209c48b6431f86361aec1a785d7063d1ce639c889905ba24c48e489470e3a519c49183450676230c48488e90d420904940878f10524cd449e5467926247244a38fff09ea24f28e4c2dd06920d0c1a589231212230c8e3824123911ce616e887f12621ce44a39467124651fe9d691c70f761d6c3ee87bf28e70ecc88c546785ba0d1c19e88c312120254a854739a37e13e404a8fff1186248c19c88e90ece2422317c7390fa649220ebc2dd0bde22240e088ed06be0d5c1a888d904d60c6c689871f229e23943dd87b30f6a1a7c27991390f621f7480f880b10521b142a190f122324a042af862f03ad51369d38236a85308dc44e53a783b651144c450c3a186219a723c2dd10d6246c72388fe98b3155462c50dd8aa21992809c2a90d1a359c78dc54f0bc1321602f8f1a94ef13cc6424a678e42437251ec4f709ea270451e8a7694af45ec0ca4a53811616a41324a3d92ce28f45338a5314e60d2452f844b1ffe13ac5354a3d94a629cc1a4834b147a0d0c52b4a3d92ce297c3928a2d21aa1a940a8941d147a1ecc30080c52025294e4b386ab0692297c392850314a650743dd875b269a023c8b6912d14cd294e1a48a5f14d61c9c0e58a5309d213ac53986ab285244b42d685d314ce29d42f484491c71294e1a48a5f03961c943938a4914d64e9c2628513100a1ef484c82fd05fe294c3398690a74f29241a48a5f274e0bfc529908706864a929d3d2651f1a29cc524834914be193407a90990f6e1e7416b829d0686421c52b8a53274e46aaa20c0c3004913f628384fd1f7241c438b543ba77a4eb2a17c0571fc950960a581c52955427e22a81c9213d20662c38f43275605923f2c7e51031508e311941f8e1a1bfc347540389824eb29fbc56b03b615443428fb928ae169c29c40cd8ad603322b6c56d285d002600494cea7e30024a6953e18012539a9cdc00927354f760049500a34300248d053cf801252da06ac00901a93ca60048f28a7630024a4453af801251ca9d5c00928fd19d600486749ac300246b0415d801205721ccc00907314e760049422a2d300248b453998012500a9cac00928994dce0049424a6db0024a334d678012359a2e2c0090b893db60048f6c811b00240464dc5801237127f3c0091fcd4be600492f8a5db0024976518f8012463a8fdc00923f544d600491349ff300247fc504f8012413a8bdc00922f5210e0048842a0eb002483a4f8b80123e2a813c009204d3fb60048feca01f00248074f9180123e427c7c0091f1d3e4e0048f92804b00240124539801214e228cc6bf0a314d9ea538dec91f3076c84d8e6105ba41f43738135217a4d9c6fe8dd11ada07c4248831111f14d9e0ed8e61213642f409a907d0dce4dcc9b381df04323a749b68efca6e7077c0ed8e511ba2397c6be936d8592124447053679ada08646ca535786820d2c4465341806a37263198dc89ba7077c0ed82d51ba54cd632984f50d894bc627688e49abb1c1c3144d379a6e08646ae437383660dca957c1df03b6532262ec1c518b936be2478daea4eb17ac3c052358a1252128f8c1cb2931044e0899440888f02dc2234901a682240222ec4c308b905b601c816ca36f1c949ce5195a5e22f3a8aac549246944ae0e393b0a24719b4a1d50898e4a4fda1c1c07f07053f5e004827f05ba4222153c1d9054d392e0e28e4a9203168c7eb478b898624022dfc2750b7d075e0eb878a8f470d743d14dc3892e370a884c9371ba237bc10d8cc0a1df0774867d3cf1bed42fe85f8e7aa1970b2474d502d89da43ba79fc1db288d032e1a58343205a415c1a482dd019622dc42e81c7060a0dac3dd875b1e7e019c3df4f3f86961ca422590cf1175032e1a582dd04260d241a1902d20ae090447f8867038e0c1405a836b0f761d6c858808f1e7e) (ReplayFast.packedGroup 6 0x344c1709385049213dc44342e18db61b3c37286e70042142c29b808f03ee0f7420884df0ce21c5c21588c685bf077c6c990cb1bf90ab611b868904650a0e372810905060ab41a1834b0692008416e85eb0e4244bc16f941d275a1eec3dc875b10421efc1e4824a85bf391c45b42ad86960d240ee886b10ba24ac87783ef1d050a9e6e38c9b1b650a0e43f893d098a4eb44918347067a0d244618909113213dc04a938e81a30724068424b8e421842124c2dd127a21d44828895055a22f20ebc0b5213d0426220802103ae09242fa81088493113c228887e83af077c0ed81d7043e23e4344867f05ea091447e845510c9091616e81db2309087e456845510b5075e220802103b600442fa872d0c521a24a09910908a2216a0cbc1db126e0c146f7414f998203e68d98cdc809739446e882cb1cc90086010845100950136279824511ee44e2025c021088621c2010c2dd0096008403b814f009901de0e480b50e4217ac3ef87d70eba1fe440f80d3287a0f24308404d8096013401080f903920b7439085eb219a4b9403b821f032e350486284cb099a075a0cbc2dd016a065c84f819b876a4b720cbc2dd0492072427784cb099a066c8b681970eb21ffc998419b86f2072416e80b50e4217ac1af819b24d64cc45bf853b0ff2450c0148049203e1e9c405927304960a220cdc38b0e420b742f5835f03be076c1d886111f4a209440f86670952495c80f811103360a22124c3d7039202d439085eb206244843c9901f10021d6c40f94bf01a6481c30880290a76313210fc0210392012c390860505ba077448f91570a2a132c2668197011e075c22c8d1883af0e2c16e85eb06be077c0ed92690c1e459441286670952495c088819b85c20bec25e88fa832f0b7405a872122ce45b203bc0210096013407c92e5219a0b7439085eb00ee1e4c4129031240e184429d816b0762247a0b5c5bd0faa492207cc2dd126624341a38349067a22ec44982ad120501de0e482dd016a1d6c0688077126624341a38349117602544494077839202d43ad80d3100250f41d992e48043013416e8871110600844358349068e0cf442b885d10ce218c12092810f261dac62e887480430134441887105ba012c2f58939238e072c71c87bb0f661ee43ee901f10424574940927507aa14ec4958857004213bc433924904821f2c7cf404d809601dc02684231271013616e886b01f2215c8a387ff1042210442e804d10c61d9c433407780961c8416e85eb016a07240b580770c1e4314412875b0fba034c81c82dd28e6243203bc0770b6a16b416e84f92376023c05a909f00c617ac938857903921c848a3914303b64e14a1440778b6a0b742f580b50e42065c0cd90e305ba02d42f581c903361e4c14490310b5e16cc2da872103b615e40eb87df0eba034c0688063043e011c03b82371091075e97283b525ca072439083b116fd01de3d682dd06be0744014821f24e648c4350874b101a01dc125419b8b5e16d40e488010eb61f748f980d301a200a486680751f79065e449890d068a22ea0b9c1c9016a1eec400875b287a0f24069416b85ba012c0a7d3ad238e1eec3dc875b10421efc1e4927481f30b741a2833b21862172027c2dd016a17ac02740f79b32360c1658d6c809f508447b92028043059c16e801f03ba00444418341067a02b442e886b00424402025c14f009603e40b5826b05ba02d40e48173032e03dc1a3833911aa240c48585ef09f2451c9c887f90ff6407c3eb901922ba051c8df90830122024c42782dd03a2013c39f878920824a0207bc1c905ba02d41af8853121a23fc2f78d130682246c49381d7029613bc8a3871d128203dc7be41979ffe13e427784f7120a344c1a0894482e722349ab8d130672226c44789431ffd05ae16e80f9016a012c0a78173039205ac449888f275a471c3dd875b0fba51cc069416b83920b740b5819b012a452c3ac87ff0f72451c8e3892711fe1ab49b8416b89de05ac7ff88b682e340640b84173803e053c00880ad01f2012c0ee81c902e6221c4468d13067a225c44d80211ef905ce0e482dd032e066c04a914b0eae1d6480c87ff228e0924481912120ae05cc27b890482e705cc07e89048493344c19e8944833722d468988c0832f072416e80b506be052c277816b116a22ec425833d0bde231445891470e3a3df434f80f7a7221fac3fc942529e2164c405865101ed05ae0e482dd012a21648a540f98096053c16e835f10ae21c44238867038a02ec2f78d1310f6052c277804d10ba05ac19e888310c6451c38e8f7d0d3e4e443f587f9284a53c42db85b1101603de3278dd307ae03e407b855f0ee105ae7ff886a809b344c43d84ef02960ce41a0886b1106218c392883f0fd60b4ca78404b829e065c0258857033621ac16f8ffe8097065c135814f0e720b741af81d1016a072402583470bae4e1404780d10eaa1d5c3ac901f0fae40643ff82a702920a0c8a38ca70e8605ac499885501f203dc8ae911925020134124862e854f0da416e8893054e513c445404b829e4a4c0e482dd016a065c18d814f0e720d7c0e885d5062a38544478853121a23649c2808f01a21dbc89087550eae092480f87d72032420c8ae816b194e012c07c80f70c5d0c5616e8725211a441a153c88f22262212141c1d111da21348a6419b868e218c3b38882832f)) (q (ReplayFast.packedGroup 6 0x13a42a7855308324a44741421f89d2087a18fd255031a0aac274831f08f2120c5d58c950dca324c1398be4863f49540c682ab175232242478c8f0dca32341398be0862b126462942ab8556141c27a84eb063e0c8418a835515960d145af435586960d2455a43218a12141c5bd834b158d0c7e58f834b15310c5615584c109d60c541a585070a162aec99785070a162aec39281cb0e1e0bfc1828aa5145e026c3c58a88862b0aac26084eb09ea141c17a9323236e0bf418287f914f6407c18a82ff166d0c56285850716d61c4c0dd870f05f2462c0f7908315ed0aae28485070a160aac5608b6516de0cfc1a2834b16822c645a88b7703961e7c598831f14da0c14a23831106290c7e283850916de142c5b2870f1eb61c940e581ff0f162bc2155c4e903761c0428481ad036a1c3c276831f158a2dcc055833f068a06545a28b1d16aa1a940e5872505562cd419082fd05ee4a94348432196aa14245b98b1d0e4a1a940e582ab166a42643d987a71fee0a74843431f86960d245588509157e2a54392834315561a940e582ab154606ec387831f05ee0a748e68ff6863f142455f8a950e4a1a940e582ab06222a8a18ecc3b094e30c218ac1ef071a2fba17ac50b05ea13ac2768b69089626d217ac5070a160b9422592ce85cb26c427a89b685c3141c285929516c90aae33582ff053e4e8c1b6428197ba13245f042438a12141c92a928927ca529210fc1ad036a065407a92a283e7005403741e3992e30f20e8cc8f05aa2f8208bc11717962ebc1658bb6834717a40a6c1cb1c71045e50b8c4305922fa2088c66f0cda1c342e291fc82130c4433994470d2a15ac87c820d027e3de47fd40ff816e4562065c65309f61b12027c5c30b9e14e2026c5c70bb24e52025c087026e4972010c54909321afc94b8830803f07740ed82dd0096042400f88ed004222c479f88d303e2393c6e8905704de09b46898e631a6a239420784ed1cbd008681c826b0096007c476810905ba068c05a80210a16076c46c81c70e3e50743db87b30f42407c026835111aa059c02781590196527c0f88303200614bc17288e9014a073440888e281971e9c025801f11da0b740d181df03b6234c06580ff05024814333940081ff012c00f88ed0d4204240ee8de1064a085410b814d1cea336c83e81351d0a03fc6c040cb83b6077c46982dd016a0d7c0ee8e4f1ca20c7470b8742809f23b446a88d905ba1c7ca0e87b3203e071c05a835f0a6e14d447286b902a21d0c088804f255e234a027c2dd016a07c480181170a5e18d447488e30e5a178c3388716809b344c19f88e5009a222200fc04b003e032c027886281970d2c444404f8212007c025802111120d2406588d911d21c8c17a401f80960084431801f009e087c474401f82120b740258863109a059c0ef801f03a2076c0ee8011015a22c442f91c3012a252437281e31a7634d46a28d57048607c40f986330ee60aaa084c04b10c604240258021003e077400882e1116223b418a88d9067a0d2482b8889015a025469d43158e4a0bd61b488b1283a1eec3d9876b0f4e0bd4444834d012a344c65388e485eb22c416e834311aa473c89788e485c3012c08488ed05c223a4027c34711b2115402742e18042087e39485d51f6d068e02588628213012c431804b00420c5408481a30bae3edc9c28719011e236416e8451220d068e084831505ea012c0d1802082e71ee4410871b0bd611540b98610834709ac16e80b5083a23a446c85eb0e36071c86c87bb0f661ef43d8901f206218d410f833f0156235435081a311ca13fc1ee84170b5a1154a1041a385ba0d7c0ef81db02a2202c0d182e10cce044417d88d2843f1aec1a888890636344c3a090f111c90426084804b222623a422a821e862b042402582dd062a444c18f833b11d222c482b85b50e890c7e889804b0d7623a4458835511121c6c2da8d1314ee239218ac04b062a0c7c68992f0863f1aec1a743158096428446c42f58882012c010845710c6087e0e4804b043e23a216fc0952379087e025871b043e200428a84f511c1087e3dd90d9009640e446c4109913e012e10f872d05ea042401081df062a421c025831f08a23edc30e82de863f0b7442d81f110c90c5617a8989043e1cb401085f50c52188c22083ff20720bd40ed909b2876229217ac21f03b6162ca2642e1925e203a141c6ab267509163388690843f087c08482dd03be421c432804b050607c4122831910b50a0e02581df05050b7e0ef82ad9d2a3ba41658df6849334946a282cb1aad087e08481df03b640e4843804b043e0c64a229365048a15e4031824905070b6c75082d11bd9092616e88f1289623f210fc1092072012c0ef908705ba092410f81f108aa23f2124c2dd016a0a0c0f888f111fa071c12485eb009e4714696920304e222ca141c2dd016a229445681c7049217ac02791c51a5a480c138889c8097077c0ed804a84930c1417f88a0848b077c0cbceb51bde0b2c74641098212065c2c593a70491065e81c81df0032076c008828311f201bc344819720e60914478419791f21a240cb42838042042442d88a50c9a0a0c457872d0e3e50743da88291f6e16b4361869f0d4222ac68988a285071b9436d8fb6821314dc29481090cc909260ed82ac82131b94141885f0dce042401185290022043c7cd82df1192) (ReplayFast.packedGroup 6 0x45c61181e307624b041e48b82822f03d414e8689022d13365d98bd1059601e460f928f1851132e2af85af00f2307c0c884cb01ca0bf40dd81ad0ac1132e26584cd1885157e17e81bb035a157c09e45af8b5e2fa41698bae8b5f0b3c1688bca8b3b00f40874561821e00f40a0455f80f24a3c60f453f87362e4a29bc7cb0fc22e1229ac02d04424872294c26f0b79141e284850b074113361688bd289970b1c1618be8874315a41d0425984fa09641a842818a9a0b3c14044ad8a9a0b0c140441f883e2e6c1d48c5489530c5c1a84467973a0b2c5c4441f87660e945c743d78ad616321afc3b307562e5a1add2c70a12142c62a8c4f079248ac5c74355a54a065218fc03124410c562a582cb05010bd62838509022e408c0e88bc0800f51ac003846685c3152c165865c8557036c91142819e76449c06f424392b613b44ab41b58a7e00dc1c341a393ee13bc5984097a532319203cc0790e021c3c34a81a3012e01e44098c2304322f420d1c3190369054659280de80f301e40da858b0a1612a44d58c1280f3025c34481a300f21c040d6850702a240247458305180506d60d180790a0e26fc2778a6c8347025c0da85590346121463a421f986a30e420f8c30836b4aa40d1c09724b2068c629848d1911068e04b92590ab2068c90b8bc08347025c92c908a812f06d427487090e021424283850b0dd6025c2ce83f3003a11c40d1821f191e120462d421f89060c520d1c7010e1213a40da86eb012e142c1ea85ad0ba6141c10f8b6516ea068c4d8421f80f21c0438484e9036a1bac2e9809707aa13bc2d6850b1412284c0d18954836b01e410f81b51429087e275850709ee13d450d409780f2025c10f8443048613c4283850b09ee282a121c5070a1613ac505421f8556090c92a8281093a087a140cbcb190e126c14042ab89061204643828187fe316a121cc8f18fa12641ff8c52812f16b403c85070a1606d450a85d3012e090c5048a111426132c26684490bd20534745833d13f60d6c2858a090bd211243908509141e06ec387860f22ca207c33587a713ee0c8c185918c848701e40da8a150ba616b4283850b09de07145b282e116ea17a471c90391d15025e03c81b5012e28520dac0790a0e13e48b7409798f2174c2d685090a0e142c04b84ef038a2dbc5b282e116ea31bc2f48407174e05a426192a30af2182a04bc5d30bbe16b403c85090a0e142c5098a0f14121124637840707fe2e9c628915500661f243a981a3012e4b1419e84c3275a3a2a0d1c5e908921c8486690111251054603c8507163213bc4f5407980f2303c0a8831f00f20d5427481b5035a068c0ca82ab02ce4a441fd92cd07ea14cc830824305ea0a0406e8bfb04de323217ac4e9036a06b40d1819502a21c0438483fb0dd60fbc17a8bde850300dc2a68f3b0f921d9408382d5175a09bc64c424398b6314c62b8bd90d7e2fb20a8c07906aa13a40da81ad0346065492c8151090a126c63883f518a5054627481b5035a068c0ca807902a2101c1fd86e505ea31ba0a8c4e9036a06b40d1819524b201e41aa80a7011e0aac285824307ae0a04294815116fa4b341f7944919060d244ce844b168d054604783d70a1609bc0a8944916aa4b342df8bf882a30d0c1a48b39133a2d1c3528151064a4ccc8b6428189d206d40d681a3032a01e45ee83ef17be14345f1424389d206d40d681a3032a01e435d9449259a12b45ee407986aa13a40da81ad03460654053808f0a0e142c1af8537048614d45b289b107ae02dc22586bb0e3a2f7ca2492010802101c5a88bd917ce16fc01b8545070e01e45e6424386be14dc27481b5035a068c0ca87090e02141c285828104862c64589898b09da112c58e927f17bd0a061af853707aa13a40da81ad0346065404785070a162fa41408b6513620f5c22586bf17be101c5f3453786aa12145cc831e8a6b0d7c1ea925905010d7e2af84f506aa157c24885070a1613ac1af89b7131a0d2416789a113524c8a1afc4eb06aa1244283850b06be2dac1a4950916910d7e27481b5035a068c0ca808f016e112c1af84eb06aa121424e82ab0a0e158416781e10a6a298418c85368a6b0d542428507069229ec1898535063d158658f83491619157e27481b5035a068c0ca808f095a0f5c256835509d206d40d681a3032a023c155850b09921334294855f06922c740f091ed14e1157e284850b169e2d1c584899d05aa0b3c16481e1039202dc3d18a5d16520c3c29bcc4b0a6b496462445298e4a14a45899105131514a616782c921321eec3d9875b0f4e3fdc294916d136a0d0c4cc452996d20d0c59f44ad8d7613a40da81ad0346065404782ab0a0e142c276871d05ea2c645b289b103c202dc536920123da2d42254c50b0847162c22c43d78a0e142c5b289b116ee02dc225834916a20d7e392920086ab068c5d943218a92424479d431f8346087c24e84850936323c94e8c5a843f2f2c241849917824a745dd41a3831a087c155818d0642068c18f82ab031a142c1aa83d70b8611641af43d785560634135842306a9068e155818d04d60c841aa81a307ae108e2f0861d06bd0f5e19083550b860d7c285845886bf0bd4609435589d23a0c94892170831068e1a482ab24aa0634283850b0b5a174c1aa8b6516a20b840d18b7486ab305c5e88ba3099209b45fa8c0e8643))) (q (q (ReplayFast.packedGroup 6 0x3e3c0df48f982ba139247bc72704fe0b7434085ff27e116962d2821e91e31a04343821e8e8307343a048ef9c7a38841d38e2891db531414a48e98b3e14e2472c27f05ba0d9c2cf828d117d238e196834c91bf0cb40df48d984fe0b741b386df0b8e1764320853891ab1b4c36f821e91a7020c06348c98e061c543114107a506041a462d3950d1d230e1fe862480fb01f405648c1a83e47f2177c57305dd22fe45985e0917b005c9ce44438886266a45dc7050df61a3a02ec07f00ba46422dfc8671ae9017603f85af030601742df48b7839a2042451c5cd0e52187c36588a2916b0d9c146856b11674e5428448b18d4a14e2457c137025e1b0a025c083009522b609b88ab825e06fa452d36125d9228e2af853891433e7434985552729227e8b481be913b0394012485f90be4d9a44dc051268522662ac8dcc912f4a3415d8121126922563938893a01e1baa447c2cf05a6380a3b0cf8f0ec1223629982ba911737d46fe8df90a423492444d3bf1dcd22160ae84e291070b3c6fb487f8dfa1c34313487b823203ca43ad037188921c608e893490d718fc7944867859e0b4c71941e7a482079a432c32d04f9218e38584e490bf0b54a5d485d9cf23b3a42dcdfd1cfe09bc77f48598a9600d49224857a3be3aca42acb8d0a333fac28c45638e221c0c34841d584e6164c7a440079d4a394c75981d50ac63ad40038eae82eb164c0ba40898112021430548539c623d741658f14909f0e3476348198b8a0af200cc017003200542c18818908f211c4278d6504da3a22427c26f04e634fa404c5a507cd137626e83728fc729245228a3f1fe6257a3a7c07502d200bc04e874f00051f4e9d584e48037150c35f801b0a311d7e1b18f43043d14de6fd8d9105923a62003cea7000e3aaa290c0dd02d200bc29b875f020d001e2a1859306f2132431888090a421f4c3f18006909b35e416a82c91e31212e42582cf0586367a425cda905923c2a424c2c9059e3c32423cd2b1c5a09c46f248459bd634c41388e449083057c0ad80249077130c54b483789862c2a40fc5f526d1204e2288962901b0eb49f583ba8fd7114499147df8352447a3d8c365023a06fa3d6c72d0f53162c84947a382ae0d5a3cfc0bf08b11e4e835859f082913662a793fc89af0c9c80044b18962135c26c821f00f24c5a3c8c11f02791e3e02e8059037d1e26078864917711dce2fa84570f0610ec9a34771810e06fa3b7c6731c211dae05b85e922c51d9e18c813e80f301e4642475d80f24fda2b6c0790ad9012e03c804a8eaf01e452b461f80f2187a3aac07928c11d0e03c934a8e8301e479c473f80f253a239cc07929f11c5e03c91d68da301e4368400980f20022130c07904c10b0603c82c08bff01e42ff471380f2372a387c07927651c2603c945a8e0301e497546f980f24dca361c0792701190603c86408d4b01e4a2b465d80f24e2a328c0791a3d193e03c90c08c5f01e49fd462b80f2443a307c0792605182e03c8fcc8bdf01e497745d580f24bfa2e2c07922b516fe03c8ff881d701e407545b780f245ea2d8c07920dd0a4603c82908b5f01e47ec456180f220da2afc07920bd14fe03c88448a1701e4812450980f2409a283c0791f71133603c8fc8899701e47fa44a780f23f3a233c0791f5d107e03c862a86bf01e47d5421f80f21c5a0dfc079037d074678b93e28377073497b813c813f01e4320809e835b4e54348411780f232141ce409780f2076c36586d70b8e417c29c407983a201e408b85090a160e8c1db922b18c901e660d81d1074a01e461183bd03a101e60e8811700f2307c285931f18c206ec0d68ba5080631a404b9044837707441c2821f08f606ea04bc1170a164c7c04b87c90efe3f8c5ed435b80aa08bc87b41d1980e045c0e8920f184507460e887010e1e15e4346431d8a5a149c2c641d1863a4a8c0e88c5524b2314c2858117263e313c25380970a12131458b431d812e074462a92a10a124964629850b022e0c7498f8c4f094e2c5a18ec1d118aa0d6c61141d1a42a045a0ddd25918c506b603c8405183d045e60d8079183e074408b81ad171e308c1fe83c3172d06b60dd949d035a0d7c5c94117870a0e9408b42f5829653c210fd2a1043e316c5e5847b24aa323a10fd2a1092611f49588bba83a301e460f83c907660f146118117293a4b0a0ddd49d083e045c63241ad80f20ff460f411786b6308ca4e8b93077e313a04bc079183e06ec0d681d10276064407a84cb043e0bd404b80e5021e002c08b85090a160efc29f4117989e141c95140978996074404b811708ce2f4a17ac079183e064407a8117008a043c0728c31293a4a8a10fc079183e06ec0d681d10276064426582f5012e045c284850b0716107c1f8804507fa043c0728c4318760c7410f847d16c5119e23383bf185d132e0e8811700f2307c61e855f17860644072810f001601149518507083e31920e8c4cd026a2ecc17a80970a1607442af8561263e132c2538c6b05aa2f6a265c09705ea074423f85090a162d8c26684cb00f2110c41f8317169d158604b92b28abf025c64a82d517c50d6e1de835a812f025c03c8c1f251e302a04bc55f1846025c90a835a812f157c6118385258e0ef404b455f8d12133217ac45b24b2495417a44cd8996300a0f1c01d04cd045e26682c909962f5c26682c9053a) (ReplayFast.packedGroup 6 0xd42693cdc91ca12dae6938b6b1d71349e1db8d1f877a3b9268ccdf51d260b2c76e4d1388e23bca681cc07057d336e2d385a311e1335e6ca82d51e091c2681d8de30e11323e1b286730e7d217e81d8709991e03de42f80f68c27184c3844ccf874a3a42653d4fd23a5326682c8ef298db127c6364c97a16a414c7d34c578072315a3c9c52b0a4a1e4a64ac67b21f1324e29585250b19323e6078c81070e380c9338dec98ef0f0c63b4c8d80ae4c5a644c7050df61a32643d3ef1c0132164ae84551461320e5298e8298fb12047b14c798aae0e2263bc3ab1d9912266be8e550912396a63ad3f318ea3af424c8ef4973b1c9c5ce4c758926123c75f4c719e5a35b2637d4af105e125c7804c6b9cbe3bf410c8dfc98d3149c2f04c5598aa3b02632cf691e8a0e9c7ac4a0d941a112c4ac4c639c5e537c22a8e2e98c3371421e4c5b9a9200bc6c34c578066349262ace55043237c239bcd951bfe0b2474e405d8e6e01723afc72d0ebd025e2ec80968a6b0b4429a4c5389de5092250c4fb094121de224887698a31c7499a48818352220237cc1cd0df12cde13a8b36941f06e450748a58c2a2292294c5470a5101de22a8076989f47fc8d04c4d803e47ea625c01f1f152fb65f68c009727191c5c94c49838a40ba027c01f009d311622690cc9887007c29c455f83de157a0ccc48b033130f63869480987709cc7a4462f839a50b22ccc5990c5d30e69e993c4986b35b46c0826d1a4130c60f88dce840f3f4c1039354985f37c476182731a9130a66b68d9704e6348260dcc1b1b4e11fc78e4c239b0e37c41648e8e9193007c4644c1f9caa08546f84c1b88f612546d547938a661e4a60bc00f0c9d304e7628df105aa361a607cec51d1e37c49a08d868b7f16fc7934bd597aa3aa226dc4db082907ce00681f281e718fc07942f785ee076c17940198e5a186400c821e981709f41348c07864e09f25c1c6150c3615ac5c14c03a0b6139a5fdc64109752fe612b83368ac722cc9f8856297eb0d041344bef81da06fa5f6c52f042a2f3a5f4c01d02be31da5f3ccef077e3b1259ac3bd1d3923767c984ba919341d459a47398e524f7431185f127e231ca043c08704d1117652f8a5b149e117451b40eb81d61ce2462c71d11ba1452460c67129c5228e2c588c5205223044518234918340a439488c911812316394862917ce1892460c7ef27ba23042b093f0914707bc29787290b9a170445188c497cf1b94a0f4be5a7562f8e83a821e8cf319e410f4be1a732142a5efc72d27b9217e07a885e81e718f40794bdd8bee37725ced39514f61b2c10f4b9386560aea1d1cb9d17263b241d18ebc97b71e3c1064bd99ada08646be4bd786561c025eacea307463a925e9c4cb1acd2e2e66b8ddb1cde085c71e4b81a1460d5a10dc52f1716086c10a8b8097a318fc83a4b8b8a5e2e2c10b8bd488e747d42398a0a979b07bc105855f8a5e157a310c6fb0e0e1882431c1b310c52f2e9fa8e8a8a43121429049bfa3d626fa5e1c4731de52f066818f33044a38625d9cbb31df92eee1e48ce2976f0af498549c589ee13d44e241d183a2478a5d9cce9076a3b2a384c70928ca14e25d7ce671c2608647914bad843a088c6eb4bab9a6e349a5d4c5f71c7d2e9e6ab8e0304da3a125d2cde91a492e8e9ca875e973b3b1c75c83a51dc12e6e6fb8e59042a3aa25cccdf11d8a0b2c7474b9786c606fa5c9c3b707563ada5c7c02d23ed286e2758a1a9713485434744db87ce136c20d4acb95963db25c2cf8f004a0d7c09e4b8386ca14e447e85c502490dde1bb8e868cbb1cb434687110e5a1a34a3b865c96ff2e846128273179d1976382865c96fb4ee47614b7ba8ba098a1dccef707723af25b9c26b246e2dca1ccc7290b9a0e625b9cbf323a22e825b7c0371ad92dae1e18ec090cf151c66745bf8b7e219c1688dbe824f049c0db878285ef23f417b4b69839e4c325b2c1b70b760a625b1c5bb02752d162c3872d0b061a0c284875f069d2cfe0439326966f0c9c15d853325c52cd62d58538964b2b141194af7810e099a565c041027d2b1e2a4854d266e3932485c3370d62242a562c56b0ca1287614682329433287427c84ed14312afe38686ff0d211ad635886b51e512aeea6e8fd2956b15a4a324aa586c6087c494c4cb125112f638881b909792a263588336942b1c1450a48df91be098253dd3950d1929de394927894af13e49cf4a458dca155450bc73f0bc126262d38988942b16ac47e4a0f81d22062505c6b72671187e2aa861f0cc9282649e862a935317642e388fc93333f4c8c34989865e098a4b1c64120b1256e1f0878292af1cb4a1149498df635723b7c72f0edd251e03c839e928b007406349438f1e08224a0c55f0ca11b8636a86e0927b1c1419582f692730d9c14a8fa900b224aa499c059041d22f600a88bc926300ec327492f8e4e18aa496c5f704fe0b741b3872d272a087a495c55f041d166e2cd89298d6214e245ec00b117919e68af86790a7121366bc884d1c1a3902493cd9d1ac60ee46dd49238a66099a48fc91f1c3a0ec4711491f877a0e94715491b89d613d45af42e585ca13ac27689b4921b0adc19b890b8d6a14e2484c449134d241e3938282920b03ac82c46e18dc2087a481c56d073923fe1a683570dbe2064a2a48fd8cf619dc29c48fb84fe0b741b3825b065a)) (q (ReplayFast.packedGroup 6 0x291a2b3c44122ee318a2b1c8570b5e24921fdc21b0b5e04fa1a9c08102831fbc7ce408186a602042b1903924da04fc00f882507f6159c0e6810d028202341f08f6c8acf4b442b343fb84360fec2038e4d0f05158e040835324da01742b19039003e209463185ad0e66116485f4733946225745148733144d20962a7859f254e4e5439386911b9a17549f84563810210342038c3881030d4c2bc805d0ac640e441290b501023a0c518895d144e287c22a81c9107b4ea493a4081a0720d4c412813f0436007c5e9919101023934a38843f080a15a42c6855101f650fc9654825a072158c1a9857900ba21dc7418c63146225745148a270e4217a405b90b30c2220f44128801076650f25e9c1cd01422b2a43bc05d06a6318c04785630af221dc535c459219d21de518895d10ee28a22b1c353027e49b410d903d03ba158c53581cd021a3db40458bd31c9a251c21f4bd3827e086c2d783530ac60174631845911123b84539ca2d098228aa535c21b20720d4c2b1805d14e6148c29285510aa6393407d8a6b17a610f421f83eb287e0d5a5e9c39f284e4c4a535cc6308b229aa539c13f043616bc1a9856300ba29cc5e98a5307ae467a5e9c13f00ba0d4c2b1821b0b5e29cc726858d0ad210fa539cc6308b2058444493251d8d29ae9e88ee0938329d44e08e5314e523fe0ee8dea8b53130c2628a6a8ac70d4c936821b207a047c80b8671156a22dc2c685510d221c9c1ab4353827e49b410d805d207a161c2c18b8311920d4c30e85a90ac628b44ae84c31e25158e00f86150ac640e430e8583217e204c21e839f128e005c0e688fe8b53103461c4353827e23242c38583170649b402e903d0b520d4a464c01f0e5a421c3398691254a18fc5e94353a072160c2c3872d17ca189c1a98e8308ae23225f2c01f157e17c483a93f1208e0d3a1a9d039031a007c2c185872322020441d875f0a120d4a5c1c01f0e5a04fc08f90150ce252c412281ab0c7a2f9490645a9803e161c39685a906ca511c84386730d222f443ae45a9827e086c2d7801f0b0e16a40e6810d1eda3e6c0458191083116a609f805d043616bc5c18be7207a115c5f3861902c223245bf801f0b0e399c29986590b4e16a4601903923ba215c71f921701de40ec617906718ae124c1c387c10f921f843bf8da905a2037a5f3c58728a6294c7104b83803e1cb408f9015296209140d586590c7a359a464ca23145a25747f98a2890771c1433688c88b5f0774020807f244e3e3c2d7421b8352429202ec1d1043644240ed856b297a05040d4805d0a9e4f2c2c6872d0ac642dc7148c8f1705158e2cf8e6680bb44242b594bd0282073481c85631c9a16342a880fb00ba2f9c714405d827e44242b585630b1a154407d85531c9a40e4a5e8141039a06a402e8e0910762f9e4978356907744242b5858d0aa615447088f891076331c5f382d12781382688488571c8e38cc7c48e3d198d20ee884856b1c22382441d4563827e44242b594bd028207340d481db20721cb42c38563216e082c84386730d224a9431f875f1fce0d5a2b1ce451cde44242b594bd028207342c3872d0436076c81c875d01f618ac2b18fa29c8b04fc884856b297a05040e681a91c8a161c0ed90391c7e421c7d185f70ac539be30c85f512ee38b2733c72d0b0e160c9e78deb0d21251e2b489469ca71c8417a4e4d957e15449b44e47a212215c71f8e331fa638f48c38cc69c8b4a2c02e90b721ed38fe6d3834c9c7b08841398cec9c67327c1108d248ac70d341ab825d0ac538c610f85d50c0538467088eac9c5f19b48354e2d9bee33941108ea891fb23f417c4e2b8ce20e7a714c56b2969388690b84149c3b3b146c382af1d1d385e2a983d68cbf33b46608273193d19662d185a70a0d159e55f85668a37197c28d86589c2b13b48f9909f0ff206743f890a6809f19bc0274e1199ce08846fd4e0d8c7e4662704cf891c1250e26f5c6850cfe142435290dc9bd3113c93e4de58aa64ff2027c66d009d376e1638dec8acf324c2a785e10b1a159c46a4c9b81d20afa50dc2bd1fde048a45ccdc5086d224627b84f514350a9e64d82a709222242153cc9b11720a9a6cfd1f51b3d31a62998c68981f303c1cf49b996c213b45ae49ad9372112422a89ac9baf20fc5584dd39c4e388423e8e1e981f40d42b6418b831606040df490d9dca0ec476344e7981e217c07b8c8116dd05760ae84e682b7056c4864dcf8c12365a5f7c18902fa06fa50ac70d14292db615f93610e0126e64dc844b16d903a60748bee923f1c44381869491df247c477468f8e221c0c3474dcd8aaa1cfc36585e09a5734ac13e4dcba646290a6c7cd870902363a6e4c52d055103ae26e80ea9b7f1cdc61183a71b6736241628e909a7f362469f8ed0972f3d5431f80ed81da03a45cb82ba9b570b546fd488f911e37bc6c282d51d690b366c28eb5059a3a326d4cdf31bf211946f64da7864e3a0a6cfd2fb06a135e6393868e96d70b3c1628dec87732dac1dc4d75a7e214126b2cdef1b0a0b2474645a5a6c21a922d0c5a10b49358e509845512a935764af84551499320e1358c829a93202497a862a98b7316c01b80331a41223e4478d6d05a236626a0c2c91d2934fe16a8df29107220c6c64cd799ae37fa69dc2191cc934de02a93f91a6134d63678c889a6318ac4954d2b84a2) (q (ReplayFast.packedGroup 6 0x35de2fb93e89ae7175c1544d1da7e24e542ff4ccd8abe08422e4c47b1aed0fde2e488b2844f089c68e8223199902361fb808c92a7254c4844ba39ff6442c9ba4b1f963e35ca55ec5871745056e37d8abc8047008c0ad48f58e4223d2601c0a121cd2dfe02c8e6e96e72dcc5bf4bdf8a622f7a5f8c5a31e7922760ef889c91d3077447448978c7e225a5ebd3ab180522d60ed88b489fb1c9c27e4019836600625d1c72d174521ae0ef886a840f081c9174abd8e0e2f5a1ccc3990c49224644891d8900f17942f3880692132fc422a8908941b369455e495392a613ec4d64953941a11544a98a0c83cf00c40f34f3f9eee3c9266cc49319b137466e88e649e7b0a3c9a341258a5a19dc0924f3ba09e3ea279cc1c9130d3cce0e4934881d303a415c4f318f424672796c1bd0e2a1e0a793c783087217f41cf4f2399563c6616a8cc09e2f19240788f129e2b0a3487b4c6f80aa3f92417cc6f105e3bec24e8ef49c573e247d38e2a9c8310ec8ea8e408a43148476f4f139c4e37143c14d89995636541da8d889ba335f416a8dd08b3718c43198e968917371c7b5848b1ebd01262cd80489cdf0a2c10442b7856e0d4268ac2011cdd312e100918e982f518c21d8e448e770b2c74e404999ca37dc7638ee31d2a3b4c6a58edf005a012439d459b9dd23b8c2418ede85530aa4344859b055208c409a854f27fa09ac9e5858d0d160c441d18de304f6316c1f6885f08b210fc5c98d14977b0ca460b82b885530aa47ba4bb9977214b45de429398960a4c0d88a889e1b06140bc85b09e17389c21e4ecb889e11444c74d1f9bfa12fc75f4c8d86c60ae2154c59b055232341dc42a98b36015c2ef813506320c4468f86870551347e1358de3281a003c013885f1fde0af4127852d2495256e0128e2712b50ee61dc8d1e85534ddc1549235073d3a9662d885e9d170ef439b4dab9b56364268fcee11a3e3ae2689c00f007a344a735c31909b101a601680689a5b38fc929459b98720c5ca1886830d161a2413b8ea504f6007c13582fd0bbe3a2c2018c751a5a166c709d3d519c333841df945e8b370fb439f903b0a9e13642b48e6b1c263ca42e2859b1a322e64124835100ea4c3c62b92b89a5b31d422085ad1a593a2e7458c1899c333841d98eb69d4b42d422c4e8d845a0f5a745cc05077e2e1a71fd0b51c7d3a26a1380c1018a0e6a743c2010df138fe71f94630a464cf273ecd0d059633ca73cce031cca085c6774d15837a17524e2cd1b090e34524a7c94f08aa27c24dfc9c5137d39d67eb82929cdf0a348c749459c7e4752307cffb0c1e25140874e67a8161214a0a4e539486257c8e28a349c8f28ec52e8a6f238a2592722d1871f86494a721c237061a494a720c439086e030c9f44e3fa16a518c625937d052538f623c8eba9c6b093c2d44e339bee3b941128ce499d33f5c7d443739bfa3bf41128ce885d30ba4175833506e606fa715d1d50412377402c843e9c53114422789689b5f36bc10f4e27817e5102709c73f1cd6087a4a9c44912a528e62f585e9147137362f590fe830f38d42438e4082f7061c0bd81be9b5f157c3014d2d93162c245698b1b038e34b219ac1bf066a326a63ecc7d1b5d35ce58e84ed163131f66b98c7d0932373263ecd7318fa3d2a58fc4eb09ea2c7a33cc11f09761bf433c4dafaa1a36bc7a6847b1ec934b62f58d2c99a70fb46694e11a646297233cc7050e1a19e2704cf83057a046409d4e078392450a076c0ed057937362418f3c9b5344d482e42278442089c7214239a2e2004a105c2390bae36a411d820a901b18a42fa880c847308e46d4cdcd0bae36a26e6c58b041536a62c5805c847308e402e4637814e41721bbc63706ed340600a92ba99a31fbc7e24cc7934a13e44a842df83920b7a661c72505e9323e00b922497f701e40df8117017e00925f3c079037e020c0124be58f2a297a4b1c36312c644423b8c0830ee12f6e0079320904b106c412841491bf4d1c46f40a7814e02847c74b838d86464255ac0e50e0128f62288986938319bc7154563a6462992199c3330ac520ee337883a92cf1cb400f875f0e012326356834c8417082c0a0485190a23cc233acab50a7219d45fd420b80ba04fc10d926d147a15ac2c388c91382082c30c90b711fe259a51ec13f247a44245ed801f17be161c5c1872d14792f6e00f8bdf0b0e2e0c2d44bd39c0e0b1c7134bd197a20b441638cc297a334041618cd094a33c2470982cb1e4928f67db816127a927062c3801f17be1cb4a29887f0c4e3e8c0928bd10d21259e396801f01f61a4431593cf041609547144905802a302a28cc5470a3207a243bd40f02c120961ee85048037120c00d465f99be3a8c309c3bf1d59159e1e4865e8ac7169c35c44b58abe2f6a040c4b51209017602e80810d261554a6a926d0ac6007c2e38b9c8ac7017404086930aaa0feca2485e087f7007c2e188a086a7047c33c86130e1a521c7c0425d808a183a02ed26d0436017409f903d06a609747bc88b7207206341fd8a31144e28b4515895d08aa500a1fdc56323ba1ccc2608a7512ce297c51e910c84bb40e409f80810d26412ca6a83530436017481e801f069a0d5ca71892f0cc61b9c33893951ef64994a2a8fb107f6097412f8567104a26ec5138a2b09ee3ffa412c0f50ac6477439984c113811cce5288a5d05fe) (ReplayFast.packedGroup 6 0x31a420d47418d26412c8238be884b707341b18157021604347b6819100fe020c12d82570f621d048204f6d803e16dc7b65041964a017281dc21b01063f3a717c72d1c5e2a927e0cd8d1dd23ae46fb8b9b10b23f04a3a502f972e0cda814cf3d1765409e19f818d032250ac0428a5308e60f9c7888dd98a4a485a683c58b047930267f98aae975b08741118dd8898f2eb45d744499a0e0b2c67842e98b8a0ba21aec35d06b22a7a1edc03104e648ec5c6414d8bd211240a642eb8dfa0bac40c409d9fc61df43a887750f9600c42c9807507b643ac04e84c7257d19e60d481b713a1049e2c581268c8b06a430dc1b70279049e32285c31812187430d86150a9e007c6b386410cf2049c1d14ce3803e4f3c2664c09a41e175c322861500ba0c5c4a549cb87560f1467146458c3a162c6088c19139619141db942f1809272e60883ab1811049ea45861d0bae049c60c8645970e0f1460841278a9e017434186890c3a186c30a801f0a161cfc4e58645024e0fcc61c41278ad221dc09386749c2f1564a3d422d845a385a812c1291a59408e2a5802d05a208840f550178aaa50249ad88f0a02308bc7ecc0550fe93d6e18d9218987719cc6bc477782162f6a2c0cfc1000514765c68c3b0eee14742c04f4b80764ca40f987f70c9d2e0e0c68133025a2e0a718c6a92239387e9918a5495fb042c97947358cc23ca2399cafd0e650e4639a83909ae319846b04bf7a732501a5a2d2e31689276e37589db0d521a9c7944b45967e0652563d20d20ce1a9c37549db91761baa4ecc031249a3f624ebc031005a327a4ead1b517e2087a32bc54b05a2195c0f549d3a46245842de49cb9ace32223a2c9cb062e17643a2835693a300f409e49cf8382025485649cda0b231f23a2c9cb062e272c2038403139a1d140d881a9026a06523a2c9cd139617640978744939b155c2a79430939715542a786928e8b1c5c1a7424184821d124e4c12b0df10ba617480ec938f08f402e45c9938e12542e449c79c3e11fc6b849bb9fde47d48d8494b803e2d1243cd1b5287d200e0a59076809f013c4e94731845e467a360c1ef233d013e71884c5129607244e889d91392276c7a587ff0eb2013c36091131eb51b064a589c7016a43cc4dd404fa0220d9c39889cb129607244e489db1e9620143de87fb10521c744e889d910f2200c4dd91fd0b5a013c18c872d13b621e410f8bf70d32193456386c08e633d6c4e8873113b127264e889d91392273439889ce939b27248db87f90fe227324e4c9cb13aa26ec4e48301264640424eac9d113b2444c4e7932305fa228a4e8c94b03924cc440287bd0e4240e44a5941d139d27368438879125e1ab435589d3139a275c9c984eb20f2093c4ea48878ce6462a083c63301b6041a43cce31110e2744274887913b22b1c2f985f10e0e1bfc9f8943f0b9a185453d48799296072437f85e30e1a21e44e984c51e5e15e434a4879929607242f182fd062e0c644e7887913752b1e56389d293a3252c2f189d113b249c42bc857f13760c64a6a49d193a21c94808d039139d27464a585f513a202dc2fb89c70392178c386878b25fa27541c591a49c6311444a541e39d06369c0f182b892470ae415d801d124516862d08e308b33166478d44658da2104a123c4652152091a804c4c528a1209e93a8827238d3ad613b92a6856f0adc1ab4bfd84fa095c1a8496b9d4637bc7578eb5093212fa0f3c16903cd259600f87ef12ca131439c8f9d05fa25ac4b28bfd20722582801c01f0e7122ce2a788b29ff304d4a184ff5843e0bac3aa4fe780d640f27ecc03103d13f4e007801700dd3f3e02880c69f9b3a7466e82251bd93f266928c9f044a354a5f2cbe5149d159e2b391e09f8b1bf4a724fbd8b4e099266ac40d19a93ee62ab82a89eb74eb44e74bbb9eb60ec45dd42b784ea0ada7d8c67125bd0cce2e28333043d3ebe264816a9f57150c29d8f049ba714ec0b54cd9a26a04f220fc179083d169686e86850b49061e66c81871ba536b6a4583a2992b48543494c1b983636b2179c2f3192a442a2adc55b14f53e962a390e917193e7e2978e5d83de08da1bbcebd1cba3b5474c8ec91dd6364477c85450b26036c1bb4f938d26538c33248b18ab21a1c66d88b099b333646e94f8b8ada0e7a7c0cef31d4911762d4845c9a1311f46844afd95fa0c141808b289ed3113c5614c91944e28ac5168a25145e072c6484b25964a08f2563c4f709ea276a0a1cac702853d962278b1a9ea7076c03080249ea341b45214bc1a6563dc2464c8c90dd5089e1138bc09e9f0c141808a9e89bf1aac26f4f3189ee392a6d9cd650a6e308c1d28db29d173a2c6114f1f9e3e3cc47a885431e9d3cc629d853d1ea50cc619880e89a5f3cc43fe4d29877648946874b159c264894a18484b90962c52423c8471a5e0e946944e6d842a39b27afd1e51d653d764338e010a7637fa7adcceb07663b327acc83f106d2236603888d18151176991845c90eb21d44154f4d96e609827a5c71d0a2d3d264d084ed13493cf651784ed1465295e52b93889b4b3ae46d28ee09e4b4edc6ff46298e5a18a278cccab1e3233ba646c83f1611206664688189cdf3bec74c82cb1bf524ce85b8933052918a69c686288bff19ec2ff4da5892a3632290cd4b1da636342908ee29a373c941658f089997346c67d82cb1995)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17dc0f980c6813f01c402981cd009253fc00f81b7023e0cfc0b9813f0d061a2c04f81270b0e3d0c3af85f50996186483a80a725ee13fc9da864b03c625dc430409f80920cfc0b98767027e0c5c029868b0d06046408f811b036e01c42bc81cd29fe0d8c18e82bd068603dc2cc829b0a162d947f8809f04be0cbc12d429ba7da2c5212fca471636262c5848ad300ce512a12dcef3105e0ff42058e831d9621820b9c0530092047c0db80710af20734a7f815700c604bc80280fb157e0cec0b983370536283c396888f241e2f0c12d41eb80da16320b9c04900e204bc19d8abf039a53fc0299005067e046408f81b7003e11cc1938173001a009c01f806d03d61cb409385830b0e38bc4b18d1310be1ccc42b41eb99260a641324173809201c40978327067e11cc1a18abf00a6047ca45831b003e3e3c12f8abd241e3c6c6f18c5b10be38748ee80ef185231b4667407180a601240e68689027a0cfc09f811f291653fc8028063023206dc19d85510af2055c1b1801f172e0d0ca24937724de1994907890b1bd611cc0b9821300da162c62d8f8f11f61784038808b06ee0ba460d8c71091236d4042854703d61dec3d283071d1e12546c142e99b66096e58d898b1612512c5694173863a07cc2fb826480a70cfc02940858b920b3c1618d9b08f63682029c1cd009253fc0428693209604f40db8173027e014ca6a815706c60d0ca24937704b623ec9cb864e84b70034036886f04c905ce0ab902e810b073402494ff02ae0d8c18c80850b6204bc38b817304b6322419b8b7f05d203dc1ae8ecb1dd235a47708d8d092e291a1aec31905d23f9422c842d1ee90ba6396868d0cde19b43f785cf11d1096e19f8173010a04bc38b834302ae0d8c3408687052e2a24a59825a852f020c4ea425b86c60734024808506860c640ab829702e616c45448fd323d2093c9bb825a852f021418c81cd02ae0d8c4984173839a0124a7f808502ae0d8c18c8173039a16c47f2852d1fde093c0e685b104b70e7c7ba41738632073402494ff010a3f4c15e4085810a012418c81cd29fe426c9e38f89177503fe7ff899c810b012419f94950232046c87d831706320bf40e694ff06c6007c07f8c73010a38245dc82e90a5a14cc29391230e321cb445f829904b6289c4ae8a331462287c0b98f7084b7007c05381e2810b03fc6448049292e0c5c18c82fd039a53fc0ab836304b602140f785ef01ee1c6451f8a431782292207fc049067e525408c831706320bf40e694ff02ae0d8c3268f5506860a5c1ae8a2712ba28cc0e3871f106a1ecc3da901f10520e8419b88f1047e17dc2fa8a1f01fe28a21d0ca330d321adc79e86c486bb0c6402481cd29fe525408c8f5506860d7214bc31900920734a7f949502323d541a1829706bb02149bb8cc8852f0c5c024833f06320734a7f949502321a1c08d949721f6055c1b1835d0bde0cbc14b435d86860bf41b1835d1446289c516895d146628c433581c70e3e0dac3d983a10bc61c1c405869f145e49bc27f8d9e874323c414c869927be287a12dc31900920cfc51087d11b3a0f244264085810a1cb413583430092525408c949721f60c5c18c82fd1f66096c5298567074229b45388a5d148e496c32680f687430124a4b949502321cb41358a530ace055c1b181cd074206544178cdb25a5159e888896324de31ca1d0c26b0092525ca4a90fb06320d8c0e6801f0e1e029c197856719b623c43b983a10c2e10244098da48acf1cb46398ef30812188a042c31906860c5c024949705fa02145378a7d14c6536453a408584d60c64024949721f60d8c12d808505321c3437f8c73148a0e84024949508e7007c053425b84d60d0c024949502ae007c19b8a8929721c1437d9013014e3a0a042c31704d60c6417e804906c608fc72980f70a6e336c96986870d020d8c1358a450acd01260ab8363039a007c085810d04b604d418c8311025a1c5c7eb89430092020c5f39439010a0cfc9a38a53239614ac292853321362f5c1a1818d03221ac41d0c5a923b9021612d812d0e2e0124086810b1fae0d8c19f808317e23ef42854049839a096c18c831106c6055c086810b025a1c5c7eb8943003e389c18b813506860cfc0c68191010a44d402d943908e611c41d08f83176e52e438286fb1012404c74186b10d120122358d09b20510e860c88473067e06341a1815706c6007c29685330a4e411c54483a12136386c63990290e5a22fc0f143a18d620d8c7bc850a810b096c1888191021a042c09687171fae0c6418b833f031a0d0c0e6836302ae250c00f8e27026a005404290df14e6093c4e486890d160e840248a890b8a3de69b08619204d012600f8f83176e3d0c4d584590091272600f89c90e5a386c7c18bb729721c1480994069c3714cc293904714f529ce83393931511272684d8c6305fa50c495687419d0616965398e1a84b70434085815706c6073400f81911eda00547bc860b1392022403d825b288e421c33982b306b63e4c34985590aaa106212dc36302ae3de43058191039a042c0868f6d00f60cfc19d801f1c4e022400a89c904b60d0c3a0920f208203ec7a185a4a0830d8c00f8be9261614b429985270c7e190c55f8967117e10627bcc25b068607341b18157021604347b68191003e3de419f818d00ba1d042c586b5208242d45f48459247a) (ReplayFast.packedGroup 6 0x6e60c7920f232906ae5e7802117620b5401a852f0432208c3bd81b3103a3054921923f17fd00860d58021184d06ae916818e80432f3c0108b7306c630845d08b9f17fe063c165863318320f0c18f8c11091e0ff460e413986c230841b182fd031e06e40d5920f02710d8e91e818e86c3063c1b0922d0af20bf434743618af20bf40c787030e222e2488d418f980a063c1de8c1885b735cc13e429b88b210520fbc06b00da00920c7c29b03ee023c5d882db180a0d8c1b0923f17d630540c78c2701ba15247e587c5103a0d94063921b27b50d9616a8bce85b730145ff8bcf16e60b2445e8c80853730140dc81ab06ce00845d08033179e2dcc14d854d03d21df43a88365184a12e45f98cbd122a070460282db076e306216dcc2106ce06ac0dc8365184a12e45f98021174230145e7854d053600cc5b981e90efa1d4448a8167024e2e7c5ff836306c20d341a885bd05b60aa4372896a86cb30145e7854d053600845d0803316e607a43bc881501ea0d8c1b3836106ca2fcc92f8c0d13b2486c7d643658a9a00cc0f4877d0f8e41143bc88150ea21dd47d08cbd06ca24522dec36306c248a21b2c1c11fb609345e289150b7a13ec38d907f0ed247e216dc52f05b60b0c1b2836706c22b3c57d883d15fd04960ed90750bee04945ee46958baa1a5221cce27087123fe6aa80c91dcd23f631f94b291f74c5408048bf92ca25a2358c6b11b8612742428f62917b301424a8c18914315140b94877824e040a176c2ed12850a262f5828890ab39044d541d59b2207541de8d8683ab35b40ea8213044a08646558c6f1af907560ea8d930ab236642ab8d971ada21dc6c583e907ea36346908c290c12215243bc1d51b26155c6cb8d6d02ea34842008d8d1b2614346c841d58aae365c6b683f107fa102c6c58d8d03aa34820fec63f03f90886167822124451d8e06d8633250906ce3be803505aa1d8a075c1b301d50a5e09388a082eb151c0ba41bd837a0a5a401c02117051c2e2a28fdc89e313c440143358e160cd2040c1a70101129e01084a685d71c34175411982322bf20afc15f17f1056e385815a8ba317447dc486f803e07bc297872917c5218e107852d03b6148c79d820890c3072c799485f88aa3852426c5511bd520d6721823c81d7069407544fd8d5613f23e8cd171389191e0ef8f16866b191c19a47b58ad221da040c1b701011dce2a888fe8e2b482c69b44cf8d3e13b4267470fa7e250fa368c3190d25074e3e482af0efe37b474f81d31a8917860f8829f1ca115c60228f988a633ba46fb8eb91d52148616881508973167c13b8f4111bd0e7625d84b90ae20e72232cdf71b1a3504290439781a64144125437f8c120dfa1c9c5fd086e0e5c2b48575072651147f243938e2a14c42fe8783017e10dc2b885691e5a14ac291839308ca0aa434983930e2a148c29585fd1e5a10dc2b88783017e14c423285df1b9111968dc84650bc10e4e2fe843707260e5c2b486288d8b39b471145318e2a17f43c181b7035210dc1c98571072e15a42ba8f2d0d8a1b4431485310a5a14ac291870f11aa1784154833f082623f411a8e6118b22ef40c889271ab91b462fe8437072e1c543628783017e0e4c2b885690aea3cb4314870f02ce06a40d885310a5a14ac2919135032a1b442f082a918b23f02387c03b0f4a1c3a38ac5fd086e0e5c2b485750f6a1c543b947b58bfa10dc1cb87a5086e0c64a1784148f4b00ec18c806e8ee7148c1c484148e332fd413e471580761c3e11a806e8e1308d47e946c58a460e2235bc90909ea26b2358cdc30915164e13984be82eb01d45c681750b2609cc4ec84f31f49185e13f8e448bdf142c02e41d58c1207522e4c8bd00dd166609393c88acf0fac7d344bd85863a8224dcc730205126611a855f272d122616a8150884711449d043a1836206a40ca437786ee3cfc79a437786ee3cac2438f2086ef3ddc2418f1c86bb0d7471e8ebc86bb12042468eea862b17ec71843078e5a1a4212fc3ef0b55063e6138487182900861838021180a097c18a8c27090e30540c78c66862b2f3c12f8c27004230b45ff8021180a0b2c14d8150860f00846168c0504be0a6c5e78c2717fe307424c83148537465409a8bec8043008412f83f5184e0e143858715037a1c0c66a8401081649dc6088783183a1afc4d640218e2a1c0c91c812704be309c5e787150e06189c6128401180a30b401c8bff0c660b2c01084051839097e12f829b18422e1c1e48c1885370a6c09a8c008537097c17e891e84bf1a2493686890082097ca0684bd18322fb42d4425f84be0d947bd922703660d840c68b8084bf097c344825f026a3e7a12fc52f03de08d45ca806b003e48b4602821304d62f3c0b6877b0f4a0d947bd8715037a1c4414d830704be51c421e82e981aa0ba212fc25f0a5d0c1e1f784230e2a06f43888863087e4834174d04929150a6e9168c05042609ac5e7816d0ef61e941b28f7b07f210142978715037a1e0c12fc58b135630dc1838c4684b737f46a882731dfd05ce0199180818f00dc63d409f8006423c909407180e2126c24a8ef480e336442468d9280a71724a6d4049839a0d8c0ab804929fe014c038809f02761c5c09e81fb0b621a0c34580c7039a055c1b185b128de3f4c327831d004e00ec15e833f06860a5c2cc8e830e11031e00f875f0bea)) (q (ReplayFast.packedGroup 6 0x119a1afc02106bd087e010821e837f00840df40eb8042093c33880eb116d0e3622a93ac83e300845de8e048177110c3968fb50c4a514c2c580bb03e2189439694530b1650141c68a370bde16921c6c0bb0c4a1cb43138fb5280a16f40e4858b14b615e43478a5f071a205c261878b0fb21f5c37886ef0f9a1fe425583cb0a22120452e468f8042007c2c390750be21cb42c5824f06a6192452e84c510a6290a2f7c3111c5916f60338ce483e34c7c1ad88c7288e07c4595884f164d07c60f88ae51fe62b820f8c5bd03e23fcc52d45bd94be07c60f88e588177189439686270bc63ed4a29897f133602ec2de931f06b6231ca23899f26a6264a2dec6250b16514c3968961280a38b44b083110b4b2f3480644438e5a3ed422884428adf015c3fa452f80420a343ae433584ea0cd21aac89109de13dc27c8b76866b01fca2492e30092464c8dc813e863f0b3c6cd42b580421dc41344263907e289a12dd2df00421c9c0dc801f0cc61984a7182fd06320c5c15a870726da413c5e68087063e08fc66d826326f64b9c1a98049001a00740878a450dce318c2d291dd04b630a42488e46863f0084a718317063206e439382b50e0e198c330801f209e2f34043936d05fa0c7c0248be9148a318c19a9455035e498c25d85a51d06200c8dc9042866b0bf400f8f551fde003c5ed88dd0e810c7e01094e3062e0c640dc8727056a1c1c3318661003e413c5e6808726da178c17e831f0e7e0d4c631845c863f06e4919831706320bf435d834d02ce318c5358a2712ba28c450f8a251442288c87f8723238a441c14f831f1bd90ad601094e31a6a23c204bc021012d0ace1888692837340e42a4802120720cd42f7811d288e421c1888673003e1c9c37288d50b7a18540dc93cb056a0acca218205045e0d345b68c031b510cd681c811d288e421c1888673066a0124159893d06ae24bc39386910ade007c373866326da21bc827900b08b2523219ac021023a511c8438311003e0d3c1a687270a06073419a81b100b20d5438386a70d9e22ec354852f0e023ca47e9941886ab00843938673003e18ac2af82910dd61c3c2fc874306a90cd6010872719360cd49ac45ef823a511c84383271efe4c442f79287069e073419a892e8bdf421c39781cf24221ec22dec31118761dbc2a4c35700920d3a297c02114122ad226bc3dd1f4d11961dd93fd1a1d103e01085ee87cf1c1449443ab804204c42db4363801a007415743318042073444f42af9896313a004c11d00110aa601085d50abe08ea147c0210b461b3c2838cdb138d086654a84f709d6013c7c68a9882b71bac3558ac6810f0084043809f02b637fc9dd84b90426426c73090bd026e04d410c8c55092a4cfc6408f050e6e18fc8cc828f126209f2147c0210972027c6ff808702b64eec10c8c550426426c73090bd092a320409a8737267e3c147818e811fa63d2c946878717490866010809f010e056c9dd84b90426426c73090bd026e04d401f940d0c9e31dc6b483fd08020fa46358ba51db212443a78cd71c1a1cda0adc09f0426426c85e815b1d8200fca0683ff1d9a0eac6b4415b8426426c0ad8c6b0432008413d8f4a843336f484d8e61217a12e424a809f1bfe00d41c387c90ea6021c7408135174a3c94869891482b7008484d82131cc20e147e990bd0972125404f8dff010e04d400f840f0dd23c9499f8c811e0a1cdc2aa82a902b618fc83a88f0813f027c25c82af174a00bc043821921360cc46358169051e3a0c643853b13a61afc90a83e6851f42f41ff828e86630ff414790bc855f42f404f8401051f0f0c6b4409f813e42f210cce4f0432378204fc3bd18a9021e010909b010e084c13a8f4a810f008425c8ba5005e426c73090bd010e0f9c24b804b0662027c13b92bb06360d8c1578b3518a9027e73090bd0972021c1f38497051e3d7404f8dff1e062ed474e409f805e125c643831708ca37b43b1809f055e1aec7ad4465843209cc69343e79c0634ec782436398f2426a198c0212136398402584d7064e0cc413b92ba866312e45d2802f051e021c7ae833106c63c1477791e110650d8e10c8e650332396a198ce03033237e2147c0870426426c73090bd026a335c6e88219077a0ec46f8942f1be5021e010909b1cc2012c09781370d0e1a0466d808706c624044ea8298810f008484d8e6100961a1c340852f19b60c5ca238137026a09dc14788ad06620cb4043919f0d8e0a6438388f706a206040ac815318d60f9ca6b86b708b21192147c02104ee426c730804b0d0e1a042978cdb003e0a3c38c8fcf29d609a49c388f10bfa10cc21784171aea444444c8414851f00840d8804b0d0e1a042978cdb062e04dc09a8251051e1a9447886cf0d7253ec1a8452f804200ec13a932913aa22b225cd09b1cc204d45ec8d9483ab07546ca441b87ba10fa1bcc3eb087d0d9e010854f0d0a19fc2c2873f27e2285a1b2c44f12f50d8e01088de86c33a0c7738d4b1bee39ec18fc0310a8e274a155c0450082106a154c0210552405a0dcd2ed283d06ae2a385411e05063e55d8f5282730de403a929e804314bc5e78021043206e46104021827230040108c270d122f3c0c78c2118320f0c60883e907fe10041fe8c0d184a2e840ba8c1c804330645e7802117620b542a58497035630840dc88590366305491f82ab17fd) (ReplayFast.packedGroup 6 0x16b4369874301ee083c04388ed12be293452082411469083e5e68573041e340449c45b58c461d0c2e085cd2729110e5fb862a813f027c22183430b6a400407b45b58a06122a221c34906962ac41a5809f238e1ecc3d380f703970d0c555829d20023fdc7c68ac0813f0d2c1a48a9112de0d0c00f81cb0372027a0e5c72706960d24548896f0a06471c3dd88010396007c37586ab17ee2a6454d845528d213ac54a409f8e4e471c3dc88210e4a28842d686d308862a6c22a92072156183453f8a930af2027c64b80610de1110e39385c10b9a24b49ca8bcd0886021a181ca9114420c0c0dc8a8c8b23174c4d5456d9cce363ca05439d9e6a38641658f0e87370e741cd452189fa1cb4331801f1ae10bb617686b70ca113f6203840d024e1cb440641838aa2171429c405f80be005c020817703061e2a26ec24f291512de81e84e487cb1b2c233437d9fb2021a1b6c5550dae171c2b6853886a700f4a1842e38d72043471342e1a54a012496d42a38c7a3162129c2150a4108ae5e487d50e1507d635f848f05c10796895936b25c905fe01a92d68213007c7eb82530211021601d817f0b6d014e60d8053010a0b0c4248da282f7007c0058015023605ec3b0414d803e043409583308227073400f81b700a202fc66c4111803e01b4035833082133e3c0df40eb9302042417e831715c6071c1b5898102120c6451d8ad306222b5418b8ae305fa23443dd88010eb6111c576811102262bcc39680a508a21fac39284c315de03ac4f094bf1f0e2bc2089c7b910421edc3d0878500ce114c2bf87230c1a435c308822b0452151c0d080b10dee16440f282e302260a8c0fa41119302042418b8ae3063228ec3dd875b088e2bb43dc88210bc617d457984530afe1e02084d03915c6042457a871f1302071c0888a3b00ce05342bc835306da1edc3dd8ad30f0a1d6c1158229088e07bc576944706ce0dec49b8fd3057a065a1bdc31d0cda0c1a1b3c67f21ba1544342863b103e087a1a9c11115c6237c51d414d822204245698ae314760c140a68f9d15e615fc758414d8d264ddca24904b0dfa19cc3368bcd276232fca7693188213044451d87270212538c825867311b904260a6872713022b8c0e3811114760b745698109060a2b541b587b70f761e843ad844715da0d4c348936d0d9e119a1a9c67115de4de445d414d82222b8c51d8a8703722b541818def03c22b4a088c4fd029a1c9c0888a8706fa2b5416e83e515c60dec25b85850b12130c8078aef15a609141a982ff06ce196449243e5930213f45798453029a1c9c0888a8706fa2b5416e81cf06920cf44f08ad315b2025486884ef053e13a457886ab13760f942da8d5b1ab2130c22c8aef22ea231c1278671085613722dac0ad00762b2a25bd50913010dee4c0845111822bbc26184b715a505360888a8709fa2bcc0a6903915c505364c081c915ea114488b89e10b6a3df4578837b05ba053489686af1e52412a27ec98108a2162c8898ae3275a130c7ce867115dd044616e84fd15e6162c0888f9c89fb40e44c08ae306fa2b5427e91f105fe2b4a27ec98108a6181457182dd09862bbc463824f0ce22b4c17f8873107e0e5444088f113c244542778af515e21c9c2ef94e305064db427e48f1823e073419889d120290df681c8ae306fa2bcc8438673130223c44f080490dba0e342618aee91e3260488a941b221a2bd457684e909de1c9c578869121c2540a46fc30515a523765e680868e8317342e0874091ab022406a414d95ea2bb42da814c917b140c97048bb86822b6245bcdfb1df2353c77a81751da91ac6119805c8917122c3588d051b3122ce40a8fde86470524191487395c62bcc57688731301122e358848b1b32120c6e048b18ee246d2456c98b16362c24a088b128d8b22b45d544c7975e131c36248af915e08541118e70915b22b410a82231a7122be724821d1bbd22b6699821d1a451db638d876c8043008445742ed80420bb234ac0210d2922ae01088ac913f00847b6408980420222448c0211e191dc6010877090df008467148538042252a427c0211e95168601085a0909b0084459483380423fd2411c0211f15107e010841e84bb008412e433380420cca40bc0211649204601088b081d3008407443f780420fda3ecc0211b5d05ee010817a8c1f008430747b18042259a3c7c021156919d601086748f1700845fd40818042020225ac02109691e1e0108c0e86a700841a94773804221323b7c02119351da601089468ec700843b94659804219620c5c02103151d760108a168eaf008466d475580422fba3a9c0211a611d3e0108be08e87008446a461f8042187a3a0c02117391cfe0108b848e27008445546e180421b82388c02115891c0e01089028e0300844a046f1804224aa377c02111e11b0e01089428d73008445b44b1804212c235bc0210f1d045e010811689fb008427e4079804201e2353c0210eb915b6010856c8097008402546a580421d5a347c0210ea9194601087428c9f008439f426180420982160c0210581190601087128c17008438045ef80421b0a2eac0210c81171601086a48b7b008432845b78042193a2d8c02110211696010860a8ac300842ea450b80421712284c0210b6d141e01085b0899b00842b044ab8042142a240c0210a11119e01085068887008426643cb8042))) (q (q (ReplayFast.packedGroup 6 0x140429585250b4611bc338848082ff072c13c809b06960d240bf87331aca249454a417f839607348b9415586960d241a18129039609e404d8f8d02a605540dc873282ab3aac6b28193152a2c6475789250992414c753415384f20d2c041801f0d020862094c1cb0696026c1a48279039a020c0948263037e05540a98717251a06f44808e83020e05fc6b2801f04331a2439c825a82ff0d2c04d834904f2073404181cb0252098c0df815502a61c5c94681bd12023a0c08386e702b2535c0b382191d5e1a240bf4155839a020c31c81cb0252098c38b876f01360d241a582790e0a1c3423381bf02a60564a6b815502ce1b9c130800b05663a0c13642b38e1a1c1437e87532609098604186e70e1a072c09481cd04c606fc0aa81530e2e09e41a582b31d062d14130939d051d0ace04186e7039a18e40e5812904c61c5c3b7809b06920d2c13c87050e1a119c0df815302b2535c0b3826d820e05fc10c86811ac905fe6c98dfd1dda3a6c0d582c902fd098e0d886e70329072e1a5809b04da043408581cd010606341708263068603d413c809b0696020c326801f06921b6c36781bd02f2072c2f18901037e39d417d8e831c4e041c15982d715222a1455485e1153d0b5e84c87b3203e0b5c4b78a7f1526513c54642d7a1321edc3ce82d705b20cc414f8a83186225ca198d0990f66407c3928aa112e22a042258e0b042e18d2159c1071442289c5118a2521321e6c9744263821a020c0c683430696026c136810b039a09e400f83490d761bf4382870d08ce188c0bc81bf015e3f5c71384b504c2021c7418c6312ba28ac5138a31143e28a40838263104e13ac51c80771b9a47146e9842084db04b413642a98d12021a13cc6e5010509b6095805c82ff03740bf409b81061b9404d41bd8db61b3c10f415b831a4772094c6e725ed026e18c809a813f027c5b78df0813f00e401a8d868137026c0c681cd0c360acc04dc50301360c64088409b863205e404186cf0216140c0e6801f01361c34233809f0479026e0bc80830d9e1b6c086850305c2042c0e6801f2216087c04d809fa42a1a940448418813708f440b85510bf63472041c34b0a0604a42e9809b037a020c4478129068644fc04f821302ce09b41f9840d1d960ffc0ad426d8136020c6f381bd111e04a41a1913f013e3b2c10981670222101c13c4129803e027c0de8330813704a41548343031a020c04d86bb02ce116420b9053190609b2094c2a9030a05e404f81bd25c241c4041836506c2205c119823d0ad614c405f8c030ee20f8421f8129073d14c604f81bd01060aa48388365003e44d21b0c01f226a02fc2d242a986860aa404181bd013e007c1b0913f003e1c34601913506cb06140bc8891040a205a154c343010644fc04d81bd013e084c00f816706ca0aa41198235241e31d4484827886cb026c22c42a98b8e1b7c0bc81850da61f644d4870084f314c41f9840d02b5026e04f87290b164d7493c408386960d0c28181bd013e007c198809f010609e44768203013509e60de8abe822307340ca92f703620444834409b813606f404f801f11da3ea410081b1036e02f437c8da900da1b7c674868f11b221ea041c1cd0a0606f404f801f0b3e09e40418b3f032a169436986df047a0aa450e884c8137073428181bd013e007c08e9189013619dc33d877120e20d0c9cd92ba86c301343a143318e4e276a181c45106c90ace00f80a70ea90a466c68eb9091237da136ca0d06c109060868330837b0c6404f415ba17e3ba46fb8d4b1da6152c4ec4107860606e47a78a2705fe288a041c0832575027e0ad8abf020e0d2c04f801f02b61c3437f8707030a05e40de81b717e2072c085810d1c4e39d445292de83970a4425a41bd813e061420f415b820e1d0c00f804c820f0d2c04f818d020e0d0c0c2815b1d06107c085810d025a3f5c7a6415b813e06448388185020e0d2c00f834902b628ac55891c70f66407c3d381cb083e042c086812d1fae389c0758ab9210607bc17d8d3c82b7027c0c8834b20e2007c393943f02b62fdc63e923d04b5041e3938107013e0644970907106860d2c00f83490f1e1bac35581bd0606442c5fb82451e9e38a464841bd8696027c1a18191020e4b843c786eb0d562b1c75781970431041e04f819120e20d0c0c6834b1d06414c6bc923d0831027e39381070a060d2c04f86eb04820d2c0de801f109e18da120d2f71d0607344584107820e1b7c36985612792041c36985c110dd06f61a58107013e0d0c0e682410e4e1a0c0dc826d037a04ec87d9043292e1da41598e830aba50d467042b3a60a01fc28192f6837b213c0f98e83037a4c12136d00516c5090636993cb0955041e39382b3020d083e07b82e7111d041e1a5820f0e1a090408384fd04b5041e1a582410dd2083c383809f06861aec0b3826d0ae614fc37893110056005c5d38f25186a0ae429e849d01ee041c7ca4573813e0d0c1a58349010e07340ca8159065244a4328426da5ee37f46a8826d1cfe07344804241917a083e04f83430696007c1a4868f0b6a083c12086d50d561aa42b980870b9a0a54328c0f71486290452590d5146917363828989037a0a622b9c09f06860d2c2b98e83039a2d122b9c34b0686027c07b818902fa4b8c36190b5088a29aa120c34b0686027c00f85b5041e140c375420f8d1e) (ReplayFast.packedGroup 6 0x30f444088d50f0514c6204852a89ab1354297d23d0a5704d461c44d589aa147e91e8eb889ab02747748df71d520b440738ee109260f960a88c81042638b45cd826b1112433c01e856b108616ba04ec0e70c7a1a2426a85511d523b4c3cc83e51dce37dc20582dd1a96222474a82c301390f9661c83a3007a4c7c00f8f12812f19842ec85c7003e371429c809707ca15da285ccd30879140608e931c89e7021c42a8e3289af4ab41dd44c985fa0ccc70741cb803e413c0e544bd80aa0f5c25ac0c121ed112e8129186884316ec2b594bd045e10842b594bd045e16ec09f444989ae1162210d23d0cbd107e2248cc4864b15941924417a5ee41721f3c3fd1d350e6e929852f1a590d86216839a8687087c195860a86670b4425e4307a30e08ca16cc81f086d074e3a8903702d223ea09dc31b013e369c6178c2901de074c1c340c18206049ca2980190b0e160c2c5872d0bee007c1838b650e9e1a0c34484ab0ebe4eac1a189330b4e0ccc6b382d90baa09ac81c8351039a04ec37c80c1083d04ee0e68b650276483c7c0434386220c1e0818587024e1cb42fb801f068619cc221862b060e18ec33243438206161c2c1858b0bee007c499876301f624b412a8361200a172433c829882071cb42fb90930b86007c1a181030e5a173c30f8a7a872f07241cb438f98de021a17bd35505ed0dfe2cb822504de0dfa1b2c6e108310d8639685870b06103c49983e70b4e0b621a1c7410e710cc634081bd0cc2198c82743258ad2158420d9034862b1b3436c821e85f7069440d42e1839e047464542dd808a18fc96d85032965060e3fc87ff0f4e1d64192819d01a505862b384588153007c08f9015209204f402b81f301a9017e9d68ab680330064054840100be3d1a00cc0a90032213c27e872d280e424c18c81b9093102a600c858b0802017c4278e12803313f4396801f01562f7c0b086190032060c33f872d099613341c7401982c218642c580a3015202ac1f78457080a1cb416e87f50b923f3c1708691003222aa170c4fd0b0e09d441d42dd8b1613f416e82e10ce61a0c178cfa304150b86396801f0b0e2f7c449875f071d0b762c584fd0e5a007c2c38bdf11260b743af869104ea24cc185835085bb161c00f93cf04aa20ea0b0c161063213f40a04161803e13f45ef872d0c4617c420294070e1e1fbc36380a3015202ac200805f02c2377404389bf269e16a46324161803e13f45ef872d0c4617c420294070e1e028c05480ab00be3e441888f5703a226fc5d9411780e2361c2488ebc80bf0fbc08b845728c6058429082dd05e2007c02f840508ae0b8416e946302c214841788b8b046e26fc77a42dd88ae518c105931f05b90bc602b87a480bf073405380a102764ddc02f913485c3115ca3183ef0802045c0b082dd063215bc9de42dd9f3a53b410541618d124c7c105411788ae518c396801f0cba160c2c38619263e058408b9483041619d425586b328650b665bd826685af1a9c4a242c180a210fa10cc27d067e0644a7b41a786a2301c1ab415b82b6477208bc1af034e06dc10c8116857f3c1c1378e8485671dec28f8fd485633a0c4bb42a7803e0d3c1f3930a851f1f942dc4279806a09e2121c24309f213bc4db427990b21df481b87750fc20b5490e949b09e63f1a136c50b1a05098e60382c084c309ac40188888433115ca3e415b84d6056c8c9855c81b33a3c75d8e5501b23ada106c07f2371077e11f85ad04de21120e5cdc51f9d054e00e82b104d1048610c81cb0dca083409081df0c7e198c36d86cf043218ac6e286e702a6106210cc6630dce1b3c372863f057a003c7cd923306821b6c00b8fef263a52c4411833d064e26ec7bd8081024208641538847009e2a8c4bc8ac1152a2ac417f84ef08a220fa10cc01d1fa2119c377931911de357c6328db1059e05a44f58f61009d054e37386db0c7e0afca818152841b18fc1068219057d08361068219801e44f2106c63f057a072e1a081b8824318fc040812106822f6c0dc82bc82ff0c3c11941558aa215842c6412182fe020431f82bf02aa0fbc2008bdb04ea18fc15f801705761b6c3678fd30396048441993170d123d1a0e5c6db0d9e18fc0ef8e3f062a17fc7d38539212a1162090c63f057e0aec0908017126a157c106417f8c7e0aec0bf830d114505fe0aa863f057605fc0e582f1037a077c9b6845883970c3411a417f810218fc15f815507de2f6c13a82bb03be154450a81bd1b8a11620aac0810c7e0afc5ed827504d60aec80086e703be1aec0aa855907ea28540de8dc520ea50d44d58df71da63b7c7718ee71cf606ac7d741558c7e0afc00e86e72a060aec0ef84110db61b3c315936d1a91054e00e8d488253007c83a409b84fe0b748274083814e04f2040c34b010602041a181b924650206094834b003e0d0c040809b25c614ac29285a30901026e040809b099a020c00f81bd0be64fc204dc1550252072c13c809b0696020c1a481931c2e05fc0a982611ac905fe083807116f9054e0bf8153152105fe130892482a7418c54d408181060d0c094809b06960204971884f051d02063868705025209e4041801f02a602042ac83f50b563fb2040c1290326020c31c8155039607342b68081027905561a181290696020c0aa821902fe098634086890a42096a10cc0830c7a0d2c00f905325c6)) (q (ReplayFast.packedGroup 6 0x1a1406182e91bce1a2c22c872f088203842b59005279206e420c826b084a098c46384c324f50ba602b86ff0d16036422c80c3054e1914342920f088213a41f5843f0ad2378c34586850c8a1cbc39386ff06a2038480290f9220606e2070d44701c10a9e17d864503761ae41f5948b087d098e6e38f6b1c764cfc7a241438a12191202bc0d908b2015c0aa86cf06cd015e06c831d1fa6483c22080570186050c17e8311062e0af415380f7191a098c27488c709b21062153c2fd08b2110421288c701ee098e58b8b0902bb130c99141438186015c06c845919263f4c220801f0c8a06b407d8abf0d22148c2a7862b103253b421f83d507d60f740dd870f06aa0e744c58b1b163227ac58e81c10e42532a02bc0d9063a3f4c9078143026a015c12283eb1399050e64c8ef31bce231c1228475026e12c2070c88f0e66323206cc58b01b20c5c188812703e63f4c907801f018203842fa85f10c323f3c26d88aa81c31a0c2c385830e5a12ac3a78aa51032454413e82a681b3162c07081b9200a036417d864503e63f4c907801f207203040ae81270b0e160c396881904c64c143b181431bc604ec7524263854e02045c0415d8b0e160c38385f1157e4dec9f881992615038690780e10bea4fac30c83a281c3049c13e85870b1612f4a23826b01b23f4c90785830e5a1d8c131837b048a326475240d98b16030e7e9803d00de22440874057826a00f403780571c9a06ca02bc03d00de014409a8459082605ec7fd4031803e10e2013c02713ae009c66080291a49009e061803102ba03840728e2501c6015c09885a5085e10b4062802701b210c42de870881b3007c1cf8fd2804f00c409880e101ca389407380e3004e1a4c38890971fa6084c62b8b9901b23a8a0aec01f0062009c71385a502f2043a091c3df087d0136393804d043d04669bb9396818704d401840578062009c0618135024604642a8814d00ae10f4035881e829b16940a680e3021d046609a801f29aa10c43c1843d2496022402b94ed0231048e349801f026a2afc3c1843d0112015ca7682e88233035482440c3803e00c401381b1035202fc0618e270b6e227406a8135024604641c9815d092e1a4c2c2858907be06b47e28538892f030c01381a9036216dc018801f017e035409a8e27113a0464091839302ba10cc84380c5073e4e5c218c5230a5a19bc7c9439f8b0a1dca0aec01f0062009c21b870729aa2afc2fc815d247a1cd4a704393818610c41c9839e806300c46b6802f1a49123e4648356806300d40188d20873b13241ce418fa45e063c9a743e5802a002c3fb93290a0d0f8638f91370d450c865068e41010e321217cc14923510bae1648caa85bb47546ee843c8583151c28e42ad87fe006a151c319285d0a4618c8fd284c3483c64a42478d7e127458e41b380ae0b0206fc0a12269027622c83e1087d00b60dc8bdb1ea9006e00d8ee51dc202740168ee9242a037a0ccc63f02421992082c12111f9006e00d80df241e066409f40df9bee00b477483b90aa230e400d8d8d1d7200dc6d28ee103663aa444180df1f7e041496a80db1dbe3a547f783a329ea522c25982f903fb08bc25e41b38772066601686891dd1037e3bd80df042612f45cd402d805a30e401683b90332084c0168eb91bee006c6c683a30ad215bc99f859911110666016801b1b1a3b8424b829082ff09ac0dc402d9dc200b40bf920f033250bc4864199803636346fb82d50a963b8424b8213061e21643bd81b3103a3b7c90994c282ff00b43268151a41e1a4a016c01b027e3b8400d8d8d1bee33941e48ee50aa6152c16a8497005a40341d9885924463b1c0d980d701b615a476f8e951fde40049aa82eb0d1605fc2658c92805b3b8400d8d8d1bee152c16a8035092e066476f87891d2a036c43a92128037006c01686931dc23b9409a809d87923392016d22d0772006e770809d1dbe006c23d851e8037027476f8df700363b8c2978ea902a207f477486310a9600b432d8ce5105a00f4907877f1d72037c1d18213281907f66fb809d1dbe3b840fe8e9504c23ae41238ec7077e137467242618aa2485a0fecdf700363b8c2978ea902a20b7407286e307ca3ae20a8c2d105863ba474a855103f9006e1308689003630e47548261003602746fb815105863a547bd8fc31b59054600d8eb9013a3b7c6fb946d02a222247f090ce82a3049c130855100363ae46fb84d502a109866fb801b1d72027476f8ee90c62098475482d10641098609a8c390037027476f8df71dc2006c093922d1dd2483c3188ce5005a3aa473583b31d8d00b62a582d1243e408a00dc01b245a3ba200dc09d1dbe37dc77386bf0c9a483c67285351d5200b415186050b1621fc13085190036403415682e701ca2f743d842a3813a3b7c6fb920f19ca14d47548ee107663b1c18c8de4813b37dc770809d1dc60a8c773852f1d5214c429e8ee9091e1afc28d882b0f8e147c01c88308a7b02747718ee10aa214f4246853e8a7b37dc29782a30a7a3b9a29fd2171d7114f62a8863d1d5214c40738c9d11c243746a5867f0e4e1aec04081bd0d9e43ac34a810f26da4c24827858f0c0514c616882c31dd23a5431e812121b90a8e770854f054604d490b93d0854748f42a782a30a79135610983d71735027604e84d50a9e1024298853d803e30e41d18057263e) (q (ReplayFast.packedGroup 6 0x29645378e29098a5144526435d86ce02a6526835d14de02a453a84c112d20e0453e871d0fe6194c1bd8a792346116c88886f507aa0f743ed8a6887030d7453780a914ea130427b833d07250d7653780a914ea130427b8a59149a03f41ae903914c502a61c086710752073c05443a994de13dc1c9d06d14c50e062628a6e86f731243f384a086e302240dd417189f205c21b3c081138507e60e184ef03f10d96336864a86bb420480d908486a717a439087da869304cc30742e38846006a169c01f0d061d7a010c02123710b464bb801a859b0224a4a42c5909e015a15ac2d324110a3e18e8380848317ac71c422392aa13bc4d8414781ca0224087405f8606051c5648ac30982017c0a38ac91586088c02784c106760d2454d8aad28a22b32111c223159a25ec0e08ac3028e2b2427b84c10a221fec80c824115364d7c19e8aac8483051c56484c100bd088e8a387ff0eb21fec80c87fd0fd21fb40a38ac91586130427d897b038206e45538a9b0f2a03f43299033094606741d480d2828f2b0c0a3804f09ee40e455b82410445051e0408acd028e13d4561414795862b3415a804f12f6129418184c515361c740e485170ff620a480c87fd0fd2032c07e86530942051c36482f50d361a74a5684690a8a0a3a054c8c7062e02a215ac27105fa088c18b8ab684e307340448790848306e455382ff1535088e181883e8323185443b4185859a0b141688222810702240e6801f010505e60248081069d04b622d824e8237204c21181e112ed043627e80190c49042e3e8818482133e240434089847602242eb823b021204b2044c109047604b40e68089021a05e42db810b25560d4c0df86b902362c52096c18d04f9042611d810b021a07340968179021104b61388191031a08ec13b824100920734171812d1bb20ad2171c10d052f425c34942718322063411d8277245a090602494f6847701240409039069d037e093943081130c641718089288a08f4095835c8113012417181cd0da210c4a6a92a5210e09c414b823b23fa007c035812b242a037c89a824101121e7c20a4297839a0b8c21880490da24a94843827101025124085810d003e08ec14b806b02560d4c12042718b7a3f9c1084029805209c21aec01f1d0d0b8e1ae801f02160434713858b13560b8c00d435d85c605e42c5810b021a0f2c0e6889f0b621da4980816286a7007c713816285c705e40e6801f021604342c584591c4e06fc171811b0b4a425c58a413b893e04ea15fc2bf1c0509e624182788227044c10d41e384d6078a138c27113a50bce0e4885e85d30ccc68d42d3823a0bca0eec1dd10210b1e2ed83f684470b1c1698d6e843b36141748223043a35aa174cd7b042a35fa162cd991d420b1416642df8bbe096a121c24308a628620b8c2df228e06740b887fa855702cc09c429b9c82021a136c3c519d5095603f936e84330d3c040834c82ef22cc3bc40a1815602843b081cd02ee1ddc44f41ff86ba3bb477a847b1d7d06166858d091a19058e22c82628023133438c400f82c601146b981ff008a0104008827d001e086412a81850ab61cbc1744185843201040078163030a0c5c69542639356006a0c2c2190182058c020804502f206440c282ab0832098c22c842916ca06fa10cc00f02c6010413e8045001a002ca75821906a60e4c25582690f2e2194096813307960dec219842f0829098e02280410556106430c842708b1086602080450431003e0b181ff008209f41a0800d008a00f4131825500221c9c2ad826d0e4e0204007800d053612ac355880902ca03141e5429b8c020a0c97a426d802201140ff8727008209f4006803d02c6098c12a855b018209b4300829a84db1a0c1b2426384fa1c641c9943083ff058c099812d021a01140208011001a002c07a8d7306321a2481c827d0eae07fca7582b50e321bbc432837b037e10bc21a826283ff0cc46954163a07201040b1827d03fe095401e826d0466043411e8d2b0b1222d20ffc1ff007a09b411e82330ad6002c843821083ff00f413682330082058c007800d180e0ae468181ff06e109b601e800b08720744884945906ce00f421c81d100164424a2c804102c609f478a90f7001e0434695908704da340c394831c887310e41a94475933241ca21cc04102c609f401e800b08723c5423a44979d96006a23ac20b1c9910e6020816304fa00f4022800f001611d424b831d1a0612c486e84970af2065c5268c391c2610e422090550e5e467c5218827146912c6005908728b1125e25a820a88eb01040b1803d008a002c13e872708732c5470982450ad21d8a0b1c163008a00f41a98127073b13647094163821a00441a9854f007a08cc2b585df042609ac022903d02c60e7420183ed18ea1f4c1efc3551a3d0e7601e80451871058e1a9803d0a9e341c81c8011046615ac2e593950bbe1dcc435910b17462874300845902c50d4e02283528727168c2d384aa86f709f41bd8350832f065c1998ddb1c050dee695832d865a234c0df43718a66302a1b3c1cf06e10ba60868d2a82c7026c17481910a0a0d440b19047157d0ba60228041001a3c444dd8a0b021a0d42153c01f1fa607cc1d542638622082413180a52099098e25c80e19c52006a02bc0570dfe1a2c06c845901860a9c17d87270df60ba407090ed06a9038602b80d9241e) (ReplayFast.packedGroup 6 0x1a4c9168559071204fa19dc553242e0cea1a6c3fd00350cee130813e862728145878b3d165e465c5ae4301a7562212178cd2b06ad0bb604484a880e701cc8bf824c85c3003c44e42df8e624c7a16cc0e7049d04460448110809b1c9c02642d78036065c76542b18586368a105c5eb016a11541cb41f1a7ce35b20f6c1c7038625620f0c6f518a5059665782c919e500462a885690b1a186416b820a801b162c00680c10ad6049c0f681e122d643dc00a8fa3003e161c9cc8895125e19cc008840b02c907b600f93f10be2073a0f0c58b001a030400f85872732078420785f727d24b640b241e1a02203620b2c58b175239a4687400d824e03043948627003e4e642c185870102049c00680c10e52162c2fa85f10bee4fc40d6870f081630e40f98fd3004204dc7e783410506059438941cf803e4e6423341bd9fd607b2006c0c1003e1ca42c581bd00f23ed431385f10be64fc4141800d082a4bd400a81f320aa343a006c7290c4e17c443f86971f6a425c006801104ca0ac400d41bd8ba6030400f87290c4e17c42f993f101821ca43138fb50b160a0c0de920f0e523ed48848813003506f6105841503e64bd2060c61d0c32007c394858b0032110c060874f00ae0bc20bed36d037905768c18162809b2afc34880fb009a41c2041d039010607845bc408393662d4c0be80a90106284c0e08b1b060a0dac3dd875b088e2d9c0e781f116ea1aac0ae845116e21efc393867101d6180410f41f19366020c50981c116a605f458d80a9060a0dac3dd880108a207e20f0c9b30106284c0e08b5302fa2c6c054830506d607843dd41cf936605f403380a882fb073c0be8b52839f07c45bc8083039e284a0f8c083142626cc0f8805f05b205c20f8c17d16a607c41a38b7883e305f45a982d90106284c4d9893b127e0ce416e8b4282fb26cc00f817d16e2081c5bc871f03e21eeca0e41f1803e081c5bc81e19002020c50982d9228d05f64d9872502fa1eec40081df898647ba0bed41d13650576228815c81a31dc413e4083936603445a981c701022de438f82d9010613a47fe851481a302045bc871d1366072416c8b1b01060d1402484e9037213fc5a1851516662dd43fc87a72355020e04181f116a602045bc808906762d0c1a2805f05b226cc0e4934d16ea47cc2768f7d0ff21e9c0ef90fc810707c45a98b1b068a017c04180a903c202045bc808906762d0c16c89b30392073400f808f02fa029c0df80af01a21d643ff91f316ea0b8459989bb1151020e0f88b5301120c4c041811083e31c9404489b301020b640f882df16ea2d9c9a680b7011e480216fc0810e4a02244d9801f03e22dd49a6808f014e1d5488380c501d507c65bc89b3039247cc40287bd06dd073e16c8b1b039e26cc1a3833d1686052418b81b916660a7c43e805f0152019c0f08301139e07c407a87df01d233c216ec1710bd90b6622889b28537022482e427b8dda1bd43084209837a0d420c4c01b01ee108a0afd0df21ea0d320abc0890ae1037e2aa838880f30c640ab90390bae01e406f8135026e006c2e9815f06ad055e03c82ad0286006a03cc2d908820b7410485cf0b860b642208949125a40e403c827b0412174c1ab407985360b64409827b041201e40ab8087088206242098c6f01bd06260c482ec82af055c10c40798302082413d82df0ba622ac03c42df83524dfc2db80de8537110416c8d4304130b6422089ab1c52082414d42dd87e60ee216cc4410a9e049c4d581eb04130fcc104427b8ba211046b985d707e626ac7148e4103d6021a104c4410772049c26c81430745081e3938319118e093c0408245118218f4331839f1b8a4fac8108ffb027d07ee08f82cc83b7022431741bb8c0e1af44074191994e016206fc5d300f301e481c835680f301e42eb81cd01be40e42e9815f037606441d641bba07207342e981ba80f3175c0e680df2072174c0af81270632175c0e680df03b601e48d7862883b7006c2e785c30362055c57b8945010e204ca3e83f30775057e203840302bd06ee206840902bf401c0ca40df82be0ffc06f415f824e135a02cc20900b20b720a1c1bb028635cc3a2815f09b2021c2ba91d511ca25120afc14303760fb42038e1300ae0c440438e2b08b1050e0dd8407040e172c2ee815f0286021c02b827a828706ec10385cb0bba057c0ed83d729aa116466981b1035202fc10d8fd30285057e26c815f010d06ee0b181fb037650c426c827ba796086c66941bb803e07ec10385df04d60fb4203840300ae3f4c0f9904b29aa06cc012803d05f601c40dd84e507bd081e1f68407080640e402e80572096535400f8fd303e6058c02681b3004a00f40dd835683f7101c81c8d7303f6015c0b18f7529da10b416f88ab0f460d3a0fdc39d286107ae26c82d882bf47547c49187040e3f0a08bcdc519a63182046c72f035901c603881171d7d008e34485510b161b9433f86850c9e1d74435801f1e5218ec1d4808d20ca007c2c58eb50b0a0d440af802303ed023600f827b0b163ad42c28089039a07ac0dd808d03f50ea62c586e50d0a19fc327801f1e5218ec344855110d60ea475a83f720ca0d421fbd03d066d0ea60448766860f522c1834393816e17a41cb4381811216721bdc3f5080210da1b3c43d07de10fa1aeccab19ba0b2466040a986ba29f405489c30092))))) (q (q (q (ReplayFast.packedGroup 6 0x6b600f81ac8663007c198436d803e0db2004c01f00110eae00f83aa87ff007c42043fb803e1ad21fbc01f11f10b1e00f82c687e7007c78543f1803e256a1f0c01f18c10f5e00f874e8797007c39f43bb803e1d821d6c01f11010ea600f93e081ab007c06a43a7803e3ca21d0c01f275d0e7600f93948733007c6e24381803e14221b9c01f090109be00f8f8e804b007c01241bd84de06f429441b58e5a358201bc03702023efc3e281b510623c0a091c01f272a53b4091436f824e47f2042d48b01090d6673c8f1905aa40721a7c34f080a0034154434f801a049c00c85210c4250fa0d0c0af034212ba1a4c1270fdd0ad627b80ea84cf01e41f684b6843b398c73286bf1cbd05067818f050d7e3bf2081c0330a8a01d4a35924718663f747d6869f0382052c3b64027824e009a053c0e7070102866f983b11bfd02168c3823480a7014c2c581270281014e02980a1014e021409380810e5a3f4c0f981cd003e02ac352826301b252a40819215289253bc20c4103815603641a4408596d2041a029c1cd010a3f4c39680d90092014c946826680a71cb40e6808501b252a41b788c7014e014c84387e3069e13fc7e984710142022406c80a702ce049c08182b5119e131c362821d115e0e9c24a8c810e7a38da029c4ff1fa6073404280d906de231c238872d069e01240448359251a421c02990390e650d667e9818504cf507c30540a783e602240e6801f05f6191409e87610a0e23c405392f7007e140c27f872d01b201243c39318814302841ac82670731028605082670693049c4ab40a1a42a0e741b98fd307423d54133872d29520dbc463834901420e9c6df87e2874f131c1d38bac8743030c1cec34904ce08d21ccc12723c10dce1a48267024e33421acc26702190d26133810d024e3a0c13581b90e5a099c093940706921c52133c35901b104ee1358e83185e30a4077813b04cd0d662c5820d84d6213a050c26b06b200ec00f80a1041a049c492436fa9da3e721acc12710ad0d2609387a90b16501c24c43218e5a2e2217bc689027d0bb6093862685c713fc13142bda33e058a154c1270c490a767b7812780f2049c1fd42978112105a131c0892699090e22094c6844f0b3c0b4849d0b0221620f5d1870aea112c69682f70975009e22082270b2210241f985c70bbe0c0c131923d003e155c0f58f290c5a008c03c82130876103435d8243004e19249a2888f174e245c61a848b0cae222a131c3f30aae01e41c48441047a13cc714422787e611042ab8079255a3e6c1c48243001626ac11385cb04c617f49aa824f0fbe3c9a131c079088226ac3ef8782844f0c0c1f9855704d61024113840d26b611044d58783255a0e82113c26b003e1104131822713561024634855728124d6c1f988b90f06466c3da81b7272652c2113c26b0812155ca04935b07e6110411383552336254a113d2ab081201e401f8227047a38a2131d2ad04870ffc131824305c60fcc2ab947d071201e43ef426387fe006c765824380f20a5c12182630aae0e241ff884b047a0744714426384c60a5e9168079032d098e1218079030a008c37293772791090e09382ad0486055c22094c71292007c2ab8669245a192c97c8399227602241ab424380f21104a63872d17120d741e3873683970af450d8c8e81db016409981ba80b30d3c18b80590112062403c922d03963224a1f835705da055c6cf8135063203b484382430036116420083e910ca38ac1e58087116e10b45dd42439c52090c1b941cba47a01620e3d3ed18e501661a7831900b211641f481c71bca4fb41a4843e838f0d3c18c831700b21164076908707d238ac8cf844105fa021c05481cb1b96290c4af8a35038e1c8c41e80b50792435a0e5c319210e0fa47158087003e03dc340853702fa226471a4059869e0c6407690870396006c24b81631c5203dc02c82a883970d3c18c80ed210e329c0b141bba45a011414b40ed854603b20a8cb930dd503b6a7f80ed0ab218fc0a88f55172e48cc704801d03960cac377415181da18fc280813c81db0544a7f8263031201e418c83171fde122c1a4818901061c847f7824f1376007c07680e90a5a149c024889510c20d5400d8d6308aa26c44da899d132a26bc89c83e1229e0d6433587bd0375098e14e8189003e110413194ff0642054417e8079062e03b407489bb1fde14b42938049049e122c44a808306aa3ffc430946924f634bc594415182a204fa190d4ff172d098e1a483190c8906261fe834f04c60c440c48049062b0ae494d82ba8313078c1318189069e0c641888079062a448c15d83f10816301c6d3832100350c561a78263062e01e420581a6854701140a34263803e0d3c131831505461cb403c81890c450c5634086870ab20c542e2944926ee14e2151c3fd05450d260d890fb007e16da151c2630546022400d921702ae3fec4d583f10a46093c48742a3869e125c1318dbb13560fc421b8783054643ea131c18918e615647cd83fd07e2078c0058045007e43ec373818929664d44793826285a302241a441e383120d3c03c88c283130d3c18c831100f21a242a983fd0816485c1b7881f27da17c42fb818903c60b4412bc88d04fa095c5df4397839a1ae43b4436f869e12ac1b783fd00f250121b7c34f241e154c90b90fb07fa0c6400f831d1bca3184131434f8676) (ReplayFast.packedGroup 6 0x13a4348866d0ce61a4c0068245050611bc0148ead10a2020c886815e80531144237808110c20034061808328d2443401487f916a22ac45848b290f4e0d048d58b3881870204430800d009a007c35d8ef302163d9c07a8f83018616940c38213074e02bc199858f1f4a138426280fe822f007c483409190c21a64355811709de052c7a8906d11b6261c46b8a3d1602019c28893cd03061fe43fd87ff0122024c3d387f120321d6419184d302de034c81f80db0b2e0f64059917c822f2634a848b0c8137025408b402993fe26745e590d0803f00a400f867f055900a600f80290d020ab2014c09b027e007c014868104b61a04198817d001e0b42014c6e7003e03b401486611182416c0ff409b8dce19843318727009a05ac38687070732026c09481a329aa0a542d084590821068e3738029026a01c4331838880b304dc02c416b8cc60e2401486e7034605ac09a807083471b9c014839f241e030c038416b8dce19843318f931182412c0e793e50cc60e2437381ff005103fe4a789e713da27bc11c851080ef06940d781b1027a190481e40298dce198c36787270052087c81c86710cde119c377862b03861984040812100ee1ccc07f813f00d6208c1c48dbe81ff03d482d8ffb01fe05ac5e582ff034505ae430816b133a0acc0af90190ff61144288416b85fe265459889f7221a330c121808282bf130c5a740ff89c60c0401e903c80ef020403b8ffb0d9e1c9c01486ef043e19c42338823245a4c6203bc6cf0e4e00a4377821f08ce198c09f86710cde01dc005803f13824c6203bc13f1f36492c98c40298cc619841cc86cf01fe40e404d8129010603ac2f180810d762184484872100ee057c7c28241107a25543dd87b30a7602d4901875b203e034c014828682bf4eb427484ef21b6432488087bb0f6614ec3ee901f0496088c4d3915d25020f540b5826b02bd092e86d87bb0eb643241e487be80ef19843318129010603fc2749039013603ac1cc8081133a2f2c5a38077188a4b941ea838b118e137a07fd0390cc2198c04d8129010603ac1cc85e312123ffc07f807703ae49c45a383b525c9070e81c8b09010227ac0e1898b0d9e198433187270d76007c0418f65221a436c27484ef0f761ecc3dc8b190fba407c41081cf043e05f42f1809b162622b471c824b01d6311404a853b02d640c20e7c67107c60e7200fc6610cc604a40e7801e85672d4463f89fe855f1c84111845505660abc0d142b393f652fc5a042af85f246ac50842ad82fa058a153c6890d61007e093801e836f483c190405b836e016a05dc12701750a569078b8884ef02241dd4267824e3eda128c1270c45081609387ac83fb049ca0341e3842613ca0e9c04d104900be01781d2832b1a2444b405b80b60d820c7cbd1083d062e33e818e8303151c7f182b321d503860708689014a0734044831900b206046f1818b01ee139c24b826b0589062e04490430329038605281cd06220c6402c80e08303012418881cd011203a415c829121f5053611b8e28821320e474240e181c204247ba40e18102152404080a51c520bf405580e1029a029422c81cd00b201342d488c7023e10b421281bf030210620a6c0490ac6372c70f94511c2102960a68193030201340e683190316036445585b70d8e02949bf418b829a078c0c080890316065687d83971c25062e04490fb0e5a0534a5481e30302062c35c8f371e8d053604481cd047602ac0ca814d0092013439686c704fa344431141eb88e60b320a6c049011240e40e682190156065406c90428287022409f4117829613bc9e6411189de4342072d0391561037e4c38453161d027622a891328790136026809d07fd025e01382ac809b049c03c81630dd2013433086cb06da025a05fc147032d027613580790bbe027405f8117241e084c011806d00d62afc07d80df08060fb42038c7502220fdc1ef40df8046049c0b1807900360fc416b8ecb01ca223a05fc09d00f21a4c06f83b900f21a4c04e81270bba172c1ce8143046a3dd404281eb0aea093c31e88e8813b049c03c813f01da50c403c813f024e03b461c8079022e008c07d8579027e022409380ed0bbe16b4201826718ea020c1aa90bb0a9e049c03c81170046161455f80bf0ce6221c102944722160d6c3b3821b001e0b84072814d013a0fcc0b1414d8812391205fc11700f2008c55f80fb0a9e049c05f814d0ece086c00780ed04a2109c62682af234e3a242368364829b153c0fe82770529045e2a7812700f2136418e8163054e045a05fc58500f2008c55f82c701f640e42a7842900da01ac2e583a9073a05341728431082e02fc1d682e106c910c6093850b082d0b9609380790c8a142c66989ab0b7e125a0a6c07929164c7c824846d1fde11ac1d6814d07e2061417284411ffe261a214c12700f21d9c10d80ed084e494c1194427824e334c68742a783621914153821a882f049c0b144098b964d521ffd0390a910cde2048d9484a30cfc1288ffb19d20ffc072833685770ae415d80171881104e0938bdf0ec609f2207c127001a400a149c2510525103622889a281c7022444e802501c64e0a204cdcf003506d604f8df11cee308c0de401f803e06d20bec01f02f90c0600f8300811b007c04641f7803e07da08bc01f022d081e00f8206809b007c026418f803e063a1cfc01f073d)) (q (ReplayFast.packedGroup 6 0x111200cc00b002e33b46cb8eb31df20efc1e483c507663b0c781801b1d9e0fa420083fd1bca15a476d8d551dfe084c03a8e010466089c05b932d1e0e1d8c74140179df2006470080171d86365c24a80211d663d7c16782151cc640140bf8c808043002c00c821303e6005c7618e010a9a365c02e8689062e03846498f07267e09ac010813a8033380400b8ec31b2e3be424a80191d66016402ec3bd1e05016634484891e0d006624a8280802f483c64a801580b2002e81c872d002a09442f9801501fe0294154844100164c6c5d488c7288e021c2fb870d002a03fc0528f9d05fa1172005c0150be603fc04d80150e0e03fc39680170e06002c89e8c72802f005415483fd014a18140938017117e00345d980c5137d005e00a80a5010e037c0e84015814a03fc2c3801901b2017430c801b102602ec211830501821a2407d93d7002a40844e54015814a006c4098e7927ae108c2f885f7002a0f147914015802e0054005801b0032049c7108c8312ee4e1c08740fb814a037e1888bdc8183029430c801b102617c42fb8019024e37bc884811b024a241406f405d8032036405280c110a60172060c0fb0182043416980e106a1043608680fb0182006406c85870e5a049c0d6814304b1043600c841281ff1cb413340b38166034a00cc0ff003202942b7810d241e0e8a085c27525a503fe00c810d286a30e207dc72d05d9037e6bb80a5814a006414e40a5840a0c6468380df0b1607f403580fb014a08d439681b919990296889858b014a3dd46db8a7706ad03ee06f858b069206dc889829d024e02941ab8729242a0ff424740df86de03ec093827d0be217d42c5834901be442c1938153251a1a4a07dc12704fa17d437f858b03fa126406fc12f00d604dc19693a4818b02940628473052d0316052829a818708447b9910a816f0b3c0f3409b9eea4c6ca18400799be00eca06800700ee0e1498c400799be015c0268cdf1fa601dc1c290110fea15bc028801908b20c741f7840506ce231c37f870720b205541bb8006812b028c5fe407780ee3a8a048c06f113626aa03bc26119bd01ce109920f071d00a635f82d50051014e29d817703d100a624e81808027007c3494009801227a45848091162213ec0098b0f0e36261c0e080290bd2113405b84c525fa066c04e40298026037c5838013161e261c0068b11001227a40398077228e2b443fc91d31f4e1fc422483d521e22c32009c0911622049c4c38f39001227a451e801b228e05c43fc87ff1522407c3ac801308ae2c1c81f806300ce290c2c580291a562b42014ce5d2105004e0478987015627a40098b0f069e115c58891bf160d004e05589e907de023c302801308b201cc7d34013930e2b448dd84f716110026009800900c60252009c0e1011207343c888368013014c58780e1005228f40448f39130e145c04e87fd0ffe02bc05a87ed0eb22b44067808f06e20bec0bd800909fe1ae457d8b0d1612004c585409581c2050a029c0e10112014c09f407380e60246006898680e727a45878b1100e601de4f4898708aa2c448a387ff10421fe480f84f90e423ce405a81d7286e47e41448063148615e472e407395a22c3c4c39117152211540ae8e3f114e2c02014c9870e3a2c44006c02906320c4403c80810186114403989bd13ea019c03b800d140a15fc3c6839313be27f4062860105323e240c8816117960242006c081003e1c9c00694a91f6227f47f98a00812327d44f4801f0e4e1bac0a886ad1d360a7c4fc407780f2045a039c727005201e400f828301861144040886100520c6418882fd003e01cc5278a4314c213bc03b8a5f1f62093c2bc800d08b602a46f486f5235901de27784c30a22026c3fe8a270f420d049bc8a5480e7030c228808110c200a4188801f00ce01cc5868b2d00ee13a436a809125be3ec4639866716ae3fcc2618b490a221ff43ff87ed0f421d643ca88cd01a60e2c5738567034102462bc800d09562d742f1927080ef2c3403c82fd003e1c9c83886eb25c21a3434c86ad07ae15e459d8b5d05f2082c1c987ab15ce2d243c280fa80e7019c39380c308a20204430802906320c4403c82fd003e13bc03b90710dd64b840a8868d0d321ab41eb85791d3601cc5878091235a04b47ac407383b2052c27790af0126025459188f3165e0a9485d81d714ce427c0c180b300e502560ec809309de0a7c1508b3d21764b74390909f0556314a03bc0290102218406184510296019c27790af012a0c4436a812900ee0d04085800d0956178c93880fe821700a4061814b01022184228806709de42bc04a80770252062403c801f0d763c7c08590bb25ba49c43908b9103c101de3938a91156201dc07e907b001a52a45574129818600a4188801f0e4e15e42bf8fb10216017c54f8ab329523022085c08110c20c441a0840f01ff0c4c04140fb8d8208a2061c02900f2007c061800d09364b7c220907109d23ffa061c08110c20bf41b587b30f4e1eec400831100f2007c39380770106113c41f84e90dd61a6435686ab055e27ac0fc8b1880ef007c061807701da14aa061c01f08b201dc0768135003e31d470994310daa10ac25540779bc6062441740298052018c00f87270d221a4c006804d01f61bac55f82450102062409f821b1ff634a44e0837908b100a600f804d0e4e03ec37580770312) (ReplayFast.packedGroup 6 0x2a7203fc1c500fa057427b9469100a1ef403f90392132002203fc2fd038a01f40ae84f728d220143de807f20720024048914f13210246004807d09ee443203fc1c500fa057427b94690ff21fc400e804d0e4e007c03d824500fe0d1c19e8a99152e41e4547407f838a01f40ae84f728d220143de91c70011019603280b280fb057400e805f00fa00241a380dd019a03240848339068a049416e812680fb0da40848fff00fa003406e407d89ea020a03dc01f050501c6055826280d303f4798405b803a01a402f40478112524a01bc0431c2e425c010401d84d6011c026805b00760f9401b801d004a01fc2ae8071241e02dc9dd407184d6011c026801700b600ec1f28037003a009403f8b7d0a8a01ec04f855d03e212541c387c10f9624941d0820d04260a046f08df5077a0e946ea93bb10ba107482a401d803a09dc5ed4037808e09ac02d803b00f604bc09b85ef015a064c00a807100f6011c02d826b007604bc09b85ef015a020400a80370706064c026801700fa37c46c38ebf012202ec1238ec4812309ac48086ee80fb09ac02d8137025e00dc4808047070600ec1f285ef004a035c05681930102059c99488ab015e018c026801700f60e142a2809f070e1f243e28765103a04046b686ef1b22364c17e808f1b32020c35f81f50e4226d42868d83282e2cdc1848b54806f011c02d803b04d60f9409781370bde009406b80ad0326059c026801700f6157442d81f1092200dc15f807d0a862df400280c6806f09ac023804d0aba016c01d812f026e17bc056819310b601ec00b81f109220f9401280d702ce1a2401b801516f9016e02380910802016a048c097009a157404893d8812f025c03d826b008e04fc0f5807f009a016c18b840510f20d5a04bc04703d609ac12a807b012e04fa03ed20f004101ee044826b008e01047f0919100fa01ec2d2804d02b64f640768091877e2df2023c26b07fe0604135804d008e30bc026808120721c9c0c4848e808f013400b818101de150c74191dd01021aec135849318ae0e1c3e2881d0caa18cc04892870e560134741808104d6369c0239286804f009c6a64181a07209ac00f8548812337b41398d4480b7006c0c0805b04da02420c0c01b030230e40c1831902d5060e4e58ec9075e339a0c0cc3901da04fa0bfc3530bd20f54a8f880a827b0734044813c8123006c02d8ef68017002c048417d8016071a076c00b01d905ee00582bc82ef002c0f640838016020a054c00b0151017e005805e82e3002c206416f801611220aac00b02a905ae0058de482d3002c232416380160c0a0b0c00b0459057e0058f6882bb002c7654153801626e20a6c00b0639052e0058c928287002c844414180164da209dc00b135504b60058b588253002c2c64127801627c2092c00b1609046e0058ae8821b002c5a5410b8016268a084c00b131d03fe0058a0481f7002c59e40f580162d72073c00b1305037e0058adc81bb002c59040db8016278a06cc00b1241033600588e68193002c47540c580162d82060c00b15f1025e3449430806348b43448ff8804f03740138d51090a156404b80170712349464f81990a8e08846a28d4705921a247e49222804f002c07a8097002e353c23f8083069a18246a9920f05ed008600586930802006c013802101360c0c051802707ea100402180c101ce485c01880250a4e0e5482d40c18d2610041fa802700360304639837a8183002c09a8c1703c60532013c043004e3e6a05dc2d50005009e0058693081620bc200801b07ea01e400b8fab0a4a075404180271bfe050466b8035037a3a04085843b02c5009e01380698c12005a02dc3c70786339a002c005005a000c6098f19077e36aa016c00b01ee223c1188fd3051d00160018c1319ae0ef46d54003800a3c140018ec5077a3bea002c0031d8a223c002823119de0efc77d4005911e03dc0018efb1d8a00141d28ed0800b002c18e83110395000e02d920f111e380c03c8003005a006c00294351aad001670180f719de0324002821306b2083c15d831b064e0422002cb8d07b61df4002874900d100b60058e03241e08b420083fd07d239e40168d5680b73c1477d83c30036223c7828efb01ee02ec67783b11a7e50bc1868137025e3fbc194805b037d02ee78283c91df5029e60380a6816f10041e1801a80bb027c0da805d0b2a37846c08e7f260e39ca02ec07100b9029e17382ba80b3002c02c40a58016116204dc00b02c501d6200801a80bb15143e1883080b30d9c0b1402d9dba00660ba8f00802f002c00b8ef9003203b47614019803233b400b802d08f6029c778402d8016026c75980751e0e380400c8ced00ba15440168215019a398a016ce01002e12fc256826b1d3e01640c6802c813700646768135002d01d600c8ced002e01d409a8eb280eb01d4731849304a6380203ac017003233b401e8055077a01bc1178f0280b3369c95240478616248a010c26b1005006677c801700423b0c1e4923d1e05005e00b8ced00323b0c010c3bf1df1006600b8e01000633b478183c91df1000e0058d9700321a2478382d510ce154c00b8ced00063bfc1fe8e8d0816398c47f8047042e2e3a001c00b1b2e00643448f07093a0b544338553002e33b47468e63042e216413c92230efa3bc406d90371d3e000c0b48d550802010c1fa801b0c8e))) (q (q (ReplayFast.packedGroup 6 0x1c9c03d808301022772041c97d0126020c1a38a82812700344be408f81be25f422a903915ae3ffc046c4f501d5020e06f811115b5019e00e8a8480cb02fc0044047803e43740879039056d00ce019801d02c6006c0198047241e0a9c91e806702d605f487d806480cf483c91e8766806748f490782f7006501961f4843f014900ce046808300ca1a0c3458079011e0c3c0338033008e0d44055817b04ad023e2a9817d256a0d0a046c009247a03da041c0650d1648f400480f700f20c440c4815080cf50d46034033862e011c2a9920f00ce08cc0194067808e154c9078233068e1a148f38129013606a419c832480cb48f4038404782c20cea019c14b0119000604f80010066050c03281c900ce023c02389ff09861dac0708089039a2d3c5a382fb022616c2023c065000200cc023806708aa07240478b5523e61fe43f8914108b6020c1278b4e8107130c00040478002011c033c4c50105011e00e8067011e03940238b50811f131400040678066000403384c516a9019e03280330286000404f801d098a023c3ff88210eb21ff43e681c908aa450c07289ff01d613e42618067019e15fc3b593c3169e034c06388c7015e0e2c1e790450f823e8412687af22062ce2047c4552056451c27a89fe80cb0004262899c80670074040800d12ea25441a08009132e0524056810b0e4201a44ce4001815a00040408861003a00cc085897512a24cc41a087fb0012265c80c8c5d133900ce0068001819602b40a1800110c2023c52b85130ff21f5c04f8033018a281c05b8b5f16aa01945ad824f118e4e4c1c5908725ca3e248cf8b4c80cb1ffc41087f90fe213c42bf827a80670004047814310c2295c28987ff013e02b441087fb105200cc07a8a0316a215fc13d80c88067032c05681430002023c52b809f003a00cc430851301fe1ffc3ac80d9019d00ce34f8143000221840478a570a261fec41480c9000221840a1809f015a023c52b851301961fe43f8914108b6093c09690f10ffe20843ac8b4f08c6019c4888065207e3e5c0498139278500060568167011e027c00e800102a63d2448d943d0afe019c3fe87ff013a1f343ac882101620f4c06788a1278500060568167011e050c04f801d0a1e1ff43ff87cd0fda1d64410800101ea2d7c4d08919123a15fc06b81c900ce1dac03280cf1e5e02748ed83d30dee179c058803302e6454c3a6874b022a0e42000c0ad000207240664001828602b428787ff0eb2059c04f8001019e033606689a4819f019c06740018286143c3ff87590ff21fc43fe87cd013e0074000810b018a019c34f903f01a60434057819d016a02c4a5584d102360f54300843f07160f441e6857d045605cc24388c48003050c28787ff10421fe43f8809f003a15fc9e18f2f0bd203644368869134a000406b874b0f96201c5e484cf08c2267206cc57f1e5e17942f4850f0ffe208413d87fd0f9a019c04e83d3033a02c4a5591531f76494206bc57b0b661832047c09f011e019c065c0ad0286027c08589a50afe033443089510a2e3cbc3fd86f510520024065899c819b01244cb800928a2267205bc143018a2694575943d08aa381a047c0d70286036489281c9019a027c05685170ffe1d6406980af011e03fc4fe91db0c0202da047c0ad01b2050c0e485170ffe1d64067808f05c5035e06c81c9019a050c04f80dd015a026c28b912d0ffe1c1c3ac80d3015e02d420d80d70235037607f89df016a027206cc0cd003a25d44a8804782b202ac27f8046819b050c04f8167038a033408589a5198e31243ff8821015a15fc3e788f51bd20e2c4bf85e902de43944cd40cd815a050c89281c5013e145c3ff875901a602d406680c5169a2bac1ee8fa701af0e2c2bf87ce819b07140a185170ffe1d6406980b5015e027c3fe87cd224a033406b801b0afe0f3408d838b02dd035e04f83750afe007406c805f0bda043408d914901f5033627c8143038a145c3ff875901a602d40579125018e1f3c05bc38b016d03260658008818f178c938810d0c02046a05bc41b013502ce1648cfa815b113c0b8409f92c20034532809f14be130c05689bd01521c840ef87fd0fd2431c52d8a5d0fe629840048961015253442508a5508b6523a056c961001a299405484550092002452a945114b9027e04f84c514b9027e4b080a90166093c22d811f12c2027c006806314ca0b344de80ad14b902ce3f487fd2879027e4b0800d14ca02a422a81c9013e231c1c58a5d098a44c43fe87cd01660f3204fc961001a2994054872114be130c0ef90c7013a1ff43fc8a5b033a02d43f687f1146e027c1c59187288e2f92059c38512c2003453280a908aa072402688c7049e0e2c22d90b905e6296c5308a5d098a13d48988f970ffa0f7404787e9083213fc4de80ad8942002204fcfa723a605bc1ea902d14c1025e1648cf6812329441748bd280ff029409d85be80fb06140044071911e002603f898b0012025c0488345012e01fc4f584f9068e2c72004c009012213a404b807f00fa27ac1a5807080fb01fc03e804d222a13bc58e8117163101c60388b1e812f01fc00e8a9480ff40e4004807f02ba3ffa048c07d20724434004407f80fe13d40488097068e0d144f94097898a13ac27a807f009a025c4f9811713dd025e03e800901020e344c8409189ea01fc00e804f0102) (ReplayFast.packedGroup 6 0x11a038c033003a000c0038073058601c40b687750efa1de43e58751102a01d467d8ca119fe0edc2c9810319ee123467a83eb19f901d61df80031d3101ce0198003000e10849e08e25073501c60018e8f05863a8a037c007003208f40198009010601ec1df808100060c7c784403f8012000c0038333031e184c0484019807e006401880678012014e0018007029e01165cc83bf1cdd006600c80090087000c07b86890e6d00fe00c8009006600fc018803b800600ea01fc033003200240018736805f001c2bc94308033001c0048003003200bc018803f1cfa0ef4665403f8062002400183c1173100be00c8009005e01dc1de803e805f000c012c3c1184500662bc8025006200840128031000e002401782cb19de002401782cb004a00c403c82130086016c00d8003002e09241f483fd00323462021c025001200bc16583b502ae011401880070af208dc0218e451da100be0128157006201e4004802f0006001c07c404380f209f41458d1502660d7a017c01d1fd21dec40e80031d42005c2cd8e991d2e0f1c23e801b25920f9a012c079004a016c03a802504260024003801d00564af43ba877d0ef21f2c40a802f059200d62bc8079003a017c19b8541002e34841f492b71b1500be03c805b0006006c1fe802e804b00240428029000e15e411b8003010e010c20583f504ea02ac0518401006a0804012806710f500d601485410af201e400e8009000e00d4164833700a601c401f8073195232e46588c5f08f21f9458140538052001c2bc8237076a023201ac01d0012084c0018007011601c46568cf500de00d4029408b8006005c7398e9306fe006a043c009010a001c2bc823700f209f40438203051a0772043c009010e0b240038009010a00a42bc808b046d02361e48e451b71022e2bc80071c8a3622043c007000633740038579000620d41da8e90805f007474c8d451b063a6c248802e810b000c07b40838102000c0038cdf059e32b2040c2c30592361203dc00310920ac475640778006001c0b240738006001c65a82c919f101c60018007197501be0018007012e32ca01fc003000e02cc65b4003807e041401f82a3001200fc019800700063c6466b83c91b5501a6603831480bb0d440e680e880ab02d405c8098809732945e38ca2807f00fc044803f00963e0c3218fef000e41247fd8b14809700fc0a3800f037100fe01f803d0d12001ca18403f800a002201ec007027d00ee39d8f04800f00ec003803d070a0024031922d026a0ccc03b403d807e051a014c01f1131001e01d9215007600cc010803b18f200cc0048007002e335c05d8d2105820cdc1f483fd005205d46c9403b807a00ec09a800901ee14dc3448e8a807b00ec09a800906220a447aa80048077002401d81970096022401e804d2072007c84383510a9201542a890050526011c00f808904fa219419785a508ce40ec21781d280ab012c0958131009a40e4004803b032e007c2a48039011200f482580551fc23fec0714055a072002401d8197003e1524025808906a2421c098803d009a0bc443281190b6d012e025803b8076014601e8146807701c4090863f00a200ec86e833507fe3dd481c940d009a08d40428d2d04e202540c5405180e218fc2808121009a40e409e81a6809700246b282c3059e360a01cc4a701a100a66c58ed700523b72003c2130096001c02a8039207200047e9806f007a0024182888f18563592003c04d0096015401c8213000e09f40dc920910c606c40d480bd1fa60e04322404b8072084c81c8001003a01cc003808700ae2e6c026804b04fa058a025c0870426015c3c98b9b082a022c025919f0275012e109826504d2302c4328009060a35947e983aa807300e4003804b00a240e4004821327f20154177813500d2038402e406980f2029a02ec0f704120cbc377404b80aa084c028804b207230fc11d828b11c622aa028c13500f20bf4109903900020074039800700c60b6c02f80170a8e05e493087b70f0a00e40f782290af201441ab86bb0dce048402e405180aa0bbc0bc92df06ad00e60048135010e1a24016400b86d649840bb40078016084c031856f1fb2021c0398039000e2f5201cc1350d1200b4004400b84260df410980331fb2307c01d940d118e1fd4028814d1fa60074019803900d2006c09d800b07ba0f841fc903908ee15440008c7d08bd01a60268fd90fea007410a840507de02940d986ff0e0e40e40aa8001043a0c1400b924f1cad019e0d281b104ba410a006c069207225fc033800d15d5019e034903900ce1aec041833f13be002403d80692072046c390897f08aa019c35d8083067e277c27c8e4b033e051417a8ae7228e1fec41487fd0fd21fe400480eb18a2131437984a108b652440bf8ae080f703f4075406980d20204047406980d201ec1a0809d013e02344f2409f856a0276034807b06820274227809f130a232c4a64093809a0d04049409fa21a027203dc09d06d200744b6804f001a44545454069813a113c391836900f6020c006894d0292002403480ea813b027406080e706d2003204ec6bb01ce023c06d84511195024e04a81f6811f0124041d03901062bac4c280c1071a1314075408380f6020c073800901d6113c804408380f603ac0e486a108a213d48a287fb10523144004407b80f6023c56f407b809a)) (q (ReplayFast.packedGroup 5 0x1522010c00104310066000805e801f00040b140098002013a003c001020d00160008974800700040af8dd6800300140018001001e48b4006801f003650340034001800a000c0008033029a052c3448551188605042b48e130746015c32280588003000c011801b00020ef41e4801f285e005a002c005001204d4006c01b002e03b41df801e8013001400486930066065c00f801b00a20efc00b400580120134002803300421a4c07b831100d1001e1d2800680070c64008801900060094007800d046600ec017830705b200aa006c03300190096001803300321d9c006c00d045e0e8c01380a48007013400c90390006022407686d1002600d47ba8335005d000e8e0804d003240e4368801329aa1914018800304ee0cd401a4019804a16242c280332072013400c823300760c1ca3c806128c6270423a81fb049e081c36e8037034e0cac1938c3926aa0e6412f401980320094036806b009a00cc098812b011200e41e580d50052093c18383a3085e0e7c0324019804a0024036804d0b1240e417d8019068201241fd809503ee09bc016846701e60e6404d4019804a00242c4822f10e2161481c803d032a006201ec64500fe2afc03e812306e60172012c23d007a00942918389046a51e47ba403d847a00f490a86d0807b421c08e823d046a40e40098f750c2e04f41a880f1012500ee0198e1280332dac00c403784fe030a000c0010141003616f800c806b34ac006403186c60032017ce3f001900ae68a800c805309fc3074027a33e0032012c27f272d008e0008dfe803f00046f8401b800237ea00cc0011ad9005e0008cc0802300046f7400b8002380a003c0011be5000e7d4800c800301340058001002e002400c8003000e065c2a881690022384a00bc0072862002e00081bb007a0006000803100ce03b4000c0010016000c003800900860d7402d801b08020092000c01f000e002c00b80030012010c1ae805b0782006c61183e92072000c00c800901ee00a400e80070056151c0f4835d00860ed43bc88150eea1f2c4ae805f05fa000401a81e50592009c5e48e928017008c01880030012002c003814f044a00ec01980448047002c00fc009010a1a24001800700863f3411282ea8017002c004801f0062014a00fc009001600bc021400b806e03b40048007001602140c481db2072007c695400b800e00ac004827d047e00cc00c80a905fa003400b81ab008618240c4801b07d2076c00590390001002e00e81e90efa1d443ba87cb003202a42f58007238a002c3d9901f050e0a14940805501721d1c0254019800e006411e803304660024109803f004601bc038818d0082) (q (ReplayFast.packedGroup 2 0x2434480e100020084356800b0066007c03c943f003613a424980028013002400b80230792006a004c005003a001c008801b004600541de801e800b0c64002800d027d001604d8013045e009c2bc801d001e018c014801d003217ac00490c904160012009c013004900060008356805300040bc40258002) (ReplayFast.packedGroup 0 0x2072001400e80070022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30338 : (runProg 6 (evenMask 217) (s30338,get4 s30338 0) p30338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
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
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h48 h72 h76 h82 h88 h90 h94 h100 h102 h106 h108 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30338 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z949,Z5142,Z949,Z949⟩,⟨(R u102 Z1963 102),(R (R Z6354 u24 24) u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z2852 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4040 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,Z5314,Z1142,Z1142⟩,⟨Z2141,Z6638,Z2141,Z2141⟩,⟨(R u124 Z3101 124),(R (R Z7408 u24 24) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z481 u12 12),Z4472,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1396,(R Z5521 u90 90),Z1396,Z1396⟩,⟨Z2384,Z6817,Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4806 u72 72) u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5962 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2669 u60 60),(R (R Z7068 u24 24) u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,(R Z5194 u90 90),Z984,Z984⟩,⟨(R Z2001 u47 47),(R (R Z6390 u24 24) u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2906,(R (R Z7252 u82 82) u108 108),Z2906,Z2906⟩⟩,⟨⟨(R u102 Z282 102),Z4202,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1238,Z5344,Z1238,Z1238⟩,⟨Z2159,Z6718,Z2159,Z2159⟩,⟨(R u63 Z3128 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4541,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1469 u30 30),(R Z5585 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2524 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7648,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4854 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,(R (R Z6046 u24 24) u88 88),Z1817,Z1817⟩,⟨(R u113 Z2738 113),Z7101,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,(R Z5223 u90 90),Z1025,Z1025⟩,⟨Z2030,Z6442,Z2030,Z2030⟩,⟨(R u113 Z2952 113),(R (R Z7286 u82 82) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4294,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,(R Z5398 u106 106),Z1287,Z1287⟩,⟨(R u48 Z2243 48),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3198,(R (R Z7528 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4682,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u94 Z1535 94),(R Z5688 u106 106),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2545 49),Z6939,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,Z7757,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),Z5067,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1834 36),Z6148,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2781,(R Z7158 u108 108),Z2781,Z2781⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3992 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1070,Z5263,Z1070,Z1070⟩,⟨Z2089,Z6576,Z2089,Z2089⟩,⟨(R u124 Z2992 124),(R (R Z7317 u24 24) u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4394 u90 90) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1361,Z5456,Z1361,Z1361⟩,⟨Z2343,(R (R Z6796 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u94 Z3219 94),(R (R (R Z7547 u24 24) u88 88) u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4773 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5751,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2609 49),Z6999,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3417,(R Z7835 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z875,(R Z5095 u106 106),Z875,Z875⟩,⟨(R u102 Z1901 102),(R Z6212 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2801,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2801,Z2801⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z964,(R Z5165 u106 106),Z964,Z964⟩,⟨(R u102 Z1967 102),(R (R Z6366 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2871,(R Z7218 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z238 65),(R Z4134 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),Z5322,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,(R Z6656 u108 108),Z2145,Z2145⟩,⟨(R u124 Z3112 124),Z7459,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R Z485 u12 12),Z4502,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u76 Z1426 76),(R (R Z5535 u90 90) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6842,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z7568,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4818 u72 72) u90 90),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5980,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u124 Z2688 124),(R (R Z7086 u24 24) u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z995 u24 24),Z5200,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2007,(R (R Z6400 u24 24) u88 88),Z2007,Z2007⟩,⟨(R Z2910 u88 88),(R (R Z7260 u82 82) u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u102 Z292 102),Z4222,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1248,Z5352,Z1248,Z1248⟩,⟨Z2197,Z6733,Z2197,Z2197⟩,⟨(R u127 Z3152 127),(R (R Z7505 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4552,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1479 94),(R Z5601 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2529 113),(R Z6907 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R Z7673 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4878 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1822 36),Z6080,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2745 113),Z7111,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3907,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1037,(R Z5229 u90 90),Z1037,Z1037⟩,⟨(R u48 Z2038 48),Z6472,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2958 113),(R Z7290 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z366,Z4318,Z366,Z366⟩,⟨Z1296,Z5405,Z1296,Z1296⟩,⟨Z2300,(R Z6755 u82 82),Z2300,Z2300⟩,⟨(R Z3203 u30 30),(R (R (R Z7534 u24 24) u88 88) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),Z4728,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1542 94),Z5727,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2549 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R Z7761 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5074 u90 90),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u36 Z1838 36),Z6166,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2788,(R Z7164 u108 108),Z2788,Z2788⟩,Z3641⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4005 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1075,Z5289,Z1075,Z1075⟩,⟨Z2109,Z6596,Z2109,Z2109⟩,⟨(R u63 Z3036 63),(R Z7338 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4410 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5461,Z1370,Z1370⟩,⟨Z2348,(R (R Z6802 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u94 Z3223 94),(R (R Z7551 u24 24) u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z689,(R Z4781 u72 72),Z689,Z689⟩,⟨Z1606,(R Z5822 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2623 113),(R Z7029 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,(R Z7843 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z887,(R Z5104 u90 90),Z887,Z887⟩,⟨(R u102 Z1951 102),(R Z6232 u82 82),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2814 63),(R (R Z7197 u82 82) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z5173 u106 106),Z969,Z969⟩,⟨(R u102 Z1971 102),(R (R Z6374 u24 24) u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2884 u24 24),(R Z7224 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z249,Z4148,Z249,Z249⟩,⟨Z1174,(R Z5329 u90 90),Z1174,Z1174⟩,⟨Z2149,(R Z6676 u108 108),Z2149,Z2149⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R Z7492 u24 24) u88 88),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨Z512,(R Z4525 u106 106),Z512,Z512⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z5541 u90 90),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6864 u108 108),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u127 Z3259 127),Z7596,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4825 u72 72) u90 90),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1791,Z5994,Z1791,Z1791⟩,⟨(R u49 Z2701 49),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1016,Z5205,Z1016,Z1016⟩,⟨Z2016,Z6416,Z2016,Z2016⟩,⟨(R u49 Z2920 49),(R (R Z7273 u82 82) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4258 u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1273,(R Z5366 u106 106),Z1273,Z1273⟩,⟨Z2229,Z6740,Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4638,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1490,(R Z5633 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R Z6913 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),(R Z7681 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4884 u72 72) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1826 36),(R (R Z6114 u24 24) u88 88),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2762,(R Z7132 u108 108),Z2762,Z2762⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3930,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1051,(R Z5240 u106 106),Z1051,Z1051⟩,⟨(R u48 (R u36 Z2048 36) 48),Z6540,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨Z2983,(R (R Z7307 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R Z377 u24 24),(R Z4343 u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1303,(R Z5420 u90 90),Z1303,Z1303⟩,⟨(R Z2318 u47 47),(R Z6763 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3211,(R (R Z7538 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z634 15),(R Z4757 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5733 u106 106),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2569 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,Z7767,Z3378,Z3378⟩⟩,⟨⟨Z811,Z5080,Z811,Z811⟩,⟨(R u36 Z1843 36),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2792,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2792,Z2792⟩,Z3661⟩⟩,⟨⟨⟨Z194,(R Z4018 u72 72),Z194,Z194⟩,⟨Z1086,(R Z5297 u106 106),Z1086,Z1086⟩,⟨(R Z2131 u106 106),Z6608,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7395,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4426,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R Z5489 u106 106),Z1382,Z1382⟩,⟨Z2355,Z6806,Z2355,Z2355⟩,⟨(R u63 Z3234 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4786 u72 72),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1657 u88 88),(R Z5840 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),(R Z7043 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3464⟩,⟨⟨Z922,(R Z5112 u90 90),Z922,Z922⟩,⟨(R u102 Z1955 102),Z6292,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2834 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,Z5184,Z974,Z974⟩,⟨(R u102 Z1975 102),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2891,(R Z7234 u82 82),Z2891,Z2891⟩⟩,⟨⟨(R Z270 u38 38),Z4178,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1180 u88 88),(R Z5335 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2153,Z6712,Z2153,Z2153⟩,⟨Z3124,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4533,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u124 (R u76 Z1440 76) 124),(R (R Z5567 u90 90) u106 106),(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨(R u49 Z2510 49),(R Z6875 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R Z7626 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4842 u72 72) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1812 u100 100),Z6008,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1020 u82 82),Z5214,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2025,Z6424,Z2025,Z2025⟩,⟨(R u113 Z2940 113),(R Z7282 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4272,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1282 u90 90),(R Z5390 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2237 u108 108),Z6744,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,(R (R Z7524 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z612 76),(R Z4654 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u94 Z1528 94),(R Z5656 u106 106),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2540 113),Z6929,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,(R Z7749 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z752 79),(R Z4902 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1830 36),Z6122,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2776 u38 38),(R Z7140 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3980 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1058,Z5255,Z1058,Z1058⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),Z6566,(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R Z2988 u60 60),(R (R Z7313 u24 24) u88 88),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4378 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1314 u30 30),(R Z5447 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2328,Z6776,Z2328,Z2328⟩,⟨Z3215,(R (R Z7543 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z648 79),(R Z4765 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5740,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z6964,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R Z7787 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5085,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),(R Z6196 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2796 102),(R Z7179 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4028 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1112,Z5304,Z1112,Z1112⟩,⟨Z2137,Z6628,Z2137,Z2137⟩,⟨(R u127 Z3061 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z476,(R Z4442 u106 106),Z476,Z476⟩,⟨Z1392,Z5507,Z1392,Z1392⟩,⟨(R u48 Z2364 48),Z6812,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4792 u72 72) u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5851 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R (R Z7048 u82 82) u108 108),Z2647,Z2647⟩,Z3491⟩,⟨⟨Z934,Z5127,Z934,Z934⟩,⟨(R u102 Z1959 102),Z6320,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2846 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,Z5143,Z950,Z950⟩,⟨(R u102 Z1964 102),(R (R Z6356 u24 24) u88 88),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2855,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),(R Z4046 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1150 u24 24),Z5315,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2142,Z6648,Z2142,Z2142⟩,⟨(R u124 Z3106 124),(R (R Z7409 u24 24) u88 88),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R Z482 u12 12),Z4482,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1399,(R (R Z5525 u90 90) u106 106),Z1399,Z1399⟩,⟨(R u102 Z2394 102),Z6825,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3252 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z708,(R Z4810 u72 72),Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5964 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2678 124),(R (R Z7082 u24 24) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z5195,Z985,Z985⟩,⟨(R Z2002 u47 47),(R (R Z6392 u24 24) u88 88),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2907 u88 88),(R Z7254 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 Z283 102),Z4206,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1239,(R Z5345 u106 106),Z1239,Z1239⟩,⟨Z2162,Z6723,Z2162,Z2162⟩,⟨(R u63 Z3136 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4542,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1470 u30 30),Z5587,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2525 113),(R Z6901 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),Z7649,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4856 u72 72),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u36 Z1819 36),(R (R Z6048 u24 24) u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2739 113),(R Z7102 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,(R Z5224 u90 90),Z1027,Z1027⟩,⟨(R u48 (R u36 Z2035 36) 48),Z6448,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R u113 Z2953 113),(R Z7287 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4302,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1290,(R Z5400 u106 106),Z1290,Z1290⟩,⟨(R u48 (R u36 Z2247 36) 48),(R Z6751 u82 82),(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,⟨(R Z3199 u30 30),(R (R Z7529 u24 24) u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4698,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u94 Z1536 94),(R Z5690 u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2546 49),(R Z6941 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,Z7758,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),Z5070,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1835 36),(R Z6152 u108 108),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u102 Z2782 102),Z7159,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3635⟩⟩,⟨⟨⟨Z141,(R (R Z3994 u72 72) u90 90),Z141,Z141⟩,⟨Z1071,Z5265,Z1071,Z1071⟩,⟨Z2096,Z6580,Z2096,Z2096⟩,⟨(R u124 Z3002 124),(R (R Z7318 u24 24) u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4398 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,(R Z5457 u106 106),Z1364,Z1364⟩,⟨Z2344,(R (R Z6797 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3220,(R (R Z7548 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z660 79),(R Z4776 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5817 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R Z7004 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,(R Z7836 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z877,Z5099,Z877,Z877⟩,⟨(R u102 Z1905 102),(R (R Z6216 u82 82) u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2806,(R Z7192 u82 82),Z2806,Z2806⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z965,Z5167,Z965,Z965⟩,⟨(R u102 Z1968 102),(R (R Z6368 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2880,(R Z7220 u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z239 65),Z4138,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z5326,Z1167,Z1167⟩,⟨Z2146,Z6660,Z2146,Z2146⟩,⟨(R u124 Z3115 124),(R Z7481 u108 108),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u76 Z486 76),Z4510,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u124 Z1427 124),(R Z5536 u90 90),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6843 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z7571,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z713 94),(R (R (R Z4819 u72 72) u90 90) u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1765,Z5982,Z1765,Z1765⟩,⟨(R u124 Z2691 124),(R (R Z7087 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z996 u24 24),(R Z5201 u106 106),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2009,Z6402,Z2009,Z2009⟩,⟨(R Z2911 u88 88),(R Z7262 u82 82),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u102 Z293 102),Z4234,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1257,(R Z5356 u106 106),Z1257,Z1257⟩,⟨(R Z2210 u47 47),(R (R Z6734 u24 24) u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3153 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4622 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u94 Z1480 94),Z5602,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2530 113),(R Z6908 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),Z7674,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4880 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1823 36),(R Z6084 u108 108),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2750,Z7112,Z2750,Z2750⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3911,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1038,(R Z5230 u90 90),Z1038,Z1038⟩,⟨(R u48 Z2039 48),Z6492,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2961,(R Z7291 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z374 u24 24),Z4326,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1297,Z5411,Z1297,Z1297⟩,⟨Z2303,(R (R Z6759 u82 82) u108 108),Z2303,Z2303⟩,⟨Z3208,(R (R Z7535 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),(R Z4752 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1546 94),Z5729,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2550 49),(R (R Z6952 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3372,(R Z7762 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5075,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u36 Z1839 36),Z6168,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u102 Z2789 102),(R Z7165 u108 108),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3642⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4006 u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1076,(R Z5292 u106 106),Z1076,Z1076⟩,⟨Z2121,Z6600,Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z7340,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4411 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,Z5463,Z1371,Z1371⟩,⟨(R u48 Z2349 48),(R (R Z6803 u24 24) u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3224,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R Z692 u30 30),(R Z4783 u72 72),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5831,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2624 113),(R Z7037 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R Z7845 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z888,(R (R Z5108 u90 90) u106 106),Z888,Z888⟩,⟨(R u102 Z1952 102),(R (R Z6238 u24 24) u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2815 63),(R Z7198 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z5175 u106 106),Z970,Z970⟩,⟨(R u102 Z1972 102),(R (R Z6376 u24 24) u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2885 u24 24),(R Z7228 u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z258,Z4158,Z258,Z258⟩,⟨(R Z1176 u88 88),(R Z5332 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2150,(R Z6684 u108 108),Z2150,Z2150⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R Z7493 u24 24) u88 88),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4528 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u76 Z1437 76),(R (R Z5559 u90 90) u106 106),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6867,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3260 127),Z7604,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4827 u72 72),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1808,Z5996,Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R (R Z7091 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5207,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2019,Z6418,Z2019,Z2019⟩,⟨(R u49 Z2921 49),(R Z7277 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4262,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1274,Z5367,Z1274,Z1274⟩,⟨Z2230,Z6741,Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4646,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1491,(R Z5635 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R Z6914 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7682,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4886 u72 72) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1827 36),(R (R Z6116 u24 24) u88 88),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2764,Z7133,Z2764,Z2764⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3931,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1052,Z5241,Z1052,Z1052⟩,⟨(R u36 Z2049 36),Z6548,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2984,(R (R Z7308 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R Z378 u24 24),(R Z4370 u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1304,(R (R Z5424 u90 90) u106 106),Z1304,Z1304⟩,⟨(R Z2319 u47 47),(R (R Z6765 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u94 Z3212 94),(R (R Z7539 u24 24) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4760 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1550 94),(R Z5735 u106 106),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2570 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,Z7768,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5081 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1844 36),(R Z6184 u82 82),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u102 Z2793 102),(R Z7175 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4020 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,Z5298,Z1095,Z1095⟩,⟨(R Z2133 u106 106),(R Z6612 u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7398 u24 24) u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z455,Z4427,Z455,Z455⟩,⟨Z1388,(R Z5491 u106 106),Z1388,Z1388⟩,⟨Z2358,Z6808,Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4787 u72 72),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1659,(R Z5842 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R Z7044 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3465⟩,⟨⟨Z924,(R Z5114 u90 90),Z924,Z924⟩,⟨(R u102 Z1956 102),(R (R Z6294 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2837 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z5186,Z978,Z978⟩,⟨(R u102 Z1976 102),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2896,(R Z7235 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R Z271 u38 38),Z4186,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1181,(R Z5337 u90 90),Z1181,Z1181⟩,⟨Z2154,Z6713,Z2154,Z2154⟩,⟨(R u63 Z3125 63),(R (R Z7497 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4534,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,(R (R Z5569 u90 90) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z6877 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),Z7631,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4851 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),(R Z6012 u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2731 113),Z7097,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1021 u88 88),(R Z5215 u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2027,Z6428,Z2027,Z2027⟩,⟨(R u113 Z2943 113),(R (R Z7283 u82 82) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4282,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1283 u90 90),Z5392,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2238 u108 108),Z6746,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,(R (R Z7525 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4661 u106 106),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u94 Z1529 94),Z5658,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2542 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,Z7752,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z753 79),Z5057,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1831 36),Z6132,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2777 u38 38),Z7144,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3982 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,Z5260,Z1063,Z1063⟩,⟨Z2083,Z6568,Z2083,Z2083⟩,⟨(R Z2989 u60 60),(R (R Z7314 u24 24) u88 88),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4379 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5449,Z1343,Z1343⟩,⟨Z2330,(R (R Z6779 u24 24) u88 88),Z2330,Z2330⟩,⟨(R u94 Z3216 94),(R (R Z7544 u24 24) u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4767 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5742,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2593 u82 82),(R Z6966 u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3397,(R Z7788 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5087,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u38 38),(R Z6200 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2797,(R (R Z7183 u82 82) u108 108),Z2797,Z2797⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4030 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1122 94),Z5306,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2138,Z6630,Z2138,Z2138⟩,⟨(R u127 Z3062 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z477,Z4446,Z477,Z477⟩,⟨Z1393,(R Z5510 u90 90),Z1393,Z1393⟩,⟨Z2367,(R Z6813 u108 108),Z2367,Z2367⟩,⟨(R u127 Z3248 127),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z704,(R Z4796 u72 72),Z704,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5856,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2660,(R Z7050 u82 82),Z2660,Z2660⟩,Z3493⟩,⟨⟨Z935,(R Z5131 u106 106),Z935,Z935⟩,⟨(R u102 Z1960 102),Z6328,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2847 127),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z951,Z5145,Z951,Z951⟩,⟨(R u102 Z1965 102),(R (R Z6362 u24 24) u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2859,(R Z7215 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1151 u24 24),Z5316,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2143,Z6650,Z2143,Z2143⟩,⟨(R u124 Z3108 124),(R (R Z7410 u24 24) u88 88),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4486 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1405,(R Z5529 u90 90),Z1405,Z1405⟩,⟨(R (R Z2397 u106 106) u112 112),Z6826,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3253 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4812 u72 72),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨(R u124 Z2682 124),(R (R Z7083 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,Z5196,Z986,Z986⟩,⟨Z2004,(R (R Z6394 u24 24) u88 88),Z2004,Z2004⟩,⟨(R Z2908 u88 88),(R Z7255 u82 82),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z290,Z4210,Z290,Z290⟩,⟨Z1241,Z5347,Z1241,Z1241⟩,⟨Z2189,Z6729,Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4544,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1471 u30 30),(R Z5591 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2526 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7651,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4858 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1820 36),Z6068,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2743 113),Z7104,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,(R Z5227 u90 90),Z1031,Z1031⟩,⟨(R u36 Z2036 36),Z6460,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2955 113),(R Z7288 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4310,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1291,(R Z5402 u106 106),Z1291,Z1291⟩,⟨(R u48 (R u36 Z2253 36) 48),(R Z6752 u82 82),(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,⟨(R Z3200 u30 30),(R (R Z7530 u24 24) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z618,Z4706,Z618,Z618⟩,⟨(R u94 Z1540 94),(R Z5692 u106 106),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2547 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R Z7759 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5072,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u36 Z1836 36),Z6158,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2783,Z7161,Z2783,Z2783⟩,Z3637⟩⟩,⟨⟨⟨Z147,(R Z3998 u72 72),Z147,Z147⟩,⟨Z1072,Z5267,Z1072,Z1072⟩,⟨Z2107,(R Z6584 u108 108),Z2107,Z2107⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7319 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4402 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,Z5458,Z1366,Z1366⟩,⟨Z2345,(R (R Z6799 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u94 Z3221 94),(R (R Z7549 u24 24) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z669,(R (R Z4777 u72 72) u106 106),Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5818 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z7007,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,Z7839,Z3420,Z3420⟩⟩,⟨⟨Z878,Z5101,Z878,Z878⟩,⟨(R u102 Z1906 102),(R Z6220 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2808 63),(R Z7193 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,Z5169,Z966,Z966⟩,⟨(R u102 Z1969 102),(R (R Z6370 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2882 u24 24),(R (R Z7222 u82 82) u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z244,Z4142,Z244,Z244⟩,⟨Z1168,(R Z5327 u90 90),Z1168,Z1168⟩,⟨Z2147,Z6668,Z2147,Z2147⟩,⟨(R u124 (R Z3118 u108 108) 124),(R (R Z7489 u24 24) u88 88),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u76 Z496 76),Z4522,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1428 76),(R Z5537 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u48 Z2465 48),Z6847,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u127 Z3257 127),(R Z7573 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4821 u72 72) u90 90),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u36 Z1770 36),Z5990,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2696 u100 100),(R (R Z7088 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3849,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z5202,Z1005,Z1005⟩,⟨Z2010,Z6410,Z2010,Z2010⟩,⟨Z2912,(R Z7263 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R Z294 u72 72),Z4242,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1259,Z5360,Z1259,Z1259⟩,⟨(R Z2212 u47 47),Z6735,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3154 127),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4626,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u94 Z1481 94),Z5603,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2531 113),(R Z6910 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7677,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4882 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1824 36),Z6100,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2753,(R Z7113 u108 108),Z2753,Z2753⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3919 u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1046,(R Z5232 u90 90),Z1046,Z1046⟩,⟨Z2040,Z6534,Z2040,Z2040⟩,⟨Z2965,(R Z7292 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z375,Z4328,Z375,Z375⟩,⟨Z1298,Z5416,Z1298,Z1298⟩,⟨Z2304,(R Z6760 u82 82),Z2304,Z2304⟩,⟨Z3209,(R (R Z7536 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z630 15),(R Z4753 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z5731,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u49 Z2551 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3375,Z7765,Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5076,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1840 36),(R Z6176 u82 82),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2790,(R Z7166 u108 108),Z2790,Z2790⟩,Z3654⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4007 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1082,(R Z5293 u106 106),Z1082,Z1082⟩,⟨Z2125,Z6602,Z2125,Z2125⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7359,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4418 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,(R Z5481 u106 106),Z1375,Z1375⟩,⟨(R u48 Z2351 48),(R (R Z6804 u24 24) u88 88),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3232 63),(R (R Z7553 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z693,(R Z4784 u72 72),Z693,Z693⟩,⟨(R Z1629 u30 30),Z5836,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2632 113),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z7848 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z889,(R Z5109 u90 90),Z889,Z889⟩,⟨(R u102 Z1953 102),(R (R Z6240 u24 24) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z2824 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,(R Z5177 u106 106),Z972,Z972⟩,⟨(R u102 Z1973 102),(R (R Z6378 u24 24) u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2886,(R Z7231 u82 82),Z2886,Z2886⟩⟩,⟨⟨Z261,(R Z4162 u106 106),Z261,Z261⟩,⟨(R Z1177 u88 88),(R (R Z5333 u90 90) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2151,(R Z6688 u108 108),Z2151,Z2151⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R Z7494 u24 24) u88 88),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4530,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u124 Z1438 124),(R Z5563 u90 90),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6869 u108 108),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3261 127),(R Z7613 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z719,(R (R Z4831 u72 72) u106 106),Z719,Z719⟩,⟨Z1809,Z6002,Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5208 u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2022,Z6420,Z2022,Z2022⟩,⟨(R u49 Z2927 49),(R (R Z7278 u82 82) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4266,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1277,Z5368,Z1277,Z1277⟩,⟨Z2231,Z6742,Z2231,Z2231⟩,⟨(R u127 Z3165 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4648,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1492,(R Z5637 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2536 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z7684,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4888 u72 72) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1828 36),Z6118,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2768,Z7135,Z2768,Z2768⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3971,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1053,Z5247,Z1053,Z1053⟩,⟨(R u48 Z2050 48),(R Z6552 u108 108),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2986 u60 60),(R (R Z7310 u24 24) u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4374 u90 90),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1308,(R Z5436 u106 106),Z1308,Z1308⟩,⟨Z2326,Z6767,Z2326,Z2326⟩,⟨(R u94 Z3213 94),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4761 u72 72) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5737 u106 106),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2572 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R Z7777 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5082,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z6186 u82 82),Z1871,Z1871⟩,⟨Z2794,(R Z7176 u82 82),Z2794,Z2794⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4022 u72 72) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1110 94),Z5300,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2134 u106 106),Z6622,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,Z4428,Z459,Z459⟩,⟨Z1389,(R Z5493 u106 106),Z1389,Z1389⟩,⟨(R u48 Z2360 48),Z6810,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3238 63),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4788 u72 72),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5844 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7046 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3488⟩,⟨⟨Z925,Z5116,Z925,Z925⟩,⟨(R u102 Z1957 102),(R (R Z6296 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2840 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z5191,Z979,Z979⟩,⟨Z1977,(R (R Z6386 u24 24) u88 88),Z1977,Z1977⟩,⟨Z2897,(R Z7248 u82 82),Z2897,Z2897⟩⟩,⟨⟨(R Z272 u38 38),Z4190,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1235,(R Z5339 u90 90),Z1235,Z1235⟩,⟨Z2155,(R Z6714 u82 82),Z2155,Z2155⟩,⟨(R u63 Z3126 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4535,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1464,(R (R Z5571 u90 90) u106 106),Z1464,Z1464⟩,⟨(R u49 Z2514 49),Z6878,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7646,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4852 u72 72) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1814 u100 100),Z6028,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2732 113),Z7098,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5216,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2028,(R Z6432 u108 108),Z2028,Z2028⟩,⟨(R u113 Z2946 113),(R (R Z7284 u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4286 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),Z5394,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2240 u108 108),Z6747,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3182,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4662 u106 106),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u94 Z1530 94),Z5660,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2543 49),Z6936,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z7754 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),Z5062,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1832 36),Z6138,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2778 u38 38),(R Z7153 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3986 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1064,(R Z5261 u106 106),Z1064,Z1064⟩,⟨Z2084,Z6570,Z2084,Z2084⟩,⟨Z2990,(R (R (R Z7315 u24 24) u88 88) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z415 1),(R Z4380 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z5451,Z1355,Z1355⟩,⟨Z2340,(R (R Z6793 u24 24) u88 88),Z2340,Z2340⟩,⟨Z3217,(R (R Z7545 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z657 79),(R Z4768 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5744,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z6979,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R Z7826 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5090,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1899 102),(R Z6204 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2798 102),(R Z7185 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4032 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5311,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2139,Z6632,Z2139,Z2139⟩,⟨(R u127 Z3063 127),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z478,Z4458,Z478,Z478⟩,⟨Z1394,(R (R Z5514 u90 90) u106 106),Z1394,Z1394⟩,⟨(R u102 Z2382 102),Z6814,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3249 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4801 u72 72),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5867,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2663 36),(R (R Z7054 u24 24) u88 88),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3495⟩,⟨⟨Z941,Z5140,Z941,Z941⟩,⟨(R u102 Z1961 102),Z6348,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2849 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,Z5147,Z961,Z961⟩,⟨(R u102 Z1966 102),(R (R Z6364 u24 24) u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2862,(R Z7217 u82 82),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z237 65),Z4126,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),(R Z5320 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2144,Z6652,Z2144,Z2144⟩,⟨(R u124 Z3110 124),Z7451,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z484,Z4490,Z484,Z484⟩,⟨(R (R Z1418 u12 12) u60 60),(R Z5534 u90 90),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6828,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z710,(R (R Z4815 u72 72) u90 90),Z710,Z710⟩,⟨(R Z1737 u38 38),(R (R Z5974 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u124 Z2684 124),(R (R Z7085 u24 24) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨Z990,Z5197,Z990,Z990⟩,⟨Z2006,(R (R Z6398 u24 24) u88 88),Z2006,Z2006⟩,⟨(R Z2909 u88 88),(R Z7256 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u102 Z291 102),Z4212,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1242,Z5349,Z1242,Z1242⟩,⟨Z2191,(R Z6731 u82 82),Z2191,Z2191⟩,⟨(R u127 Z3151 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4550,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1478 94),Z5600,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2527 113),(R Z6905 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7672,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4876 u72 72) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1821 36),Z6072,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2744 113),Z7108,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3895 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1032,(R (R Z5228 u90 90) u106 106),Z1032,Z1032⟩,⟨(R u36 Z2037 36),Z6466,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2956 113),(R Z7289 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4314 u90 90),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1292,Z5403,Z1292,Z1292⟩,⟨Z2295,(R Z6754 u82 82),Z2295,Z2295⟩,⟨(R Z3201 u30 30),(R (R Z7532 u24 24) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z619 15),Z4726,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 Z1541 94),(R Z5725 u106 106),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2548 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,(R Z7760 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z766 15),Z5073,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1837 36),Z6162,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u102 Z2787 102),(R Z7163 u108 108),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3639⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4002 u72 72),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1074,Z5286,Z1074,Z1074⟩,⟨Z2108,Z6594,Z2108,Z2108⟩,⟨Z3018,Z7333,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),(R Z4409 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z5459,Z1369,Z1369⟩,⟨Z2347,(R (R (R Z6801 u24 24) u88 88) u108 108),Z2347,Z2347⟩,⟨(R u94 Z3222 94),(R (R Z7550 u24 24) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z671,(R Z4778 u72 72),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5820 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),(R Z7028 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,Z7842,Z3452,Z3452⟩⟩,⟨⟨Z885,(R Z5102 u90 90),Z885,Z885⟩,⟨Z1923,(R Z6228 u82 82),Z1923,Z1923⟩,⟨(R u63 Z2811 63),(R Z7195 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,(R Z5172 u106 106),Z967,Z967⟩,⟨(R u102 Z1970 102),(R (R Z6372 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2883 u24 24),(R Z7223 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z247,Z4146,Z247,Z247⟩,⟨Z1171,(R Z5328 u90 90),Z1171,Z1171⟩,⟨Z2148,Z6672,Z2148,Z2148⟩,⟨(R u124 Z3119 124),(R (R Z7491 u24 24) u88 88),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4524,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u124 Z1429 124),(R Z5539 u90 90),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6851 u108 108),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u127 Z3258 127),Z7574,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,(R (R Z4823 u72 72) u90 90),Z715,Z715⟩,⟨(R u36 Z1772 36),Z5992,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2700,(R (R Z7089 u24 24) u88 88),Z2700,Z2700⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1006,Z5203,Z1006,Z1006⟩,⟨Z2013,Z6412,Z2013,Z2013⟩,⟨(R u49 Z2914 49),(R Z7264 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z300,Z4250,Z300,Z300⟩,⟨Z1260,Z5365,Z1260,Z1260⟩,⟨(R Z2214 u47 47),Z6738,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3162 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4630,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u94 Z1482 94),Z5605,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2532 113),(R (R Z6912 u82 82) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7679 u108 108),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4883 u72 72) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1825 36),(R Z6104 u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2755,Z7131,Z2755,Z2755⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3927,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,Z5236,Z1048,Z1048⟩,⟨(R u48 (R u36 Z2047 36) 48),Z6536,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨Z2972,(R (R Z7293 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R Z376 u24 24),(R Z4342 u106 106),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1302,(R Z5418 u90 90),Z1302,Z1302⟩,⟨(R Z2316 u47 47),(R Z6761 u82 82),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u94 Z3210 94),(R (R Z7537 u24 24) u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4754 u72 72) u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R Z5732 u106 106),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R u113 Z2568 113),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3376,Z7766,Z3376,Z3376⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5077,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1841 36),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u102 Z2791 102),Z7171,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4008 u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1083,(R Z5295 u106 106),Z1083,Z1083⟩,⟨(R Z2130 u106 106),Z6604,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7389 u108 108),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4422,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,(R Z5488 u106 106),Z1376,Z1376⟩,⟨(R u48 Z2352 48),(R (R Z6805 u24 24) u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3233 63),(R (R Z7554 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4785 u72 72) u90 90),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5838 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2633 113),(R Z7040 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,Z7852,Z3460,Z3460⟩⟩,⟨⟨Z917,(R Z5110 u90 90),Z917,Z917⟩,⟨(R u102 Z1954 102),Z6248,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2826 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3814,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z5178,Z973,Z973⟩,⟨(R u102 Z1974 102),(R (R Z6380 u24 24) u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2888,(R (R Z7233 u82 82) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R Z269 u38 38),Z4170,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1179 u88 88),(R Z5334 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2152,Z6700,Z2152,Z2152⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R Z7495 u24 24) u88 88),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4532,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R (R Z5566 u90 90) u106 106),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6873,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u127 Z3263 127),Z7617,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4838 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1810,Z6004,Z1810,Z1810⟩,⟨(R u49 Z2719 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5211,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2024,Z6422,Z2024,Z2024⟩,⟨(R u49 Z2932 49),(R Z7280 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4270,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,Z5370,Z1280,Z1280⟩,⟨(R Z2236 u108 108),(R Z6743 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4652 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1499,Z5646,Z1499,Z1499⟩,⟨(R u113 Z2538 113),Z6920,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R Z7736 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),(R Z4897 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1829 36),Z6120,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2771,Z7136,Z2771,Z2771⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3978 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1057,Z5252,Z1057,Z1057⟩,⟨(R u102 Z2059 102),Z6564,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2987 u60 60),(R (R Z7312 u24 24) u88 88),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z406,(R Z4377 u90 90),Z406,Z406⟩,⟨(R Z1311 u30 30),Z5443,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2327,(R Z6774 u108 108),Z2327,Z2327⟩,⟨Z3214,(R (R Z7542 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z647 79),(R Z4763 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R Z1552 u90 90) 94),Z5738,(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u113 Z2573 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,Z7780,Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5083,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1886,(R Z6188 u82 82),Z1886,Z1886⟩,⟨(R u102 Z2795 102),(R Z7178 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4026 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u94 Z1111 94),Z5302,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2135,Z6624,Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z465,Z4438,Z465,Z465⟩,⟨Z1390,Z5502,Z1390,Z1390⟩,⟨(R u48 Z2361 48),Z6811,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3241 63),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z702,(R Z4791 u72 72),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5846 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R Z7047 u82 82),Z2645,Z2645⟩,Z3489⟩,⟨⟨Z926,(R Z5120 u106 106),Z926,Z926⟩,⟨(R u102 Z1958 102),Z6314,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2841 127),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,Z5193,Z980,Z980⟩,⟨Z1978,(R (R Z6388 u24 24) u88 88),Z1978,Z1978⟩,⟨Z2899,(R Z7251 u82 82),Z2899,Z2899⟩⟩,⟨⟨(R Z273 u38 38),(R Z4198 u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1236,Z5341,Z1236,Z1236⟩,⟨Z2156,(R (R Z6717 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u63 Z3127 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4536,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1465,(R Z5580 u90 90),Z1465,Z1465⟩,⟨(R u49 Z2518 49),(R Z6884 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),(R Z7647 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4853 u72 72),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1815 u100 100),Z6042,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2733 113),Z7100,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5222 u90 90),Z1023,Z1023⟩,⟨Z2029,Z6438,Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R (R Z7285 u82 82) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4290,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),(R Z5397 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2241,(R Z6748 u82 82),Z2241,Z2241⟩,⟨Z3194,(R (R Z7527 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4663 u106 106),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u94 Z1534 94),(R Z5680 u106 106),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2544 49),Z6937,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z7755,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z757 79),(R Z5066 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1833 36),Z6142,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2779 u38 38),Z7157,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3990 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1069,Z5262,Z1069,Z1069⟩,⟨Z2087,Z6574,Z2087,Z2087⟩,⟨(R Z2991 u60 60),(R (R Z7316 u24 24) u88 88),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4390 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,Z5453,Z1356,Z1356⟩,⟨Z2342,(R (R Z6794 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u94 Z3218 94),(R (R Z7546 u24 24) u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4770 u72 72) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5746,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),(R Z6996 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3412,(R Z7833 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5091,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1900 102),(R Z6208 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2799 102),(R Z7186 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4038 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,(R Z5313 u90 90),Z1129,Z1129⟩,⟨Z2140,(R Z6636 u108 108),Z2140,Z2140⟩,⟨(R u124 Z3099 124),(R (R Z7407 u24 24) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z480 u12 12),Z4470,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1395,(R Z5518 u90 90),Z1395,Z1395⟩,⟨(R u102 Z2383 102),Z6816,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3250 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z706,(R Z4802 u72 72),Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5954,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2666 36),Z7065,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3496⟩,⟨⟨Z948,(R Z5141 u106 106),Z948,Z948⟩,⟨(R u102 Z1962 102),(R (R Z6350 u24 24) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2850 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30338 ok30338)
