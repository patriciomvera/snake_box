import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s27676 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 57349) (lf 57349)) (node (lf 1826959) (lf 8043744272225569259548) (lf 1826959) (lf 1826959)) (node (lf 51132458688525) (lf 990868890211549196) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927727) (lf 6789149498030877360148) (lf 7449927727) (lf 7449927727))) (node (node (lf 1122437) (lf 79170474893328) (lf 1122437) (lf 1122437)) (node (lf 16174817455) (lf 112163071557696) (lf 16174817455) (lf 16174817455)) (node (lf 48933972369477) (lf 1004411580500721714) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 765703201487142950) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520417976457) (lf 1135009371618508858) (lf 88520417976457) (lf 88520417976457)) (node (lf 136902151184567) (lf 8265123229802647207990) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605909) (lf 1099000918181838922) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 909824987169898546) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 7600923328666862616592) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 981902372551442516) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 9002857859474782650376) (lf 1925351) (lf 1925351)) (node (lf 3227927) (lf 990895279363031100) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3195229) (lf 1204363) (lf 1204363)) (node (lf 15100813457) (lf 16107044904) (lf 15100813457) (lf 15100813457)) (node (lf 120960038027460) (lf 882810540257738772) (lf 120960038027460) (lf 120960038027460)) (node (lf 1657386792662171728) (lf 801722102901522452) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13624500363) (lf 1008895937198424092) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322978) (lf 138552156323916) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995510293) (lf 1004423675531460664) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114361) (lf 846767995316830246) (lf 16712114361) (lf 16712114361))) (node (node (lf 12013723795) (lf 1117004870861127756) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109979) (lf 8043744292016778559552) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890977997) (lf 122609640243282) (lf 123709890977997) (lf 123709890977997)) (node (lf 1958111) (lf 7305793459875714990136) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663780156267462668) (lf 9150512881256066826256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 9150566962934502342742) (lf 1630279) (lf 1630279)) (node (lf 958565) (lf 7231871351402665394188) (lf 958565) (lf 958565)) (node (lf 3162411) (lf 945863681135755332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3260781) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1080977167783411752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998018190) (lf 1098959680724000788) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 7453331363877431509012) (lf 16577880243) (lf 16577880243))) (node (node (lf 702640716170477700) (lf 138551552344104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 958485) (lf 131955757547606) (lf 958485) (lf 958485)) (node (lf 999917328870719638) (lf 107758515519556) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 801734197529428010) (lf 16846250171) (lf 16846250171))) (node (node (lf 10256777044238822162438) (lf 1008926174237950042) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107741) (lf 1080976068271833164) (lf 8389107741) (lf 8389107741)) (node (lf 794719) (lf 6124949611188743929864) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 1098979471933440056) (lf 17249050849) (lf 17249050849))) (node (node (lf 121508719730837) (lf 85767544438812) (lf 121508719730837) (lf 121508719730837)) (node (lf 13289160840) (lf 860268901815189512) (lf 13289160840) (lf 13289160840)) (node (lf 15503777959) (lf 7305757406889440149516) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 111057922883658) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578863022218) (lf 123156980039726) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 47834460741651) (lf 91266713640998) (lf 47834460741651) (lf 47834460741651)) (node (lf 1135043461982863588) (lf 909808493958610964) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222791) (lf 15033720928) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 1116988373153251374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 122608834773062) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719037) (lf 7231952437086679138354) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12416458889) (lf 1008885487810969616) (lf 12416458889) (lf 12416458889)) (node (lf 1564859) (lf 1080977167783460942) (lf 1564859) (lf 1564859)) (node (lf 140752589668572) (lf 6936741458422261956616) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178761) (lf 9002893916859104002108) (lf 3178761) (lf 3178761))) (node (node (lf 778263) (lf 8265006121918684200988) (lf 778263) (lf 778263)) (node (lf 120410416439435) (lf 1004423672310235144) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 909804095912099852) (lf 16040943787) (lf 16040943787)) (lf 3260743)))) (node (node (node (node (lf 155655) (lf 3342675) (lf 155655) (lf 155655)) (node (lf 6509830173) (lf 9298167905236374257692) (lf 6509830173) (lf 6509830173)) (node (lf 44535388872717) (lf 1098983321835044876) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 7748380189865518874644) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 89620666974236) (lf 5033271307) (lf 5033271307)) (node (lf 16107700398) (lf 119859653066816) (lf 16107700398) (lf 16107700398)) (node (lf 64327672045651) (lf 1004418177570586674) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 9002812839971183280166) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1008911880586788928) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 918839882737614912) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 14965997648) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 97863783284786) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 9150449830861283524624) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 1135024762163740756) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 990866690986868744) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 891820485607211076) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 927841584031383592) (lf 1466531) (lf 1466531)) (node (lf 990904631520952460) (lf 1004411578487455764) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974511) (lf 6936804515414115024916) (lf 1974511) (lf 1974511))) (node (node (lf 42333143965709) (lf 548904) (lf 42333143965709) (lf 42333143965709)) (node (lf 466995) (lf 123159127523406) (lf 466995) (lf 466995)) (node (lf 102762974726248130400518164) (lf 1004411581171810364) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389615731) (lf 7453367402570055188518) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 1008919579315667022) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 9298167925027583557696) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733389981) (lf 120952655151192) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067577) (lf 882806687940509752) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 1080943082922999824) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504384708614) (lf 9150666042126304673878) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 6789203536828359393292) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 1098986069003272260) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 123151745450024) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523155985) (lf 860285396503117862) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 8117414150532183326740) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918820095354028164) (lf 12886237248) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 30239992635415) (lf 136354072559706) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 122608700555332) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727732084845) (lf 828755795293700138) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1761431) (lf 1117015865977405536) (lf 1761431) (lf 1761431)) (node (lf 139101174472861) (lf 8855401037858544992332) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843423) (lf 630578719991365640) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 990893079266000952) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615939732) (lf 105563585773596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291233317385855918146) (lf 860288693024784392) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712081637) (lf 846753703007846412) (lf 16712081637) (lf 16712081637)) (node (lf 3506497) (lf 120952453791824) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 112162400469046) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438002440724053245970) (lf 1099000915765919782) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138555110105316) (lf 990873288056635412) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1187857) (lf 16644333688) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 864791189650931766) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 1098987168514957382) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 828760193877082162) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101165137297544) (lf 105562780467216) (lf 101165137297544) (lf 101165137297544)) (node (lf 11806492703664705601592) (lf 8265105228598277226574) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 843877) (lf 9002812823478508863496) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 7748542341442337062972) (lf 3326217) (lf 3326217))) (node (node (lf 1319063) (lf 8265060165114212745244) (lf 1319063) (lf 1319063)) (node (lf 8634004080183119200394) (lf 1098953083654496264) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1126030764498567338) (lf 909804097791148044) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3195211)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 1319069) (lf 12482723880) (lf 1319069) (lf 1319069)) (node (lf 59929625468997) (lf 1004393986301149204) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911055) (lf 6936741465019331723284) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 837759151358033948) (lf 9597722763) (lf 9597722763)) (node (lf 16107700368) (lf 138551351017536) (lf 16107700368) (lf 16107700368)) (node (lf 64327135158293) (lf 122607492759602) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872496543863466033208) (lf 828753596807315494) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3422740499) (lf 927853686511222860) (lf 3422740499) (lf 3422740499)) (node (lf 103916399648939) (lf 8855365002464456196160) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 14966161488) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 990889780731117618) (lf 2105535) (lf 2105535))) (node (node (lf 33537050976269) (lf 7896125277042280857616) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565911115702338) (lf 1135026961187029076) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990819) (lf 1098953083654438920) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 909834882774548548) (lf 3490079) (lf 3490079)))) (node (node (node (lf 73733) (lf 3514795) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 105558753935400) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028331806795) (lf 945837291984273428) (lf 61028331806795) (lf 61028331806795)) (node (lf 7852679219) (lf 828743700665794580) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797112474236461060) (lf 113262784528424) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 958515) (lf 14362001492) (lf 958515) (lf 958515)) (node (lf 65426915254343) (lf 1004418178241675324) (lf 65426915254343) (lf 65426915254343)) (node (lf 8255135803) (lf 882796793678037030) (lf 8255135803) (lf 8255135803))) (node (node (lf 5704491029) (lf 123156241842260) (lf 5704491029) (lf 5704491029)) (node (lf 35738222026781) (lf 8043708269816829296716) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 134148203995224) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 9002902921859335503928) (lf 8658034801) (lf 8658034801))) (node (node (lf 88521223348365) (lf 9150548910053085855760) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893165191) (lf 9150593986731289870426) (lf 13893165191) (lf 13893165191)) (node (lf 13208400242012120989734) (lf 6936804511016068513804) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424565) (lf 909835983628353606) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966160039946) (lf 1117010363385823272) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 62128917192781) (lf 1004406082137194534) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727597867093) (lf 7748515297854340235284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301739535) (lf 13825761358) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 138553498501216) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054346977364) (lf 107759388057668) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 68727329235005) (lf 9002857878166480322602) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 702640712344371216) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898730652) (lf 9298140910026889052236) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1843297) (lf 666607517010395144) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 1098979471933669432) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 117658213859356) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 1004411577682149384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549855972) (lf 882782498147827724) (lf 136355549855972) (lf 136355549855972)) (node (lf 3195205) (lf 1098999263142838352) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740061023700435124228) (lf 3408255) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745452175) (lf 136351656640566) (lf 11745452175) (lf 11745452175)) (node (lf 120410953375891) (lf 93465736896554) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 8117513229723985657876) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035172900632860393480) (lf 918841538044854318) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558569) (lf 7896125297933001785398) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 1004418179181199434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 846774591849726002) (lf 1056891) (lf 1056891))) (node (node (lf 1946378251) (lf 123154966773776) (lf 1946378251) (lf 1946378251)) (node (lf 12953559225) (lf 9150566958536455831630) (lf 12953559225) (lf 12953559225)) (node (lf 942183) (lf 828737104132898824) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 990895278289190972) (lf 3293453) (lf 3293453))) (node (node (lf 1269911) (lf 8265069172313467502620) (lf 1269911) (lf 1269911)) (node (lf 44535388921925) (lf 1004400582834143244) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429788193594314408012) (lf 1098955282677628940) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 1319057) (lf 688168) (lf 1319057) (lf 1319057)) (node (lf 121509793849541) (lf 828743701672427540) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 6789203541226405904404) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 927831143905607708) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357227327506) (lf 119860458373196) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 64327403610181) (lf 882806688410271800) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775554745) (lf 7231970444888118886438) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10134659219) (lf 1008918477656555596) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393259) (lf 981890277923520576) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718491165) (lf 122609640079442) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056383) (lf 846777890384609336) (lf 2056383) (lf 2056383))) (node (node (lf 85835946946058649289785356) (lf 927820693713305616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681115943859833552900) (lf 1117024657037197396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 666609716570521612) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 990899676335702084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427527) (lf 963882476215304232) (lf 127005338427527) (lf 127005338427527)) (node (lf 113813078204559) (lf 122605479329812) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 828743702544842772) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720901) (lf 123158389325864) (lf 86321394720901) (lf 86321394720901)) (node (lf 958521) (lf 16643981396) (lf 958521) (lf 958521)) (node (lf 135804116164807) (lf 122608163848252) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 1098969576328790054) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 138551552344148) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 9298086866831360507980) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520860) (lf 1098999263142862940) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 945857082321141816) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682637) (lf 8855446040869469945872) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630405) (lf 122610311200831) (lf 1630405) (lf 1630405)) (node (lf 1892519) (lf 8117396131735627300876) (lf 1892519) (lf 1892519)) (node (lf 3391803) (lf 111057922818122) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 129204361715851) (lf 1135043453861691432) (lf 129204361715851) (lf 129204361715851)) (node (lf 12396716473473078771788) (lf 1004418176765280294) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 112434676557187077582389332) (lf 9002893894868871446548) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745239183) (lf 14362632278) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 864786791604420654) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 1099000917779185732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792886373586534460) (lf 1098971775352045610) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416376969) (lf 819734300642836496) (lf 12416376969) (lf 12416376969)) (node (lf 516155) (lf 9150666036628746534988) (lf 516155) (lf 516155)) (node (lf 106389051217826615441096736) (lf 747672310303211528) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3285391) (lf 7748515319844572790844) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 136349911810076) (lf 221207) (lf 221207)) (node (lf 129207314784459) (lf 1004418174752014344) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960523) (lf 882782500026875916) (lf 7449960523) (lf 7449960523)) (node (lf 3342661) (lf 9003002015344788996178) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9731907719) (lf 10939924496) (lf 9731907719) (lf 9731907719)) (node (lf 16040452239) (lf 123157785346106) (lf 16040452239) (lf 16040452239)) (node (lf 1089988771729391762) (lf 1004406082942500914) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130775) (lf 1098959680724205588) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035389081661512728584) (lf 1008913531129298998) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 8120705081) (lf 1008906378532257846) (lf 8120705081) (lf 8120705081)) (node (lf 53332555817045) (lf 1004423676739420234) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 9002857882564526833714) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 783705505637187600) (lf 6107389979) (lf 6107389979)) (node (lf 17248559289) (lf 9298167932724164952142) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 7231970428395444469768) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 9002956967253887303740) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 1008892084881096732) (lf 1237135) (lf 1237135)) (node (lf 51132458688581) (lf 76972189941772) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211051) (lf 76973062422540) (lf 7584211051) (lf 7584211051)) (lf 3178833))))) (node (node (node (node (node (lf 90117) (lf 3195219) (lf 90117) (lf 90117)) (node (lf 8191210140627507527822) (lf 8265105201110486532124) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710733) (lf 1004423672578670604) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 6936723450620822208532) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187977) (lf 107212048072720) (lf 1187977) (lf 1187977)) (node (lf 16174669969) (lf 113262583201856) (lf 16174669969) (lf 16174669969)) (node (lf 64327403610195) (lf 1004413779524010034) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781943) (lf 6789203551122010554406) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 918839888039215168) (lf 9731940489) (lf 9731940489)) (node (lf 16711622839) (lf 9150666024534118629430) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294557) (lf 115455096930384) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 9002920932959310135346) (lf 974943) (lf 974943))) (node (node (lf 12550627475) (lf 864770298930003984) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 1008923970718318676) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 882780299124572168) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 9003002003250161090620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3277149) (lf 1335435) (lf 1335435)) (node (lf 15101075617) (lf 16643981352) (lf 15101075617) (lf 15101075617)) (node (lf 990904631520952460) (lf 882786897200971796) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161132323242064) (lf 7748434233061047418900) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1155085) (lf 1116999920441557020) (lf 1155085) (lf 1155085)) (node (lf 1089971177395601554) (lf 13825114190) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045589) (lf 1099000916973879352) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018041) (lf 8117414160427787976742) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161207443) (lf 1135019269370642508) (lf 14161207443) (lf 14161207443)) (node (lf 7010609527555859234970) (lf 9150548936441364922432) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218715) (lf 1098993770618060882) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958079) (lf 7453367412465659838520) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736230924) (lf 963849490866536464) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027736550504854511682) (lf 9298140915524447191126) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 827461) (lf 747674509326467084) (lf 827461) (lf 827461)) (node (lf 3195179) (lf 9002956971651933814852) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1117005965339246632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 1098983322371915796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 846758099175309332) (lf 16846315731) (lf 16846315731))) (node (node (lf 7526974222789667537028) (lf 11678277678) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11363716799950966112276) (lf 136353804124246) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1108007568553951382) (lf 945863680263340100) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 9002812842170206535722) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237139) (lf 1008926176385433690) (lf 1237139) (lf 1237139)) (node (lf 106115557187741) (lf 1117004865827668044) (lf 106115557187741) (lf 106115557187741)) (node (lf 778331) (lf 6789032397843495747592) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 945857082723811384) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730829) (lf 95667980976156) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663051) (lf 666607518017028104) (lf 1663051) (lf 1663051)) (node (lf 16712081639) (lf 846753701128798220) (lf 16712081639) (lf 16712081639)) (node (lf 3408193) (lf 1098989367538155594) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 131953073193006) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 122606687453222) (lf 63228026216531) (lf 63228026216531)) (node (lf 138555110105330) (lf 909808494495481876) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13892706439) (lf 15033983072) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 1135002771931168814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 990900776048754758) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664395965) (lf 7305739413381651562546) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 828750302433935496) (lf 1080943082922639376) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1564855) (lf 1117005965339295822) (lf 1564855) (lf 1564855)) (node (lf 123709958095008) (lf 765686708812726280) (lf 123709958095008) (lf 123709958095008)) (node (lf 3211529) (lf 7453376421863937851452) (lf 3211529) (lf 3211529))) (node (node (lf 778255) (lf 9150449837458353291292) (lf 778255) (lf 778255)) (node (lf 129207314768011) (lf 74774039224328) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250187) (lf 7748542315054057996300) (lf 16846250187) (lf 16846250187)) (lf 3293511)))) (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 4362346513) (lf 9298275991627431346204) (lf 4362346513) (lf 4362346513)) (node (lf 59929625501773) (lf 1098955282677751820) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194287) (lf 747678907909849108) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 10940022812) (lf 2885902347) (lf 2885902347)) (node (lf 16107552912) (lf 123158187999296) (lf 16107552912) (lf 16107552912)) (node (lf 51132995624981) (lf 105015306551346) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259515480) (lf 6936804525309719674918) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1543675923) (lf 1080969474624847936) (lf 1543675923) (lf 1543675923)) (node (lf 33539064487979) (lf 927847081992372288) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555767837) (lf 120952655151184) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 1098976173398556722) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 9298023783451228373008) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 1008926169741606996) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 74774039101448) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 9002902928456405270596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 827433) (lf 1008906378532012072) (lf 827433) (lf 827433)) (node (lf 120960037978252) (lf 909808494965243924) (lf 120960037978252) (lf 120960037978252)) (node (lf 2105585) (lf 7231952420594004721684) (lf 2105585) (lf 2105585))) (node (node (lf 9887797105876965343236) (lf 107214597963816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3825623061) (lf 131955220676686) (lf 3825623061) (lf 3825623061)) (node (lf 1761367) (lf 1004413780195098684) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 882796791798988838) (lf 8389615723) (lf 8389615723))) (node (node (lf 7748434236364146507923) (lf 1080977171206242382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 9298276011418640646208) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 122610311200856) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 8117450199120411656248) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386186381) (lf 1116971880478834704) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768159698950) (lf 9298239994716249522262) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 6936777489418304241676) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 990899677409542212) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 3825541129) (lf 136347495596072) (lf 3825541129) (lf 3825541129)) (node (lf 62128917192783) (lf 1004400584578973734) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 846758101054357524) (lf 2007157) (lf 2007157))) (node (node (lf 918820095555379332) (lf 13087801408) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 93696104730989123407855638) (lf 138553095848026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882133) (lf 990899676537126980) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926889558125) (lf 828755795830571050) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159251) (lf 1135043458626453624) (lf 12282159251) (lf 12282159251)) (node (lf 105565801365660) (lf 9150548943038434689100) (lf 105565801365660) (lf 105565801365660)) (node (lf 1827035) (lf 6789068426640514777096) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 101162318233656) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117414157133615939724) (lf 112160655638556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99739700883462732043010058) (lf 1004406080123928584) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974501) (lf 9002857861673805905932) (lf 1974501) (lf 1974501)) (node (lf 3522881) (lf 7248478288) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 12214501430) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 882798991828877354) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 81371108868116) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 16644595832) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543159) (lf 9150449851752004452406) (lf 4362543159) (lf 4362543159)) (node (lf 138003407855819) (lf 1099000917913403462) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606779068) (lf 828760195219259442) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 101165808402568) (lf 112159850332176) (lf 101165808402568) (lf 101165808402568)) (node (lf 96718788228421268288241696) (lf 9150548944137946316878) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876645) (lf 6936804508817045258248) (lf 876645) (lf 876645)) (node (lf 3440907) (lf 909830484728037436) (lf 3440907) (lf 3440907))) (node (node (lf 1319055) (lf 9298077833243826683932) (lf 1319055) (lf 1319055)) (node (lf 8634058123378647646346) (lf 1099000913752653832) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930667) (lf 76971720179724) (lf 68727060930667) (lf 68727060930667)) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 10805813393) (lf 12885426216) (lf 10805813393) (lf 10805813393)) (node (lf 51132458639373) (lf 860285395295158292) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 765693305882492948) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 878304192388087836) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 113263388508236) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 1098983324385181746) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872528070710259286072) (lf 8117396146029278461990) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5570224147) (lf 112163272949836) (lf 5570224147) (lf 5570224147)) (node (lf 103916399648923) (lf 9150512907644345892928) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556749) (lf 134148203995216) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056439) (lf 1098976173398622258) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 8265060158517142978576) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953868503918561476612) (lf 1080987063388209236) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1597603) (lf 6789068428839538032652) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 8117477227315245695044) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 25841275035655) (lf 1116998268757737512) (lf 25841275035655) (lf 25841275035655)) (node (lf 61028331806791) (lf 1004418175557320724) (lf 61028331806791) (lf 61028331806791)) (node (lf 7718199347) (lf 7748461254658811691028) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720907) (lf 10939433000) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852154901) (lf 14630469716) (lf 7852154901) (lf 7852154901)) (node (lf 48934106488855) (lf 122608163684412) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599027) (lf 9002893904764476096550) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312403) (lf 123158389325908) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311931) (lf 8265069198701746569292) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053652125) (lf 134155384815704) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034785) (lf 909828285167910968) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914654638229) (lf 9298122862643030704144) (lf 103914654638229) (lf 103914654638229)) (node (lf 15503909063) (lf 9298167939321234718810) (lf 15503909063) (lf 15503909063)) (node (lf 1958119) (lf 7231952416195958210572) (lf 1958119) (lf 1958119)) (node (lf 3359031) (lf 990900775847329862) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966965346314) (lf 1008926169741606952) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 53331750395921) (lf 882796792805621798) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389599349) (lf 882786896731209748) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301985295) (lf 13826023502) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 136355548954736) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549304248956297302) (lf 122608700719172) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68726792364093) (lf 882798990822244394) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 8264843985735028801552) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198940) (lf 8855446073854818779212) (lf 138551150198940) (lf 138551150198940)) (node (lf 53332555800657) (lf 666607517547266056) (lf 53332555800657) (lf 53332555800657)) (node (lf 3187075) (lf 7305793462074738245692) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 119857237147676) (lf 270359) (lf 270359)) (node (lf 120410416455883) (lf 909801897895477256) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 7748515293456293724172) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 134148204101712) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188959098322862084) (lf 3441023) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040452267) (lf 138550679928886) (lf 16040452267) (lf 16040452267)) (node (lf 133605361344659) (lf 860288695843356722) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986667575) (lf 9002956945263654748180) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907356971112272592904) (lf 1008913530592428078) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524816023607) (lf 8265060179407863906358) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 111057050468426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 846774592386596914) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 131951059927056) (lf 3959660571) (lf 3959660571)) (node (lf 12953559201) (lf 9298140911126400680014) (lf 12953559201) (lf 12953559201)) (node (lf 942187) (lf 8117396129536604045320) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 103361341423676) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 9150512887853136592924) (lf 1269903) (lf 1269903)) (node (lf 51132727140427) (lf 1004406080392364044) (lf 51132727140427) (lf 51132727140427)) (node (lf 13429788191944845590604) (lf 945832894810177548) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 1581217) (lf 14362001448) (lf 1581217) (lf 1581217)) (node (lf 112713566560397) (lf 1004403881905946644) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946257) (lf 6936777493816350752788) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624270987) (lf 89620667334684) (lf 13624270987) (lf 13624270987)) (node (lf 102816619585683) (lf 123158993305676) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972254741) (lf 1004418177973239864) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130745) (lf 7453331373773036159014) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403094675) (lf 1008918479804039244) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393243) (lf 1080969471202066496) (lf 138001394393243) (lf 138001394393243)) (node (lf 105181121531399715726983244) (lf 990907373118521426) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023663) (lf 846777890921480248) (lf 2023663) (lf 2023663))) (node (node (lf 85837127537679366701088780) (lf 7896134284241535614992) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15369609413) (lf 1135039055815114836) (lf 15369609413) (lf 15369609413)) (node (lf 7315693637) (lf 9002677717688710758412) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 107759387934788) (lf 3326245) (lf 3326245)))) (node (node (node (lf 172037) (lf 3506535) (lf 172037) (lf 172037)) (node (lf 819750800901554310) (lf 1008918473160097832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998051014) (lf 990873288258060308) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 9002839851673342902292) (lf 16443662547) (lf 16443662547))) (node (node (lf 112709673787525) (lf 131952334995496) (lf 112709673787525) (lf 112709673787525)) (node (lf 499733) (lf 16912449620) (lf 499733) (lf 499733)) (node (lf 118211661586583) (lf 1099000917242314812) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 9002956955159259398182) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838659603) (lf 1008923975214694486) (lf 5838659603) (lf 5838659603)) (node (lf 4362575901) (lf 963882476215369804) (lf 4362575901) (lf 4362575901)) (node (lf 1135028616763637916) (lf 1099000919389798492) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8657838145) (lf 101160975990840) (lf 8657838145) (lf 8657838145))) (node (node (lf 121508719763613) (lf 9150593946049359642640) (lf 121508719763613) (lf 121508719763613)) (node (lf 13356277897) (lf 12818677855) (lf 13356277897) (lf 13356277897)) (node (lf 16040911047) (lf 828739304498331660) (lf 16040911047) (lf 16040911047)) (node (lf 3440955) (lf 1098989367538090058) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 3473785) (lf 10134560903) (lf 10134560903)) (node (lf 837765199679471754) (lf 105564793733166) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396644407632502292496) (lf 91265841168422) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 139104933028083) (lf 891794095449096212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892722831) (lf 14362894422) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418983) (lf 918829987132964910) (lf 135801968418983) (lf 135801968418983)) (node (lf 104575551798932480008470554) (lf 108858027147334) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245789) (lf 990885382684606506) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805747849) (lf 864770297587630096) (lf 10805747849) (lf 10805747849)) (node (lf 516151) (lf 963883575726997582) (lf 516151) (lf 516151)) (node (lf 106390194929471084095537184) (lf 747672310840082440) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293443) (lf 882808886963765308) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 138548935098396) (lf 221199) (lf 221199)) (node (lf 120410282221707) (lf 74773166751752) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255266891) (lf 9002893890470824935436) (lf 8255266891) (lf 8255266891)) (node (lf 3162439) (lf 120953527566424) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9731907719) (lf 13087408144) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971407) (lf 131953878499386) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970752647314) (lf 882810542271004722) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130743) (lf 9003001981259928535060) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035389081661512712200) (lf 864793393975787578) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 8120639529) (lf 1116992771199762486) (lf 8120639529) (lf 8120639529)) (node (lf 53332555817037) (lf 111057922941002) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007727) (lf 882803388868755506) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 7084369458605781860368) (lf 10537361555) (lf 10537361555)) (node (lf 9445602264933595545760) (lf 9150666037728258162766) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 846751502105542664) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 990895278289256508) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 1080949679992766492) (lf 1564823) (lf 1564823)) (node (lf 59928551710789) (lf 945832893937762316) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211047) (lf 990868891083964428) (lf 7584211047) (lf 7584211047)) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 155653) (lf 155653)) (node (lf 2214830097) (lf 8265123215508996046876) (lf 2214830097) (lf 2214830097)) (node (lf 51132727140421) (lf 76973062479884) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194347) (lf 7231871355800711905300) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 1008895936393117712) (lf 1138699) (lf 1138699)) (node (lf 16174817425) (lf 12885590080) (lf 16174817425) (lf 16174817425)) (node (lf 48933972369429) (lf 97862910869554) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577650871) (lf 6936777503711955402790) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 927847087293972544) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 1008908577555513402) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605853) (lf 122609640030288) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 97862441107506) (lf 909407) (lf 909407))) (node (node (lf 14698111123) (lf 8265006115321614434320) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 1080981565829988436) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 882780299661443080) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 1098981670956924988) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 16912449576) (lf 1368227) (lf 1368227)) (node (lf 112713499443340) (lf 1004410478975811604) (lf 112713499443340) (lf 112713499443340)) (node (lf 1657395039200723024) (lf 801722103438393364) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 15944059559947) (lf 1134996726765027356) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089973376418857106) (lf 117661569302606) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 882808887433527356) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284664) (lf 846767996659007526) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013756563) (lf 981897979403911246) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 8855446067257749012544) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977949) (lf 1098993765584724050) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 882806687403638840) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 981863889644453904) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027664488512300269574) (lf 8855446079352376918102) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2007269) (lf 747674511205515276) (lf 2007269) (lf 2007269)) (node (lf 3309867) (lf 990899676335767620) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 3825541159) (lf 1135020364117164072) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412365) (lf 1098959680724262932) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 7748479269057321205780) (lf 16846315699) (lf 16846315699))) (node (node (lf 918813498284261508) (lf 12215148598) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1004418178778546244) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 6936804527508742930474) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237127) (lf 1080987066810892384) (lf 1237127) (lf 1237127)) (node (lf 139101174472891) (lf 1135019264605585484) (lf 139101174472891) (lf 139101174472891)) (node (lf 778327) (lf 6936606350433440595976) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 8117513249515194957880) (lf 17249018097) (lf 17249018097))) (node (node (lf 6936696433977169445004) (lf 100066027552796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 50033081294923) (lf 1004393985495842824) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974503) (lf 7748479264659274694668) (lf 1974503) (lf 1974503)) (node (lf 3440961) (lf 990902975944425546) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 1098983323579875366) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136355885498596) (lf 9002920916466635718676) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13892968591) (lf 16107462768) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 8265123225404600696878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 1004423676470984774) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 828760193340211250) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 87970997764232) (lf 1116971880478474256) (lf 87970997764232) (lf 87970997764232)) (node (lf 1564847) (lf 1135020364117213262) (lf 1564847) (lf 1564847)) (node (lf 1153045214564941984) (lf 6936777487219280986120) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227913) (lf 891816085681651772) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572614215221262) (lf 918820091528314908) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478226456770) (lf 122604674187272) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250155) (lf 909804096448970764) (lf 16846250155) (lf 16846250155)) (lf 3342663)))) (node (node (node (node (lf 9518817189505810874372) (lf 3359063) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 6509830161) (lf 11677319208) (lf 6509830161) (lf 6509830161)) (node (lf 51132727140365) (lf 1099000914021089292) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943823) (lf 9002758786880050085908) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 10469531676) (lf 5033517067) (lf 5033517067)) (node (lf 131954281660560) (lf 131954281152576) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158341) (lf 122607492595762) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 7231952430489609371686) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3422724115) (lf 1135012670153392192) (lf 3422724115) (lf 3422724115)) (node (lf 67623924949035) (lf 8043708263219759530048) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057741) (lf 122610311200848) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105583) (lf 945853784188928050) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 7600977371862391160848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 1080983764853276756) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1098953083654373384) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 909834882237677636) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 160535408869380) (lf 1116992771199516712) (lf 160535408869380) (lf 160535408869380)) (node (lf 1695823) (lf 81370236452884) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 7305739396888977145876) (lf 1990771) (lf 1990771))) (node (node (lf 9887797112474236461066) (lf 107214866432040) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 499763) (lf 136353267253326) (lf 499763) (lf 499763)) (node (lf 48934106587207) (lf 103360469008444) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 7748515307749944885286) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 117660831105108) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 927853679062138956) (lf 1548349) (lf 1548349)) (node (lf 139103322218701) (lf 7248535640) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658067553) (lf 882806689282687032) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230797) (lf 1134986279256752144) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430101703) (lf 9298276023513268551766) (lf 14430101703) (lf 14430101703)) (node (lf 7986798663) (lf 801717704855011340) (lf 7986798663) (lf 7986798663)) (node (lf 3506479) (lf 9003002007648207601732) (lf 3506479) (lf 3506479)))) (node (node (node (lf 882786900221427845) (lf 3539313) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 58827831894059) (lf 138546787287080) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412305) (lf 860288695038050342) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131123) (lf 9002857866071852417044) (lf 8121131123) (lf 8121131123))) (node (node (lf 1171471) (lf 13691543628) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 131956428636256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 1004423676336767044) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329366109) (lf 9002839863767970807850) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 85771570872336) (lf 14429642899) (lf 14429642899)) (node (lf 138551351550138) (lf 9298122895628379537484) (lf 138551351550138) (lf 138551351550138)) (node (lf 1827031) (lf 6936642379230459625480) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 1098979471933505592) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414155484147122316) (lf 113260167282716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291179273090748661770) (lf 882780300131205128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040037) (lf 7305793435686459179020) (lf 2040037) (lf 2040037)) (node (lf 3547567) (lf 134148203937872) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 123157516910646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222074355730) (lf 93464864358442) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147495) (lf 1098959680724140052) (lf 8121147495) (lf 8121147495))) (node (node (lf 44531361882121) (lf 16912769148) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655849) (lf 7600977392753112088630) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675210) (lf 111057050402890) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054572732) (lf 9002839868166017318962) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 101165808386184) (lf 113259361976336) (lf 101165808386184) (lf 101165808386184)) (node (lf 11806492703664705601568) (lf 9298122896727891165262) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942181) (lf 7231952413996934955016) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 8117477222917199183932) (lf 3178765) (lf 3178765))) (node (node (lf 1564833) (lf 927827290783072284) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 860268902083624972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 990868890010124300) (lf 68727060930637) (lf 68727060930637)) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 1335429) (lf 1335429)) (node (lf 12953329821) (lf 13690830888) (lf 12953329821) (lf 12953329821)) (node (lf 59928551661581) (lf 1004400583371014164) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040714415) (lf 765693306419363860) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 864780749122306076) (lf 11476770955) (lf 11476770955)) (node (lf 3959873587) (lf 13690896460) (lf 3959873587) (lf 3959873587)) (node (lf 64327672078421) (lf 1099000916571226162) (lf 64327672078421) (lf 64327672078421)) (node (lf 13872528070710125068344) (lf 828753598149492774) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 5570453523) (lf 963882483530252364) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393267) (lf 9298086860234290741312) (lf 138001394393267) (lf 138001394393267)) (node (lf 51132995575837) (lf 134155384815696) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056431) (lf 9003001997752602951730) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 8855355968876922372112) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940561512599404548) (lf 1117015860944044116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8929278100447367282850) (lf 6936642381429482881036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 909834884116725828) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794660253702) (lf 927853678659469352) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100949364644900102929465358) (lf 105013293285396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111830139851395719213236274) (lf 828743701202665492) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 112709673787531) (lf 119859854393384) (lf 112709673787531) (lf 112709673787531)) (node (lf 499769) (lf 15033172052) (lf 499769) (lf 499769)) (node (lf 103367511432038939215151174) (lf 990895278490615868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980599019) (lf 91265371340838) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312389) (lf 131954482479188) (lf 10537312389) (lf 10537312389)) (node (lf 4094124061) (lf 8855365009061525962828) (lf 4094124061) (lf 4094124061)) (node (lf 1135030266232520908) (lf 120953527591004) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8658034753) (lf 909828285704781880) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506840682645) (lf 8265123208911926280208) (lf 121506840682645) (lf 121506840682645)) (node (lf 14430036103) (lf 9150666047623862812768) (lf 14430036103) (lf 14430036103)) (node (lf 2023655) (lf 828739302619283468) (lf 2023655) (lf 2023655)) (node (lf 3424567) (lf 108858899562566) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3375481) (lf 2617434119) (lf 2617434119)) (node (lf 102816082649227) (lf 1080987063388209192) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843418129) (lf 1004410480183771174) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131093) (lf 8117450179329202356244) (lf 8121131093) (lf 8121131093))) (node (node (lf 9731956875) (lf 1335380) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 138554572243056) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1098986074036666436) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 93464394596394) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10134659209) (lf 9297861653864642740240) (lf 10134659209) (lf 10134659209)) (node (lf 138551351550108) (lf 9150593979034708475980) (lf 138551351550108) (lf 138551351550108)) (node (lf 70925010280529) (lf 9002677715489687502856) (lf 70925010280529) (lf 70925010280529)) (node (lf 3219847) (lf 7453367414664683094076) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 123155772080156) (lf 270351) (lf 270351)) (node (lf 129206509478091) (lf 74773166686216) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742795) (lf 882782498684698636) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 990907372917162066) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745419407) (lf 105565599039546) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113218) (lf 1004403883919212594) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130803) (lf 990873288056700948) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035389073414974177288) (lf 918841538581725238) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279136297) (lf 8855355989767643299894) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 122609103208522) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 8117414167024857743410) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 136349106503696) (lf 6107144219) (lf 6107144219)) (node (lf 17248559293) (lf 8855446074954330406990) (lf 17248559293) (lf 17248559293)) (node (lf 13060808272824844976194) (lf 828737105475076104) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3375377) (lf 1098981670956695612) (lf 3375377) (lf 3375377))) (node (node (lf 1564827) (lf 963856087936303132) (lf 1564827) (lf 1564827)) (node (lf 59928820162635) (lf 882782499154460684) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429788193594314358860) (lf 9002956940865608237068) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 1843361) (lf 14630469672) (lf 1843361) (lf 1843361)) (node (lf 121509793849485) (lf 846758100181942292) (lf 121509793849485) (lf 121509793849485)) (node (lf 70926084186193) (lf 7231925398996240449556) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 11476885643) (lf 107212853379100) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 131955086458956) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327403610133) (lf 105015709204536) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249018101) (lf 846767994779959334) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013707411) (lf 1080976071694614604) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 1116998268757901376) (lf 102816351084699) (lf 102816351084699)) (node (lf 105180088500219139439820828) (lf 1004423677276291154) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023647) (lf 8117414170323392626744) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 8265069165716397735952) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13758931077) (lf 1135043453861691476) (lf 13758931077) (lf 13758931077)) (node (lf 893029) (lf 6789149493632830849036) (lf 893029) (lf 893029)) (node (lf 3162407) (lf 1098986069003206724) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652258) (lf 1080976068271767592) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 999912930287337614) (lf 1004423673115541524) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 7231970434992514236436) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479126669) (lf 131954482479144) (lf 112710479126669) (lf 112710479126669)) (node (lf 958525) (lf 119861129461846) (lf 958525) (lf 958525)) (node (lf 135804116164759) (lf 1004411581708681284) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315707) (lf 1098969576328855590) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838659591) (lf 1008923977362178134) (lf 5838659591) (lf 5838659591)) (node (lf 8389140541) (lf 981896874993287244) (lf 8389140541) (lf 8389140541)) (node (lf 1135030266232406172) (lf 134148204101727) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 17249050873) (lf 990893079265935416) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386137229) (lf 9150666003643397701648) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630345) (lf 134153237332063) (lf 1630345) (lf 1630345)) (node (lf 16040911015) (lf 9002839847275296391180) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 945866979670638666) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (node (lf 1053944579064422562) (lf 112161863598126) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1728595) (lf 122606687289382) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 891794095985967124) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 14631067738) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418967) (lf 927837186387722286) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608357357961242) (lf 1004418178912763974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 1098971775352111146) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12416458901) (lf 918813493921382416) (lf 12416458901) (lf 12416458901)) (node (lf 516143) (lf 981897974504915022) (lf 516143) (lf 516143)) (node (lf 106390194929471084095471648) (lf 747672312182259720) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3318163) (lf 8117450201319434911804) (lf 3318163) (lf 3318163))) (node (node (lf 778267) (lf 783712102706954268) (lf 778267) (lf 778267)) (node (lf 129206375243915) (lf 122604674023432) (lf 129206375243915) (lf 129206375243915)) (node (lf 7181262891) (lf 7453376395475658784780) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 1098999263142838360) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 918841536031588368) (lf 1122439) (lf 1122439)) (node (lf 8781505959233624260750) (lf 136351925076026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 882803389875388466) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 1098959680724369428) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956877) (lf 918841538850160698) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023593) (lf 8043744286519220420662) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057755) (lf 122609103372362) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 9002893911361545863218) (lf 1007711) (lf 1007711))) (node (node (lf 10537361547) (lf 7527091316375616405520) (lf 10537361547) (lf 10537361547)) (node (lf 1597507) (lf 9298239990318203011150) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 846751502642413576) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 103361341489212) (lf 3522833) (lf 3522833))) (node (node (lf 1826967) (lf 1116978477548601372) (lf 1826967) (lf 1826967)) (node (lf 42336231399437) (lf 1004418175020449804) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 9003001976861882023948) (lf 7584211023) (lf 7584211023)) (lf 3244369))))) (node (node (node (node (node (lf 90119) (lf 3277139) (lf 90119) (lf 90119)) (node (lf 4362346525) (lf 9298140883638609985564) (lf 4362346525) (lf 4362346525)) (node (lf 59928820162629) (lf 122604942622732) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 747678907372978196) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 1008913528579162128) (lf 2885787659) (lf 2885787659)) (node (lf 12886327440) (lf 117660629778496) (lf 12886327440) (lf 12886327440)) (node (lf 51132995625029) (lf 122607492530226) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150697582724241866934) (lf 801731998506172454) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 720655664502898824) (lf 105564055699520) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136352328261814) (lf 8043744288718243676218) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555767885) (lf 6376063056) (lf 53332555767885) (lf 53332555767885)) (node (lf 115457138689183988937637950) (lf 990889780731052082) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 8855301925681393827856) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 1117010363385823316) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 9002893888271801679880) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 7453376426261984362564) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 864791188308672552) (lf 1400995) (lf 1400995)) (node (lf 120960038027404) (lf 891794096455729172) (lf 120960038027404) (lf 120960038027404)) (node (lf 1657395039200706640) (lf 9002812830075578630164) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 15944059559941) (lf 1335336) (lf 15944059559941) (lf 15944059559941)) (node (lf 8929061901273685835922) (lf 119860592590926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 1004410481660166204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 9002857875967457067046) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 1008919577168183374) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 9150593972437638709312) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766861) (lf 1099000918718709842) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105473) (lf 7748515317645549535288) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186389) (lf 1008885487811330064) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736546106338197510) (lf 9298167937122211463254) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876165) (lf 765688907835981836) (lf 1876165) (lf 1876165)) (node (lf 3326251) (lf 107759388000324) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 2751782921) (lf 117653516222504) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434573) (lf 1099000914557960212) (lf 62127843434573) (lf 62127843434573)) (node (lf 16309182643) (lf 846758099712180244) (lf 16309182643) (lf 16309182643))) (node (node (lf 918820095555379338) (lf 12483584058) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65424767508519) (lf 131956025983066) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 107758515585092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 7231952432688632627242) (lf 2072701) (lf 2072701))) (node (node (lf 1499287) (lf 1080987068958376032) (lf 1499287) (lf 1499287)) (node (lf 139100906021021) (lf 8265105227498765598796) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 7231754255613330292744) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 9002956965054864048184) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117288054694580748428) (lf 102265050841116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979639883) (lf 1004400582565707784) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040039) (lf 846753701665669132) (lf 2040039) (lf 2040039)) (node (lf 3473729) (lf 990907372917112912) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 105565330604086) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 1098969576328912934) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138554908754148) (lf 81369766690836) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7600842263877932630150) (lf 16107724912) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 7600923349557583544374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 108858899685446) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975676) (lf 7748461271151486107698) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 101165808402580) (lf 100065222246416) (lf 101165808402580) (lf 101165808402580)) (node (lf 11806208975238779568160) (lf 8043744299713359953998) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 140752589668512) (lf 801715505831755784) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293449) (lf 9002902924058358759484) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 7896125283639350624284) (lf 1319067) (lf 1319067)) (node (lf 8043708269824413548682) (lf 1098983321566609416) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772246187) (lf 8117477196528920117260) (lf 15772246187) (lf 15772246187)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 6510092321) (lf 12214255656) (lf 6510092321) (lf 6510092321)) (node (lf 59928820162573) (lf 860278798225293332) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 6789167512429386874900) (lf 16040943791) (lf 16040943791))) (node (node (lf 80396297311661228071944203) (lf 13087506460) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131954281660560) (lf 136352327729216) (lf 131954281660560) (lf 131954281660560)) (node (lf 46734814781461) (lf 1004423675128807474) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950812216) (lf 828753596270444582) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570207763) (lf 927853684363739212) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 8265069192104676802624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555702301) (lf 7248535632) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105567) (lf 9002956961756329164850) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 918813494458548240) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1117012562409111636) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 9002956938666584981512) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 7748542345840383574084) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 927847081589604392) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 945860935041040404) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 7453313349478921994260) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887797112474035109892) (lf 113260637044776) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 417813) (lf 138552290541646) (lf 417813) (lf 417813)) (node (lf 48934106587159) (lf 122608163618876) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615675) (lf 882796792335859750) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946329107) (lf 119857706909780) (lf 1946329107) (lf 1946329107)) (node (lf 4362575931) (lf 7896134317226884448332) (lf 4362575931) (lf 4362575931)) (node (lf 123709890863261) (lf 134153237332056) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658067521) (lf 9002893914660080746552) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730843) (lf 8265105194513416765456) (lf 121508719730843) (lf 121508719730843)) (node (lf 15503843527) (lf 8855446081551400173658) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 9002812825677532119052) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 1098986069003436100) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (node (lf 1342130966965370923) (lf 1008923970718318632) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 62127843434513) (lf 860290894061338662) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566579) (lf 882786896194338836) (lf 8389566579) (lf 8389566579))) (node (node (lf 3154255887) (lf 13691805772) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 136354475212896) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 107764958199876) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329366077) (lf 7231970447087142141994) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 7084252365015470014480) (lf 12282159239) (lf 12282159239)) (node (lf 1135012671898730652) (lf 8265123241897275113548) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827023) (lf 7231790284410349322248) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 9003002001051137835064) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414157133615890572) (lf 10469670940) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99740291233316286277107722) (lf 1004410478170505224) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2040049) (lf 7453367388276404027404) (lf 2040049) (lf 2040049)) (node (lf 3178821) (lf 120953527566416) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541129293831) (lf 3383707) (lf 22541129293831) (lf 22541129293831)) (node (lf 11745452199) (lf 131953610063926) (lf 11745452199) (lf 11745452199)) (node (lf 133605361377491) (lf 1004423674591936554) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 945837291514511380) (lf 8121147479) (lf 8121147479))) (node (node (lf 44532435656717) (lf 16913031292) (lf 44532435656717) (lf 44532435656717)) (node (lf 8120639543) (lf 918834385179476022) (lf 8120639543) (lf 8120639543)) (node (lf 8191345281055680184474) (lf 122609103142986) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204125884) (lf 7231970451485188653106) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1946378259) (lf 9664364560) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705568800) (lf 8265123242996786741326) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876647) (lf 828737103596027912) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 103359999246396) (lf 3244301) (lf 3244301))) (node (node (lf 1826977) (lf 8043708243428550230044) (lf 1826977) (lf 1826977)) (node (lf 1679437) (lf 666609717040283660) (lf 1679437) (lf 1679437)) (node (lf 13429734148749317144652) (lf 76973062357004) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 15100813469) (lf 13825065000) (lf 15100813469) (lf 15100813469)) (node (lf 59929625468941) (lf 860288693830090772) (lf 59929625468941) (lf 59929625468941)) (node (lf 8855513644349823500462) (lf 9002776801278559600660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 918841536836894748) (lf 13624254603) (lf 13624254603)) (node (lf 3959840787) (lf 117661435084876) (lf 3959840787) (lf 3959840787)) (node (lf 51133264076821) (lf 1004406083345154104) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130805) (lf 9002839861568947552294) (lf 16712130805) (lf 16712130805))) (node (node (lf 82814444134824463330082835) (lf 981896882039767116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916399583387) (lf 963875879145603136) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 115455096979538) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 1098976173398786098) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 9150503874056812068880) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 1135030259721961556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 666609716033650700) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 107758045757508) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106501) (lf 3309923) (lf 106501) (lf 106501)) (node (lf 100617059360903) (lf 112155823800360) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929432590) (lf 81370236518420) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 8117396136133673811988) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479093899) (lf 123156241842216) (lf 112710479093899) (lf 112710479093899)) (node (lf 466965) (lf 16107044948) (lf 466965) (lf 466965)) (node (lf 103367511432038939215151126) (lf 1004423675799896124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 91266713518118) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 136352529055828) (lf 85771907383428) (lf 85771907383428)) (node (lf 8389107771) (lf 9150512914241415659596) (lf 8389107771) (lf 8389107771)) (node (lf 1008927827197264028) (lf 122610311331932) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8657969249) (lf 909828287046959160) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914654638221) (lf 9298140877041540218896) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489704943750) (lf 9298276029010826690656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892551) (lf 828739303156154380) (lf 1892551) (lf 1892551)) (node (lf 3359035) (lf 1098987168514834502) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 129205167055019) (lf 1117015860944044072) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192721) (lf 1004411579695415334) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566549) (lf 882786898073387028) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731956871) (lf 1597524) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 138555109113976) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 1098986069003329604) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 93465736773674) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416376981) (lf 9664004112) (lf 12416376981) (lf 12416376981)) (node (lf 532543) (lf 9298167931624653324364) (lf 532543) (lf 532543)) (node (lf 106390194929471084095537232) (lf 6936723444023752441864) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3227907) (lf 882808886426894396) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 131951865233436) (lf 778273) (lf 778273)) (node (lf 113813212455051) (lf 945830694914506760) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742763) (lf 8117450174931155845132) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 1098993765584666706) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188972292462395396) (lf 1335363) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16040452263) (lf 12482936890) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 860290894866645042) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130791) (lf 81371108933652) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035389081661512728588) (lf 1008906383028650038) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 4362543145) (lf 9150512902146787754038) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 990902975072010314) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 846774593728774194) (lf 1056863) (lf 1056863))) (node (node (lf 3959644179) (lf 138548129792016) (lf 3959644179) (lf 3959644179)) (node (lf 12953526433) (lf 9150593980134220103758) (lf 12953526433) (lf 12953526433)) (node (lf 1892581) (lf 9002839845076273135624) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 945859281747066940) (lf 3408145) (lf 3408145))) (node (node (lf 1826971) (lf 981870486714220572) (lf 1826971) (lf 1826971)) (node (lf 44535388921869) (lf 1004410478438940684) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 990868890010189836) (lf 1957999) (lf 1957999)) (lf 3490127)))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 15033172008) (lf 12953329809) (lf 12953329809)) (node (lf 121509793800333) (lf 1004406080929234964) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657395039200723052) (lf 7305712375291212873748) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624369291) (lf 981874339434151964) (lf 13624369291) (lf 13624369291)) (node (lf 837769598262853778) (lf 136353133035596) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045637) (lf 122607895248952) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283577) (lf 7748479278952925855782) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161191059) (lf 1080976073842098252) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 1135012667535818816) (lf 138001260109995) (lf 138001260109995)) (node (lf 105181121531399715726917660) (lf 115455969452114) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2023615) (lf 9002857885863061717048) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 8855364976076177129488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026932878448541828) (lf 8265123247394833252438) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564549) (lf 6936723446222775697420) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 945863679793578052) (lf 3211559) (lf 3211559)))) (node (node (node (lf 565253) (lf 3244397) (lf 565253) (lf 565253)) (node (lf 1035923583015338118) (lf 1008919572671741992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998050958) (lf 81371108990996) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 7305757411287486660628) (lf 16577880275) (lf 16577880275))) (node (node (lf 112710479093893) (lf 136350381572136) (lf 112710479093893) (lf 112710479093893)) (node (lf 7852236821) (lf 123159664394326) (lf 7852236821) (lf 7852236821)) (node (lf 1108007568553951430) (lf 909834883244310596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 6936777505910978658346) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 1135024766928781398) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311901) (lf 1008918473160163404) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 134155384815724) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 101162318168120) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572181645) (lf 10469310492) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613961) (lf 1004379691844468744) (lf 1613961) (lf 1613961)) (node (lf 16577781927) (lf 7231970430594467725324) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 9002956974950468698186) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 1053937981793255562) (lf 11677630510) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033618231379) (lf 1004423674323501094) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 9002902902068126203924) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706443) (lf 14631329882) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 963865983540953134) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 108858027212870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 6936804531906789441586) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416360585) (lf 927820693310341136) (lf 12416360585) (lf 12416360585)) (node (lf 1581247) (lf 1008919572671791182) (lf 1581247) (lf 1581247)) (node (lf 106390194929471083827036192) (lf 9002758780282980319240) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326211) (lf 882808888305942588) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 864776895999770652) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 990866691188293640) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 891789699281633292) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 134148204101720) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9731907717) (lf 927831143100301328) (lf 9731907717) (lf 9731907717)) (node (lf 12953444497) (lf 138550948364346) (lf 12953444497) (lf 12953444497)) (node (lf 51133264076883) (lf 1004410480989077554) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880247) (lf 6936741474914936373286) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 1008913531397734458) (lf 9731956873) (lf 9731956873)) (node (lf 12953526455) (lf 8855401025763917086774) (lf 12953526455) (lf 12953526455)) (node (lf 53332555816989) (lf 1098989367538212938) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007679) (lf 9002902918560800620594) (lf 1007679) (lf 1007679))) (node (node (lf 12550643867) (lf 9150404794865009737744) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 9298276019115222040654) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 846751503984590856) (lf 1876131) (lf 1876131)) (node (lf 3490067) (lf 1098981670956761148) (lf 3490067) (lf 3490067))) (node (node (lf 1564815) (lf 1134992876326518812) (lf 1564815) (lf 1564815)) (node (lf 59929625469003) (lf 76972190007308) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 1098955282677858316) (lf 7584210991) (lf 7584210991)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p27676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12147d1512f8e161c4c37244798c8e11e2896c54d0d020ecc262512b9c1a3aec2478eb2a25308740b34479825211e2893c5410e76156c83d836ca24b0e2c2f38594a247011c81351218b0a007c1205031809240c2193c361064d447e0f381f102c51e9e3df87a6873f10641cf511d842207c40e4511b823e11ea88cc70d0dd5445e02e8240a22b152c2a68474a22716fc2de8724a22308440b1510f871a047c23c510d8d720c9a836c73f20d9442e3a1837aa2130e3423c4767904a1d9a883c21902d544160a382e4a20708942dc823ca037033c1ad85ff0e6e115c84286250f53406c3d45101819e09b287fc213068e14cc87d432986c20ca287ec3610d720ca287dc17f039543e62f380a104c143de39486530da943d68788de68c27184c307859487270dfc1c94de7810e094a2b3c74b0acd0fe66f383f91bae0fec6fd43f99bce43d41fc8dd8a1eb0ffc6f3cde91bce10446e750f38bae021c861825321e340543b650ef8e561b52876c149098543ae1b086390c7a0caa807c3830bba403c872440188020ff47d550e98072438a873c1e703e20592872c08d04a5438e2cd8398a1c310542cd85d706fe021c01c82530f420e623ebc8250fad437e0f381f102d5437631586290e49436e3718662a1b316042c186c49467170451950d78262067211cc7190e2a08e413e50d5899e156a21fc54901b610fa869c35f0e9e088c1bd50d18e9e1592867c7430dd5433641690cb9096212431250c98bfe0d74067826aa18f150439b84570ab943161bf84070b360e52861c08720a143062cc86cf0be542fe065873d0e4942f61c4854f0a9a0eda85ac74f216942ee34d86a30e4942e604682508f5f21843d750b7953617b456850b58a92088c2b350b3843242c606d8106a15f092c1238e8ca15b16842ce8fae82db05b47cd859f1fa505b62cc859b1f3905a60b481e902d911f6094847c85970d6c165407380660e5403990ab8ec61f4283bc35720ed42a60198394a14f0b3c5194fc99f2e10447e450a59f2e10546f550a3812e0f9a850c47116b9263622b844b1319427e3e0909d90de1ea284dc1ed03fe041a0cdc5410aba066c84cc829212f21a43c250958436424e0a4816a81971ad43598594818f031c00880ca847f089411f4fb9812e0fa2519c22514653e366f78f9b21123e326f7cfb907fa0fec6f74fb99f7210546f050918b4a1a842e8508f83b603da846c6b70a561baa845c17509bd422620183fb1ba1421e2ff8624a10b17fc118826c8ddf153c07286eea107025c1f550819b06362c20a8d48a0ff41fc7cd84131bdd41fe20884171ba13e666f68fcf082a3e6283ec541041e41dc2ae907b8f9220be418882ea0f30d6c1789077841e0dba83ac047023200aa839c14704360bfc0b550718d6205e4187506f86c21b04836c6050e4941ae2a583610d861c920e7c64702520a8a0e6c1cd03ce073a825c575209617ca834c5af00ae0ea2833c219020d41961239063845a01d4830c7950ec7218c3b1503b8b4e3ca42d28f4b207636dc7a682c1057a0ac471a8f1b1dd204743cec047037a04da3a9c7530f3a08d282fc05300ed4176074828aa0b71ae439250598e7e1b9282bc83f0f2d41562038f4aa0a71b3420b85f2a0a300b420780ed0155413e3ed87cea09b15d4825c83d10c220d2824c5d50bdd411e0208103018941162eb85eea08708440b35041818206940d88202a07f0e542f9903d8fa620fe429883ea06b18641454101836e040406047a1a06a1e8281dc0371e9a165c2bf857b06fe105481d82c11dd238d415e811d054a3c6c18483111d96021c2eb82530f421d4c3e7883d0732195c2f9503b8b4a40e61588f4ca06f1a140a982e28fcf1f9c81ac8610f9d40ce0ad8155040540c620f839ea05f1a140a984c2a05b08240f2855b0f1a21bc413502b8fce21843b650298d2e1a743925027812a0302812c5490acd407e1c5901e8beb16e416a8065048117c62fa856b0be1408e0ae902182ae080a80fc5e701420fa208dc09504de097a08cc11b0232080a377c615087d1bb637687090ddd3fd61148ff4a03b153c21f47e3904a1f8a80dc86f108d406643087e6a02f0e1c1cf47db8ea61f6a3f6c3870fd9405643087a0a0271d543f448078bae09423eec14904051d663ac88068eab1d543ee50118fd6214c402500f879a1d743d2500d8be6402e3f3886110791fb62d4839e8f47047409b475d8eba1fb23cfc79f10c61e8a804c7310d1d401e430879ca00b047c09b50038cb21344349500181f63ffe416877990961de27fec14d02a200aa7fdc14f029600aa7fcc145028600aa575c6b7030213c2519c069048128b62a583d3087d0db61ab836c8cd3047415146638cd215ec3314a27944e0be417582f71459289e5138aeb05da28ca513c2ef05f6289a4d3c9ab134e13344d14ff79fee11fc2498f269fef3ca42438f429feb047431e82a29fe708440a3816a9fe305f40c083ea9fd71c4438781a9036a080a7f4c1eb03e6072a76fcfeb1fe23b7a6e5cfe9056a0aa47784dab9b560ac46e54ff185720aa477c4feb856a3faa7f7c38d070e3de46e58f611f0a1054489891708be24527f6c7110e1205fc1934edf9dbe3fae15e82ad1dd93b7e76f82b11e3d3fa677282ad1e313f8e0248fe29fcf011c09b4fe586fe126c1c94fe388360e7a7f0c20f06d5) (q (ReplayFast.packedGroup 6 0x42ce04190b2a2e70f4c377517180da0e841e0516f87a6062c36184f28deb0eb422086278e361312310c6270dea18828b6c20722d71ce41b651698a4a15928b3c77b0f9144f6298913ca2cb1cec1b651618e7645841b6516382d2051c1835161a0f615728afc0d1086945763bc80f8a2b7025c0645155833e42642ae484d8f9621328a8c7510f9d45161108564a27b085c2b2513b82ea1ab4898c45f09b944162fe8624a203180c13650e98b72445a3bec0f90efa1892871c7590fa9435635684dca1a320dc38350b983f205aa854c8371051422e10e9024a113085c812507f885610941e9853880b7016402d8202a003115c80090c68f2307943c8507d81ee188c3bec77d109941e63048440a0db0eb4262506581a203e2829c1290c8e0a92820c00f003604da81fc047208140b62a0902ca01f0dfc81f4fe5844a45520e9c66f03a53f86267913a9f330d8c882419b8412066a039c37f00e521d6018906490e708948a84871899e44f2437ce51226121b639990d490d31664829486786ae41f2431d07f1f3121862a191448803100c2004859882a43a2429c6b520d92146046900e873f0e2c1cf484f86ba4402425c54921a121261bf90e2908b0dfc854483b8bba42e2418c5432115209639d9078903b0fd484441018082040208dc22702350dbe1ab836e84d70d7413543d187060f422aec5410ab90e8e1c083a287530e041d442cd86b60b32136c35d04d909a61ae8268879b0e0c1e647cd86ae3f821b5c35706d50da61ab836886cf0d5c1b3439586fe0e5201ec03d1fc90e461bf839087330dfc1cc4469870a11a21d2c38107490e9e1c083a687570e041d54465870a1192236c38508d9119e1c2846689b7150c26d44df8a86137a21ac547086913662a184d88f971f343e5477d8f9a1df20f2c83103c9045e41881168f1320c43c447f790621fda3dfc83110391dee418877a801b1efc006479b8f7e1e6a3b9c7bf0ee51da63df87688eb720943ad4771904a1dc241cc84b10911fd642587f48c6b216431a45b190b216c2405c85910151ec642c87b090232164408483790d2219a40dc86910351ee643487b88f1b21bc3c6475f90de1d7a40cc86f10312036437880c8fe321bc3f847b790de1eda3d9c86f0f6520d64228850904721144114817908a205a3fec8530ff91fae42987ea8edf214c3b7481590c620523fdc8630ff515d643085748ea321843a8480190c22002383c8710e0d1e4643a87068f1f21cc383478d90da1c1a31ac84f0c6916c641c85b08f0320ec2d84575906a15d23bfc8370ae907963c881e48ed71e3c0f2475f8f1a07920a0c7810281045e3bf8116811f1dac047400d8ebe00323adc75b00191d5e3ab800c8ea31d440064785841215042ae882910d21e140b9819d10ce1abc36a882710de1edc159830ea2b3012c80b430f86b20c3a26ec54309b912d62a284b4896f151425b44378a8e10da1e5c38307950f3e1c183ce87930e0c1e4446b870a11aa2adc5410ab5155e2a085568ab315042ac5153844e454a756c20f1d59293e1b08a4e8acf15242b3510b86be442a88cc7152231445e1129116a0630e1c81850ed8a9a43b2892c227224944361b0910ca1ff02f487f511b871a446a853c5c1214d431e10690c6a0ef1cec83b50e58bba439211cc0e10471428e1c590a288fb191c23e50838716420a838c35920e13ee61c58fb8a0d30e048344aeb8a562baa13ec36504f9110e2a7844284b7089c12d425f844e097a12ec22704b93f8e1c58fe289db152c27643ed87160fb21f3c38b07cd0f961c583e48cd308a4334443d8a9e10f221dc54f087511062a7844085c30d8c17042e586c60b92173c36305cd11d61c6847486570d84195432586c20c92191c361064509061128240847b089411e4243844a090a130c22704c10a7e114829e854708a41514477871a11da11dc2250475131e2a684c6898b153426244c38a9a130a16fc36305bd0b8e1b182e2854f08a415342a184520a82152c2290549098e1138262876f0e241db43e987160fa21f5c38b07d511ee1c6847a897f153425f44c18a9a13021bdc35f06f5453e3048a2c89eb152c27a44f18a9613c2277c54b09dd13ce2a584f29fe30e2c7f845638a92158a2b0c5490ac115962a48564a2430e248a74eaf86063aba88ac38d222943e611390f88b27164c890502f8a9a40ba0e7c229039d40de1b190368beb08942fa515780961fb28aac5b9048144ae2d285d10b0619823dac8590f693826704912aa2a709c404c825ea2a301847cf823ea29f01a42e083b69f3f038406e802a872f0dfc1cb4eaf86c619ec0a382e29d5b150439d855a931b11444c64e519d5a120c24e84991ca13ab67568491091a394a756ce6f094a3e7a23cc38d08f138167028eaf094a382a702c49d09323812704d14f1c121294756514f89221234702514d829244b28a5c207066205cc0ce41d38e6615148a2845f1032206c4378869104e203c86a81d3096d452639984cf0a1644dc8a3c209106606743c5c7cd0f15449e1079126a28b05e4358845f09b9450e10c8162949f1ae4192455f8a82157a303c4cf0996293a302c6070c0a16528a0c363028e0b7a89fc17b005544f6104850b2277150439990d50d1644e6415885790b2215a89bc5410412142c2ad51358b721742899c2770c520a22898ce591f52) (ReplayFast.packedGroup 6 0xac47105293811217549495297859e090294ac6b90dcd4a4e20183cca50705242605271882a0e52917c685245d403604485d5080640341e64d47806e00c46a34c7b86c60d7c63d526b808e04dc01080c8a38718ec609c4e122352f065e08c1298e746043af87c0982f081c8e14c13982e31cc60982c1192531ce60b82b1055e310a60bcc73182e304a235c11508d5305e1b1835f055231ec60b4c73855e0d8c1af82b718f631ca235c63308d549761fd85d50be5217e3e5885e9a4710749354ccf8e6a0dba617c33f14fd3086208884898130fbc0644bc19782168c2ce8cce97832f049384bed802600840624be7803203125e4c399207a17ba5e0d29117922fb40748c0f02062f0443ac05110e92f2615b8c2125222f245f38c0917d92f9e617808305824a4c074925d181e348c5f3848f250530be92e8c2f2526310c24680e9181e040c5e0928380a24a0a5e4cc0f048e2f245f6810317812f265e48c09a5260b04604529386c20d8c92a4bc9981e091c160810306c60d7c5e48be718f71a841834c21a5220a4c61082c118f54a461b08363241501c60748070a51f303c1228247179141f62f6907ca51b0d941af828e90d3175c4345057a0ae17ba945d01307994a263d2877124a54a1e31d9108a4fb175493e5285837a0322941c033072e42ac03a52818fb21da403b527f8f420e5293ec6190bdd2bee1788afaa4f7138423a4cd585420a7c2c1801b048531ee1b0836319aa495463d5279810e02aa939c5e70142098a607d273181d49de2ee83cca4eb003c80b5061a0c208b2939c36306ca440a938c36506be0a1a937c047037e456a3cbc7930f321e5c80c8771107e0f34055844f0bdd47068e0819ca4db169c8ac526b89c2420a934c08d0bba0f3a933c089015d49962d49030a4c70ce453a526183f607b40b1525f8c76197a92ec36106c604a432382a6a4b7169c92cc049202d31361b083651899495e17889bea4ab18f41505253810e02ba928c5d71bcd31963b78796989f06fc7f34c4d812a096a624c633022a11a2607cc0f18ca3122607c36106ca0d7c15782a9055a303c6268c4f02be0d2c0de909b050d31961b083630542482c31e8c0f05823192927c05d047549361ac86af0f19463e105918ea32f465c11651ad8c8a46b2925ce3105823d028a2c74b228949261108566a48f05240b25245813602442125211841a0344908855ea48702f410981ca87270144019807721560e4a920c18b0d8613c291fc0d501ae00aa03fc17d02f601fc03c802aa39308743a091c8a47b459c1b7484b82e61abc18742238446212a91dc68305cd48e61109024a37f083422691bea46f1ed43dd52358f721c1a919c5a3072d42a685486d88f0f20e43c35075812a089c83a50b7a16e2b326ccc195032e3662918d231159613fc4ed523189fa14444e9522f82a6131a916c66f0d1d3f160bd81c49f270fe42008f93082a3f12915c1270246080a7e0cfc11bf20ff47d352298a1a143c28389fea44f0d840bf8202a39b038c30491cca3bf05fc1944bb596c611344d549bd84be18348ef49a193422ed44de844d16f526864d08457089e2dda4d0c9bb08962682912c61501ca1102900c13f2401488e1b687b90f8546e61a391b8a2cb083c8b2518d8d6246328bac52722e9488631e8664a3ff05d428190d690d747fc0c5886b0651487e0f991530651423e102877b0f12423a90ec0a9040a114c8d2921b9ffe03da3b5c76b01ed486602080c0a42f179413052158d5a1b5a909c7bd0339484621a87f58fea20b2907c2df0cfe0a92906c29520e1482e08e829ea413054c262520782921312902d0a90da9480e1c6838b09dd480633982caa3ff0f6c0c484f2a3f70f4c8fd51fd827e19cc3c851fb8e121c348fcc4f323ef07cc80e47bd8f121ef28fac04701811e162888784a3e7052483651f182ea13728f7c1f309e547b63b987d88eb7094c028816f8eb61e92097c12f02dd47ae3f5875680f707347f481cb00f6041a89fc54f0882080c1d8913ea343085c8d0407b808601ec8de51e981b618248f3c3ad088146be1b091aea3cb010c02d802aa3c70eb421d51e19efe391c2528f5aa3bf179c80e51dd8e9615828edc3b1087947661238ea4a3af051c0b351d58e82422a8e9c5790b121992435c25f04b6179c43551d1842207228e7c811105547361d88440a397169433251c98a5a15928e3c81b1051471610b852f2341470e1b6819f23831e243e451bf81a203da89ec741227946f60bd817d005546ee31d910e8ed71de43b547f390361fca8dcc17f21f946de38587130dd546d62f988438ee6210a8d9c67d0e4946c61e28603086946be35e8327235b190439251ab8c0609aa87dc21521f546a63e4882f0abd469e3608328a3030cfc8c051a58a22468e396855ca3431d2c2b247dd8a9a1f728cfc72f233b0db48cdc6d7233320dc3e1518b826a462a8bac6b7030245d28b0c20f22c1465e3cd87d889bf1ac41e284dea32b1b0c27a416f82de06728c9c14705c5457e2fe915ea323011c061518f86da459c07b429d8d7a060c14e832a90d7062c279478b8f1621aa8c6c17909bd462e099802aa31307ac0fc8164a30f16e48c2c05d047d423e847819ea30716e411f51818e5e0db28bfc74b211545f60c084f2a2f714bc10b8562a2f307cc08351778d5a137a8bac3d309e5))) (q (q (ReplayFast.packedGroup 6 0x435a9e4c22504520b829e3d1390d214f161a085110ca64eb69d6855a8e0f206c38353c38b661742909c84b067205cc909460d8c2218329e0c9d7067e2b529dfc34113914ef61c68389097d4eee114838d0c8e1652475c8e911d61652471c8e111c616529dcc1470606441a34acffd09891a4634a86f30d214ede104894ea55f1ccc32a8507255d4ed629384f2a767195c09884a6a76319543298a4ca75f141c2848aa0a75b20ac4148857106e1a3c37c90f68fe7026412f44df89be1fcc8c053ab8daa1e2e3c5819ca7530cfc4ea52afa55e155a8bec52b22f94e9e399855ea74b008400d80e6a747054c173539386824e4a9d0c13f096d42a6288890d068242a291ac35b2469451e8a3855ca73f115c225896ca73b1cb4284855aa737144419f8eaca73307c4173538589e613b40c29108a55b1cdc2af42cd8f6a0b323a9c7530f253ffe1a386ea83a300fc0e840f39ffe03ca8cbc5af25593196092938483a3465c45240ad806e02b4632822c8347111451e41a1834207440d15397807608b29cac173026245229c9c511121a42640d147858e5a1e12000c0010729258e27b842a92bf258c4af8961889625829c8c06504814e0e049938296b3414c1734b498a4e1b92592cb59099a2d224dcc069047d267e4cf89b9088a2652588cb11089a2c929c7c36b271b217c349538b8ca64abc2af53898ce24ac29c3c18b03020d4a9c2c31305494b3e00792cea70706ac060538187f621129bfd03d10911e7e3cf8234a353083c8d4537d8f9e4dee3ed83a8a6f3070c0634ead9d5a41ec3e651a98e7646a43e653779576194c55c5375804203029b9d2e10abd02c63388692815b02c400180aca6df00cc9b75371889a2aaa9b7c075215621129b6d1390abd3ee620e8fb894ff4db419e832f14fd4db653a833715214dae04a80c4a4d706fc93553698cae195456b530fa61e01d29b3c04101894d9610981c4a52f15ec2bb82cf252e006c153479787ea1e5a807c59b201d4d6e33e935aa5631ca49585211889a4842435c6c310d5074e26681d28f0b0cdc3c2459f8932167a997c4ff265d4b6e0819218a4bb00dc11651b180724b6a82dc36120b546962cd925ca303034c8d844df82f2137a89dc503227521b62a0886ca10b0d7484248a58b4622926a3c03f1a8d212e19c884aa2d3085c8b44aeb840e4602486c209234921661bf88588f9b1cec3e6490181b641e247dc54b15d5229601f8394912323ec448890106622292448c333067e224247dc8fb121a0ce444a5363869a0d540bf832aa6c3012420d915a900f021c403535f89360e5a2cfc59f072d4d7627083eaa6b716442c78ffd00560ed42625359823204da03dc21300f54d5e1eb80df087948263429208a6ab16cc2da8724a54716e495152b1899e4ac29a9c67105954d4629291a08feb15743fa8436a69f0604278534d83e207a40e3534b8bbe0fb29a4c06304054d1e15d82ad1c494d1610980d704054a6694c82af05823c2a94cd2991cd94d0e8d682a4a683153c06d8202a65b1334996533fa67e10441fd8f6ca67f3d741ff8f5485870a54161460d8c1a16522b2c52107a647ec2b281e703d613cc38a901c90cf1cec433533d813e13a41f5533b812a098299cc70d0e2a1b9299bc213017a42c299ac21506f54cce2fe92bea65f05d4997533184120672997c209033d4cb6399922ca65720cc3e59076a65334dc2078d0c989312b4624532785fe059a523ca47099a2922992c2af057631e2991d197072d4c8600083968a6b499429a531f86e20c1a98ec26f06514c6e2238a3ea633125c2458d18a62f0b3c1835315837a47d2989c2cf0546006c94b53118a9a153c640912118954c3e8038760a61b4c3415482b518f14c3664b82ad18e94c2e3b487e4a6132d742848b72a60f0b3c15053058a96153c04b83eca607152c2a7841b21454c062418b86a003083480052ff85460caa97ec5050a222e2a97dd03d07294be621792e8a5a307042a4854b25a14bde1b88354a5eb083c39d836f20f63ab2979c37105214bc62a6854f18d2448467552ef98be448467252ed8c7a4bae08e82a4a3db494c8f688488ecb1d9403a52e980ae16bc1d352e78eae4b963f59292a5c7156c970d1390d254b7e1fd85d5100a1d643f587d5079e000c42445358e2e1c3c2a4854b083e14d429b81c30dcd4b762ea83ff09ae0f2296dc3fd07314b662a4854b13fe2e4427f8b96a5af152c2a792d58142179c1f652d388324b32968c6e30a714b3e00c80c0a59b152c2a783e707ca00442bc9016a5970c441a652c98a9a152c23e52c786220d2a1c9c247072546ae06991aaa58b0824866855ca587134440a87d0a58315242a6854f258226bc4c8844513354b062a6854f258211342298b2ea58315242a6854f16d211245a347658ede1d92865d0cb06dd4afe39b8457219a431a91ac6b1246a4832865d0cb0f8d4af68cc86d4a57315342a592b8a57718ec88a52b9823e11da23ec38d08f94ade0418290a56b13f44fb52b38d86062c194519d8e5e1ab48ce4bc98b362f22958c5410a12194443692afa2721a3a82dc73f20b545e60f39178a55b015c11a52ab8b724a5a3dcc7070f720c3a3cbc0890baa1e5a954c58904c14a9e35b84eca54b179c1f552a384de08fa950c089080602aa94fc535030214f294ec18109e94a6e18882a4a533) (ReplayFast.packedGroup 6 0x34c42d58be902ee319c0348389044a151c2a18541114a1f3c3e8901910021fec22d80ed1816011c439802b010a025c1e58cfe90e7150c2a28109023e349424084668b5751bc0218bbd0a8e14fc2a28541114a1f3c3ea87db102e05540ad8d3109a212042498d251a720e3408f83bd19d2139483483a30406319c2d58872a8e72294a38d45b08b551be2038d3ca8bb151c2a0945ca4d718cc236417780a2091c0bb80e901da302c9b783ef080a49ac063536f8b464a060199281072949ae0df8d3882ef168c123805126de0fbc2048405181649ac69c408ba02a022c12981770ea11396272847b08ee19f4903407980f2441a1e7c5d5079d51b61dc841927dd4b162fe850b08964b12a35c7370ab951a61b1867b0e494a9605092a4a8cf08742b145c38b92170c2ca5465802a008c0624e1d85820ac470e54638d02131290bc319242d51868d682a08c87190c31f8724a8bf19f43928643098d5176452945b08b11ec614a87b0a8b71ff43e954598c7218dc39254078d42436a902c20b0e6a501c1b751018d720caa2abc72d0a12195c35792050aad327e0699100993b327c64e8202a8af180c118884ea8ab425c3e183668cef19dc33a8594a10b082c84254539e863d342468f28a5430c0c7cc523d8cf244fe1d6906d210f07e4220502ba54240ac9495085a47a03e2841c5c7210540e639b9038a107173406547a9875a4892380c731019e421c3d490848d171cc422b9039105620b442b88390d1618963808624a073083422b855e9fe3008c1f54bc181b624041c48609203a153c39f8213075a0ebc1de85cf0772041c99b80b301722f0481c8ff10b1216343438ffb227d3fc67f89083040623ec31f81470d0d40e639f88530e4a1adc8414bc181461c645e081bf037a1baa774d0391dd1514633c84c4a3db10548f653b18e8e158252cd3b114b1513e87381c6a89b04d409983651f3e080c0be918a94b3292c32b8a58a897089413e436d84160db2a24d23d01ed058e0a38162a88f1f5c452538d8c7611d27c9d38d06dd0f962f183e485971f143e087b50f6e3e4c1654b598b8a172c065415382a6482481789b916b151162e485c30195510e10e94418e8e4092962c73725894d7e017935e83a713e40e9459f8066167aa1fc59d24b945f635b917c937317044dc50cd8c2a18241444f8da19a4ab26f4cf8d103b20746f44dbb9b7650fc203840f1b6550fe6da84151e4936ee79f8f2d081236eaa1ec7330ab550ee81e8390a8730fd479154378302490a8adc41d22b550d62288447124d3e565498a9b08962a726f4cde907ee10247ca4de99bb20fc46f453bba77640ba9c5c15904054c6e4378e5109361204739516b80ba16f20d1c1a322d6114498d484d909a5052750cea1048e35f274ace8b048e35aa6bace051d7929a654082f114d135766ba824b048a35726bacd75048e3a526e7ceb7048e362a0d1ca410346295240ec81d081e101c6e7516b9476112c51a50f1a18643c4403484d909a4e2a311c62322d550ce54292f51569188e4268622a4ef023493b4fd9890a125c7ec4e71893a12542418e709a9f12746a754318496091c74b542f956e2ad42258aa2a85b3fe48a1542b9c5638ec2468e32a8530bf417a8a668b7b16f411f54278b7a09dc11f5425a84a12942478f46a84b3cbc2488f26a84700fc80743cd8fce0f32a10cd71048e3a42a0dc331283535be6ac8d6e9d1f287c8938a129ab3092c6ac4d6f9d1e091c6b74d59848a3562a0fc0270452293c0c654019ff205aa6c7c4810932363a323c647280146d62eb8087236a02aaa0ec59b2159433639b90cca83705cc60b5419a45611da9c7c66f271d505e00a80230191505639c836ea827168c0e846238e72188aa08d09d04d94f36107873b0abe41ec8b2538b8e72187a886c7390c3e21348b54f6d949e4f348864f5d83d207e408344b58cde12d27aacf5d080a0fcc7aa4f5d9eda0fc47ae47bd87120e1c1e0478b8d5a05d428284dc8daf1e2c36b47b1866a41c43de91fe85871ec4161536d8e664e2a9a9c733099a4db49965155a6a63e4e0ec830e880308348aa43f987f23e4c200841708263e528aac0a90a1e45524c5c3411315503e27b84f0a81b44b42ca540b8082030aa04c44916e9501e42f922ca80b0aec7365403841e157a079c0f30ab94dce399866f099a4dcaa00c12908f54ffe3c686c90d154ff639687f492ab0cf419d8954a7f7081c9fd5061a0c201da9fdc33b271d4fe6103938ea7ef1cd41b553f5855a3c2a9f9cef105623dd22ddc5bb076d4fc631e82a2a7df036c21e52e1a5c2156a9c7c735271d418e0189062a7db01941214aff8cde19c457f53bd832602b2595c3411655282e2bb8a0a9cc3398473583fb1c9d1a569de8694941715e430b472386760cf450542438e461c54390870d04854fae2ef83e8a7d3024c048820286270494189829ea7cf178412f53e5852a48029f1c09d0405090e8898242a72708249c952af899e4aba9eec4cd027e4f729f0c1a501914f7e007801901914eee0a993bb05cd14c62989144a75b194c39993aca7bb13fc0ba902c8337143c0cd53db90be1f32970c66f25c14f6619d91fea7af0cbc50853d5823a313a9e9c5830b12185a9e8c1e9098546062229180a79f0cec19789c6a79b061c12f53ab8a2e4eaa9e2c72904124f129e5c173066a)) (q (ReplayFast.packedGroup 6 0x17c01e8151169e090c5d78455136a4fbc06d84410e36177c26283eb27da004480b8a530462316c24c8c528487151c2a1854116de15145cf8609247a19545d841518a82150c2a38b6f061e48945728545173e48245808941071a4d5c43981f91ffa0544220839d04860f040218a5304623812439d46320da1c6c33e843b10bb0f542ca47ff8ffe330c2528c308fff12343ff4849887610f438d884783f2131a410c5450a822e942a2854127de1fec4d7852708aa2d1a40fc52708411ffe2488c228ff710ec21e871523dd13b627684ef0e2a47da3fcc18b23291e062a385450f011f464d1845517091eae5a58b4d0ca22cea2d5c5470a8616aa35dc6bb0d7e16523d3c6092039045e08b8ccb080e34d208bc405022d1e1ea218ba08f032d6c5b5865116d91c0e4d986511361193e3e78801094a335c68f461f881230122f5c5b50cfa16522d8cb390ca22cda2d5cb710ca22dca001c5470a86000a2cbc8230a3915ce5ed849d1785116e61d849d1a51116624a84a3186d0f4601c806f0fce0e521e5c5470a8602342ee83d0861f151c2a185450a822e7c1d68b6e857f1d0491c424f838204da11ac4d30b562ef20f0c097208d017e2d3803d00be078411a8cd1081e0fd45fa8cbf057e0b04611804722b508d60f0805f007a151c2a08cd1046a093c3fc883d08b611640748619061e107465f85d5218232940e184d30fde1e9c1608c23224631ac60e883a861f03a415f80c6849f15e480c880109a632fc6918c67198508d602f8bf500be00f42bd85470a8208d422d87ff0ee600dc1609279057a0ac46118c6b194a31f408e929a846b017c01e80ed179a0b0415c88491845078e32b900c83c300f402f8ccb19a2102c2a28541198e12545de882103332054268411788163342047c0970189000e3ef87db0fd61f3c1e58003072901be2a38543103d017e01e857b00be1e1c3e78199203201bc5f1840709a600fc0bb8bd317ae138488d82c1178501be27b87d10ff61f3c80c90070b2e151c2a080331a4a08d4203845b08b203b42cb808f00de0742047c2c10f9e03a401987d5102e20d43ec87690b620ae403b824705621eac0f1870504da1eec2a287db0a8e0e9415e901909a6165c692901506fe1bf40ee81e1061e15cc08b800d011e175c12745738e0a1c0c42e87810ae516c607488570a8a1f6c2a383a500661da43828703057201dc12385b10ae70af430c901909a6165c692837f0af62eec2b985750bd6339c38186f70a8a150480145738ae6193c80742358af21c142a3854303c61bdc67f887328ba03b46028ce90c3e0f2c1e48847000e02342b7909d18e209ac08d8c61048e08d23c3c5970f0e00cc4228d25218a33fa3c3cbe3007e43120ccc7d5104606645f18bdf080e127c5de41998332126424f8d288333165c0198d250faa208c382854303ba075c37b85410582300467f8d3510e6517428d851d01da1b440cc87870c3d30063ea88230f9e406420384d3177a326461d8cf701d203b415e8c01196a025c98a405f807a017c203935b100230642468cd69833017c203901909a615ec2cb8c1919ce0e4469887d499cf126424f8ce69a63208c40b85450a8213445de8ce79a52345c6098cf2983b09941454bbd8a8615045de4c1980be101c698945d0c320af45ddc2c1057230749798c1880bf165c01f8d2519fe22943e790190fb6347c02f8bbb058230fa5ddcbbb0afe15f42a385430a7e010c08f802b010a0f2c69c8cfa80bf151c2a2804f00be0e946734d39813e026c8194cff880a33fa692c48d1a4934c60748d31093e123469c840710e534e607485970a8e150401f8cff28e20e5267fc40907e233fa698c0e90b2e32642048405080e0fc401f8cff1a4b0e5c8718cd699ff15e4674cd35180a33ec6918d1e99af150c2a2862f08c932662a3854108b6516c1c842bf837e070c61182bf1949319e31785430a8a11942418cc698170174951484982be32620bbc5430a8a1234317817710912ef6366851a82ef438c232403d807a05dca378cd682ef05dc6228bbd1a4a34c45f4c5450a82121426887e91002204a5dec03d177a15e469e840f08160fd46058d391a4633fa5dec03d07de2ef492c8c0a977b2ef401e47fd8122025c80e44d38a8e150c2ea83c8807b00f466b85a702ee3114a3a8be9005e151c2a094730fca1f843ef8769102e1ff426984590c3244d41dc8c6719d2091c82f5473a8ea2fa401e8cd70a8e1514a3944d38a8a150434484d31a6151d601e83bf19ad00f60bb8c45007a34c29adc7cf114900f62a2854109364b0c01e481f81120f2a3f4c5430a8a043c23345aba032207a0bbcd3d02ee335c9ad8cff0b56151c2a185450baa0f243f4875528e951ce1dc9472a6b705dc66b935b083249b29adc17719ae012c9ad94778b4e405aa06c11f00554d6e69c817719ae012c1c385470a8a15049ad83db07b20f4ca33892716be2da47fe8d3108fe34942378387073650329add4671a7205dc66b85470a8615142a08b9f16de2e2c1eb804b1a6211fc692811f26b6446aa3ac3bf07722fa4a39cce91813014c1d245ab981216ac67f4c0987ea34f22d5cbbd0b56302a5dec40f1a7916ae04b85ab037e34e42058d3c8b5705dc66b804b181105de2a385450b4616ac5f4817719d2014c1d287db0f9e51bc42248738a8e1504a394177a8de) (ReplayFast.packedGroup 6 0x150408b85a5087d045e01e81170afe199208bc38b007a045c21c4573807a34a4202840d198e2ffc2d48fe28a57017c22c84c70b5613b638984b90485131e0ff81f90a7e1c941d684c709d610ea25dc05f07a6478a08bc5a9022d11be2d2865e88b718ec876445980be479a21fc38b0c7613842ca856112310f266688d2d0902124c68f84e11a69054622d8cfb07e2334202fc71b23e500f61e4908b0792519c0a883c900be1d043a590b50e0a151c0eb85210a4a00f45858b6516c227b459685ed087d00f60a883c90a42017c3a0874b0e8e00f42a385b108de11642f68aae88b3151c01e83c90e8e1d0402f874b08de42d422c8b1516fe291438281d705fa213222cc547007a0f243a3874100be054429085b10e9611bc29290b508b111be5be865116f5116e1fa8407197d1166382854703ae19442f68b1313e610fe19f910c80bf017c1f1c70d0e1644fa02fc3c902a200f42a3854500be0f8c38687470e961d045b58bad175215945a584550bda26c4110843f0ac6138468f93011a590f8e84583c880bf0f240a8805f007a151c2a2845b08de19441f18561204a148c0f58b6d08b240721f1c03d08de194422d83c902a2017c2a385450e961d045b68565169a0f8c21f845988b21e1a237c5470a8a2d6c0a883c90aca116c85a803d0dfa07740eb86f70a8a2c5c59d908b0e961d045c28b8908aa17b44d180db044210fc220856309c213dc2928d2d13ea0ee41de833f19a22f8c36b864f0b3d116e34483c902a200f42a2870d0ac248e429085230f561e0430487d107c71a24328870308aa2eaa1e4c5450a820f241f183ad157d0f8e1e4803d02a20f8c22d87870a8a150421d843d0e3618240fc906d1042195c5d3445b879215142a0845b08de0f242a28541097511be1e4815100be15142a0838d08de0f242a2854108b50f8e1e4815100be15142a083e309da116c1c385450a8211be5c1846f126210e2276c5450a820f241f183b9097716ac5c1445b875a2e0a1f1c45b077e0f8a22dc03d00be05441e48459070e0ee421d93ef087a1c6c22d81f901be038c83683c90c120e1c0a8805f0a8a150449d860d174a11cc0158455073a2d1a238c3ad23e61c6c21d445b8a8a150444289af075a11bc21c43e3807a017c0a883c908b215142a0847109da40c48ac83e30976120c22d8bd689770f242a2854117b6116e1dc946d01da16ac4d7445987a6405c025845908b61384238c471093a124468b4471986e120c61843e397f6120c5ff43c98ffe12ec1dc85470a82017c0a8854516d2249c494852b07c6150c35d847108de16542e9857319be2f6c6798053074a1f7c3f583c907ea34b22b9c5470a82017c0a8803d097614ac5af8495103e15cc40e8bde903f151c2a0805f02a215145b48927125212ec1f18b5f007a127424a86bb08e211bc2ca85d30772150c40f8cf719c6116c02983a500961f7c80b87eb07de0f2240fc54700be15140a8803d09760f8c1dc9031103a2fbc6138c2b07ee01bc0299013074920762a0854722b2149c42e8b7888e313d40f883b909810f8e2a3854107c62d7a0c2c18500550f8e02f84bb0a8e150449489270a8a2da40a8803d08e211bc3ff859507c60f6493a47ff8a8a15042a3914d16d111c625d83b90a8e15042a2928316d10f8e238846f09c216541f1802b0096116422d44bb8a82151c0a8803d16be12ec3c3c787093212542418ccb09c2330a3c3ccc7091a127c68b84e11a5112ee2a38541007a2d7c40e87ff0a8e150402f81510a560f042db854516d224a4493878708de165425c84bb0a7e207c599816503da086443947ff8a8e15042a28b6902a21e1c238803d0ffe004442e8b7922fa04da439c99d10a611545ba485d8a8e150432b8b5e8fff151c2a0803d16be1ffc40ec65716f11ffe2a285410a8e2da40a8878708e2249c494852b07820ed401580470b6e017c2378595103e37a459947878a8e150401e805f02a214ac1e085b70a8a2da45af892712521aec27a81f1098619e432a8b768a5700f402f8151077e151c2a08929124e15145b4853f16be0ef43c3852b098212fc3ff81f103d207ec0a685eb09ea0f8c8f2452b8102151c2a08b5f0a8a2da40a4852a8f0f151c2a08929124e1adc35d8b790b8e1e1a295c03d00be05441df85450a82151c5b48929124e1314a28870b0e261c6c2f58b770ca22de440f8b3310ba13842958083103a409c2f4485d8a8e150401e8b770ca21b945bc481f87b2207a3c3c65116ed10e6306843b08820f7c0fc94630b29090e0f9843909e905462a385430a8a15040a88243173e2dbc18785ab898212fc0fc871b0881090e2a1854504861e1c2a2854323aa090c5d18a530079090e8ea8151007a090c439885d075a16aa42ed4410cf24f42121d1d502a200f442e84c3097e07a4a20824295cb466c1b54243875a090a42ec5470a861c2c38d902503d6217480e8b5c90bb0544385902503d213041c4856121121a0433c867d23aa017c42e803c93673fc42ca485d8a86090c29d892f10b905462a1854502a226cc57291d517452b960a885450a8626cc01e908b0e8e2e84529c651170126ce0a8803d10e60eb44d99443048526ce8ea815090e70874a2090250e161c343a084c5210e090e2a385430b562d720a8c5410a862e2c2a085430a8e2dbc187922515ca15145cf92091602)))) (q (q (q (ReplayFast.packedGroup 6 0x46b415346c98e5641f20eac275047d03ee021940c81eb03d40ea80fa8c9f1cbc0ba8505182d18de39993dc8803114c20041dd866e077230fc25b01324f8a30ec2fd20ed1806a12942a8bb317646ff8ddb080e37c22f9cf55267e3dca2edc3871bd11036206840b1bb117662ec8409082a3f4a2eccfaf081e3e72263c407098d16c670e8efd055e39622d6c481093237d22d5d0a5081e101c6ea45738b0215e42e8456b8b0a15f42e845558b0e15fc2e8453f844e512a295d02f146513668de81c4898f0e3c4318409080a37ea259c04326b206a4819446f8bae17ca1e6c9e5168a144459f41d1810e1d42077c4511551022e0778ccd077233940778ccd011634349818cf90a9a153c2178aa5011603bc666930319f2343421785490a9e2aa40778ccd011634349818cf9085e153c69584c9154503be04585a301de2f842378619079a21140e887d3048e20fc62f8d37208a17bc63785d3023511be045846f079b0f34686446f81de2f842d585a303a2091c1258c5f194216e48488d3b057a32dc97980e900e50f362a5854f07de0fc48518cf881df022c0818d0d0a9e0ef4672806d0b4600fc0458bb90a92153429f854b01de33e496b9305214631bc2e985810af20fbc69b900f072a1f3c3e987db107e411430c861d0c36174469583cd08de112c4d789b5095a12c4356870709b111be2a783bd19ca1534974899b18be12b48748d1d25923aba1e6c08b014615242a79001021b113c55440ef9a1a0ef42958ce481172ee42a4853f0a96153c601803701162f841de8ce508de33342d1810d072e343469587d908121dcc26380e901de03ac2b58cf90846022421792c1015e0f345988b33096212cc2ec85db02ea15543c8456b980600dc686846f199a10242d1810d072e1f643b984c70fa620fc96b8c6f01d233346018d0d081215242a78d37085641144c6844f1665131e0559279011231bc96b8cf888df022c1df8be087cf115c51f410d821a34ec95d8d1d090234aa086c4a5091a11bc61e408b9806043469d85a10b6233e40458037045a1e643b892d718de34dc8618d0c81174b5c6378087098e16842d580371772153429f854f048e317c8908ce5070215ac1f383ef0ae602ac69b8d0d0eda175c8da90f321e2022c2ba86cf0d961b2414b86010b5a1ee21f3c5b925ae31bc2a5854f07ce34dc00c823f04ca43c468645b1821a34ec2d08c030a9a153c2d8824718be4484672806d180608042a4854d03de153c2b58d0d020e34ac217899d133613244cc45b18b5600dc11687990ece15ac03a410d821a16ae2a6854f00a2014c977410d98064ca4601871703ee16c467c92d718de021c2d58ccd0b524aec68e83850ae6042408681150c3e30f22d8cc03011216ac2d88ccc8c3f323c02592ed0c7a04dc19483470ccd15ce01b87570ede15ca2d8c06d180608040f7854f077234340838ce501da10bc4b645ab806e168c42287d90ee615ce055856b81da3432295c3f1085e22943e787db20324ba462f85b900ba08fc93b826f18dd0f361f883cd114911be95c8d1c821b043c086846e898f18c4317846f991e4b2468e445b88a251aa1e4c41b0092030a161c087058615ac2b4879f04a10b0e11682c30f2615bc80a825085871d4c11641dd85de0a5433886af0e52194c0ee88550d19085e10b856683bb1ecc3db915483af0b0c3dd4189a07241eca0a41518a02218208bc50323e1017e37986f108be12dc26e881b101d011629185a90ac615840f3874724be11ba01ec1170a56045c8ea8151007a16a42d585430a8e017c08b854516ce062480b804522ae0f2429d41898a5a087481294410e16116c32f4151822e42d402f803d0c961bf42a3854303ba075c37b85450ae62d9c58685ab09ee06245b9821d28822dc45ae81510a5e27bc19f93ab098e04b417481492251054602f85470a8605420c4c11700be151c2a1852d02a32cc40a890a3031116aea3381168ae7045c295c523007a510c33145238e82148c2b0446f89e21c242b0418988de187c668418583120612276c679240d11be207840717e90f260a482438422059208bc05f0a8e1504554405f80be0f8c08b805f0e821d1c121846f0079090e02f83c90e9e1d043a38243007a18f4385864b0dfa150c0eb86f70a8a13b45d18b211742519c27b852b098e0ba4179919315f914ae2a18545065a0cfc1998a011fda2c1a263c6d523324fda1e4c5410486150c02f870b0e1a00f431d8545173e0eb42634243807a18ec02f870d0e121c2c2a2854104860f4c1e484f1269e07c429585ab098615cc5c18a030a2a346c24284811876455c66545ab8a56017c384870d007a18ec12183d3079213c40f984410a8a15041d68b468a57017c384803d0c760f2427881e70ac50f2602f803d0dbe1c24386863b04860f4c276852b07921d1433142438876090c80e43c98a8a15045d28ba7170618ec5a3929f0bda0f2427a452b80be00f436f87470cc50f261e48d2d1a3e455c2428c3e89db017c01e863b0e1643b2263c847088112ee31c863b269d116680b8de8887f062c361832688730c1410d837a80bf422c02f81178a8a150455f405f88b207ac0fc805f022e40942a1854117620f7e33c906c822f11640fc803d0d12169483686370cc9017e22c805f0976131c29584ed087613841ef86810cf207fc29f803d28b2) (ReplayFast.packedGroup 6 0x3d625d1cf8f095a3e1a5bfc38707120e347ac84ad1ea52dee1c4838d1b8212b46e24b77a3820db248ac0830781237e1c4838b071a3d8c2568f68919f081c0ba819c916b1ab439786d4915b081490947bd87120e3471184ad1c3d093e46b8029070e005c1c687bd049e4c6a3dec58f0afa1b8c333446d83ee1c92214c5450a8611b21bec37d08521ef4041801707de22d2214c37d070e0e2c2144821857a0aec73c446390423ca2214cfc116fe3e442018dd486fb0df446743c78b1e15f4333437d86fa0cb42c780290afa162c2c2838b0852118c89e8347069245f429982a511c6237c46583c705523ab427c88d688c7163c2be86670f7a118c0af891488530df42c780290afa005c09b84290cce22b444e893908c61ef40b082e916ee24dc2b593c50ace24ca5bbc2e9060a510c465939b126510a600b8029026e10a448ac8ad11ad10a61be87bd004a0e1c1c586e325b610a2231c58f00520e1c1c5846305720aa47898fc31f520a94452830906221f3c5bd8edc88c7163c014838707163ba479482a5114a0c2418887cf202a3cd48728eca86fb0df4231891516ee0e347bb83871eb600a400b81371c8e123c46b4b77871a3ddc1c38f5b0b1e15f433385331ef6121c46b49158f7a3dfc15c82c11e36057c7234463870e3d6c45287d3107e0e347bb84631efe123448944638b1e15f4333838b1ed60e1c7ad86c7234a3df21bec37d056a0aec23188a50fa620fc48a82bb057a163c014857d002e04dc3338e78922b00a400b838b0d8e04dc73191a51ced1dfe85a853888c71ef41c38f2902be394a1e3c38b071a3c4478684d71e010df63de838b078e0df415a82bb1e6a057c73143c78f7a0e3415a82bb1e86057c737437d96ee163c014837d070e0e241c5838d056a0af415d8ba3174a394c9a38e351cba168c45282a505461f3c3eb87f9245e0b3c3ed8917122a382c23185af25d20f1c3bf4ba597461ef42c7857d0716057c5bc89131e9a2454333845f22fa245a5d1c7bd0b1e15f429986671cf2057c7a64b7796ee2e8c26b88de97471ef415a82bb1e92057c73a4b7f87f62dfa161c03705852e86018859d20ae08b25bfc4151bc92df62ea83fb0bdd2dee80a90e49223166c9c048ef8bfe17f4473c8f108862442469d04f072d23062cd85ef207a211245ec7130e121a92456c387071a39447d4888f9cf2123c7eb44fb8e261b9a26fc4fb09bd1d4e06786c9841a486c2ae45db8a22082439684c92276471c2ad401f803e09fc465401f9196007c3648281111e009400b88ad0a5e03142ed47078ea61c1a45ac025018922c61c3838b084922ae16b824090f70d2421c46c9919622ac43d818f004a005c060838707161b2405488b08d93110c46980d111de08141c3838b0502239c22785fd0d9222c621288ce9157232c00f8281115622b643d844309ee22b4473933311a522b62c7857d0b16161447148ab831e009400b852d018614b42edc387071637a446745938716176a163c3450871007e4658b7d16ee110c2c780290afa162c1c3838d05022dfc5c2801f065a0d0c1ba86c50cce0a942b5814f0b26235c5bd86011c12091445888bd118222d445588ad0a8e17f439582c724692dee1c3838b037a2dea00fcb7f170a163c014801f0b0a4cd438587090e922e84137824123be0a948c94ba18e163e642c7857d0cbe00a41518ede970b08541a4910a96ff0a04182856a96fb009400b80c1070e0e2c5bdc42907f2233a3a8c1310cae4eaa230c52516ed04ee3a8813b08c212da5bcc389071a4a0a221c61507120e2c072844296ef060490142e18c1210ea0a7c3010cf60d8c17182e103fa053ca13872496eb0c0c8eb4b738422489a5b8c51713d12db67a082b51ee92da69c3831b21b12d9e17f9140969b40cc0e34b4b9f2e3f342528e66968f082427f91469677149c1f64b39813e0fb2528c5a314a12cc634293ba964318ec3334b179cf20ac47124b1585720ad47bf4b0d89c214e2583c6ef0a5529564b9937115992906520844d14a92c06094902e95fb0fec79947478e8e4222557c63b08f52a9604c809b0bd1294e32d865d0b29294601f9322948b0844a268166940347845008e3d09323932500c49b093a3d824f9c4cf099229424dac7432529266e79384831e5d256e72c84951ca921ce4398e77093239f2439c49b094a3f7a42ec5e5064d21562048039072921362078da0908f02240554821a0aa3cea40fc95b05e6256240ec0db0f4d206e0a486790985203e2dc87d09013092c6bd47ff841a4e9a3e8c14727211eee34293a28f73138432347b3a51249423d5c21b02c51e7e19b8295241a48dc900424980a20922295c52b22411e461bb82908493092403b4385882a103c1c28efa89cf178c27383ea8f0f02842f3825e8f03190c23d43e589ce0f921c2c781081e0fbc9368e20801b0e1402984ad001a202423447818f02103c16082bb1e163bc415b94071dc91e0620784171e0d1dbe31d875789c211ea3a9c2b1057a0b0470d47078e0e0abc15d8ef88e0f39341568e268e0b19ec950470389961a4a37ed16701e91b661a086530db10ce60b98339033d10e63a484388def15e42c486668de7107c8ac46d786c20d8c36b8d2f0de6495464546f38dae34bc0fd81ff03da07d41548c7b19391b5e1b0836305820ac461a920b19151b2e2a691b2854f)) (q (ReplayFast.packedGroup 6 0x21fe011858d084a2cec21547398b2208a42bf82250cca232c183462391861d3c46d862311c11c86880834a8c471134468453f8e9e230c390887f0e722254470832d0b1a236c01183e90b0e237c13f80d90a7e22642fb86230206505c44d81c321224ce4471462391ca23248b0820f113e188a46fc58d11b6008c1f4822528ca0a446f48371077e35ba44fc3ff082e378244ac721119921fe3a788c311b621fc48c890f0896247243fc74f1186236c43f892b088a251243fc74f1186236ca1a445988b2233239cc7210b1a230c46d802307d21ce444c82e901b214fc38a870d04fe1d3c2c390910dce225444d90b711c6243c43f891c913708946e74899844a35bc44ac103077e37a4466488581a2421239cc739052121fe2c989028e4321fc39087398afe161c21c85d08e431c84472873910fe0dc444a47398e9e230c46d88990e72221244cc74f1186236c22b844f124d22563a788c311b608946b7806d10f22344470877d81a217f439b820d0ef921fe39082908e73112c43f47218e72226447288c304fe226c3a788db0e422344464888b11da2384225851122c11c8646180d90a7e1c841b2889491370cb447c8529286d225605e82130a52225244cc7390a4e230c06c853f0c9e1c54390870d04fe0d94375834b017a084c44ac181169a041a39cc8c304fe1d3c46d8915014602f447c88990e722414485889512124b1448348999132250446f88a09133226444f84f91135226627f850b125d1ce6472874f1186236c39c88ff22ca45843e4844b0f122264997892491ff250447f88a0922b230c06c9067118609fc95b49138666231a46fc50312611d3e46188df0e9d23fe0ba8c1691f30cb447c88c911fb222c19888c691e3082ca0a474fa116230c3a788f091f308a41138323064a07cc38a853e91e323c414848f5a16a0a42479c52107d923c611282270c1609f40f5856691df36741238d4291cf0ccc1b648df81b2237c29f48e391ca17b447648df8e1a48e246dc0e50c2a14fa46bcf8305623bd2465d12f05cd22d628288b491733a9c1238d808c9f062c32748b18c1e09f2451c017043204d48c5923f0166041a14dc29b0655227639980b0912f18549f54593841e112c2fe8592912706fc04b91908c0f181c523488f88ae11444b5486f9ca221bc98d888e910f1cbc95e836891071cec842487d802e1af436085c28fef140c28b850b17651ef66e18f710326390a32fc209040e08144c2464f8452089c361832a8b5b29244e08a31273629322c9c7392195163e18282908b171de43e3836686b31cec1ac437d8ce60df22bec5a3215915ae3fb91808a5f488c83844df8e921d14146444386ae05d463943c78e5a156a1c6c34326690e2e32a82f924090e2610d82ff0e860d141bd41d9896e076486a437d88be4e8200bc01706f90e1e22284de86b34caca01402986e23932012d3db2459007e17e939a802f2de400b801f2762235a00fc01728ce110a00bc56b16f2236c014858b070e251c1e38025002e22e4297888701820d6400f854507160e340e181ad0afa10e447c88cb0ce61ce410582f106de1f143e087b50f1a48043538293253a0c9c4a186b111fd0e1e2c58b7911b6132449a8b7911b6132401480a309ee0e1c1c483c100da020c80088828b17173c2b58b790887236c1e38b790886236a2b5d17f288615aa2c2c33f0c9d15f60df81b916e914ee4cd849909023d1a230c211038a07c40b344438992133449b40298afa162c01443c791be252200fc35706ba007c47943598bfa17fc494844311e500a645880290afa246c2648912805315f4458858b0b2615f4458858b122647542be88b122fe162c4918029052614bc43e891f11de1cac1ac89170d5a151425584f7099614ec2c286571d5e0f1c47a832d0ce6434487743598b1e15141c5838d0ff2118447e8913112e0d640b986af099608144908eaf23fa23d22c7c0d1019e239a2c5c38707120e342c5858f0cbe100c3de8dd28b170e241c685ad0b160ff46f984ad1bbd1ef62568dcc8cbf0e1c1c4838b071a2e8a2c7c41507f6163a2d6c38707120e347d084ad1f11164e1ab835d003e23c22c7c38907160e346ee84ad1bc516162c989208afb2de446d452f870e0e2448a402996f200a446d424f9ef212047b040298052093c2c291d50a5e24e42659443129514be1c3838b0afa132c44e852f1bd2244a2bec57d2886163a1e3c439119614bc489865708c20f1c19e8fee8b1f228c29789208afb163c2be87bd126e197c2d68bb10cae2ee23dec7bd07de0e2c1c687470a7610e43fc88cb0666224a2c5c38907160e347de84ad1f6100a6014858b0d1245fc2b540298b1600a426688df899624ca3dec8df16f60ff45bf40298b162de41278029127a133c49640298052475449f4029831e24b4014833f216a232a2c5cb790f7a236a014c029070e005c5d2858b026e38f23dec8e3049e2eac3de821d28862eba5dcc38707160e347df83fd1f452ec61c383890902120c2568f8a8b5b0e1c1c685ad1ba6120c6ed4baf91960cfc4a5874120492eb63e094148f7b063c2c78029002e434c09b87bd05fe0a8a3dec2bb0f792eae471824f031e2dfc2c59443126d162e0148017071a162a471cb7911af161446d458b974a120409b8e448b0b235c2c7857d0b16161426488e2974b0e1c1c684850936) (ReplayFast.packedGroup 6 0x41c416488c481e3188c052845b04ce14cc39f86eb0e2a03c4126841b077210ea078c55b114e1164132828704d2089411380f11cfd0936133855b114e11641328287043e0fbc13486c7044a09340788ea528463a62078c0f108b1188e13380a50a66116c39f86eb0e2a4234011858d1fd2188c1f68441077210aa311c267014a14cc213455b84ce116c39f80a5211a14cc011858d178202f41f684268a7f442447d445b91c6236c10f826908b208a411288a70462237a134c269014a116c46680bd04d20294133845b0a7e233222dc0a504ce116c89e88e104d2114422288e51782234222dc269014a099c22d80bd0a7f14cc921808322f1116e4668229044e099c52788c704d203a4011822508b60c2c7438f090b3a0e146d6904710ea359a22dc8cd0afe089c00a8ed708b6369c20a90171da5116e11382251d02008c8238d63048e229a06dc0db20390fde133873f014a423446e426988b209a442543c5a27a2382186c0a5238a2382134c8a7043e10e446d845904621644114857f044a0a5415e86651d11087e1338229044e293c463419d936637a2052c26723aa029208bc03d18d9044601e8c84819b459484f826c814b188c470888b041208a41138267149e231c05284590046089408882691d0a0c341e28285043e23942ff87391d46045c3d6826d019a0674a0f88dd181e1644013822511aa11ec74f845f0fba23620cec2670afe089400a8527282e233480b8d9f1d4a105474c41178f7e1e244178737041208a41138267149e231c0b9822508b63a8c0ce855b119a149c46a88dd090a045a1e2c88b08b2089446491650f921f043df909d193e234406d88e3103a0f0c74e83c511ba453ca0b88cd1b3e103c75243c589fe20c2134c45904d208a411287bb11b20f1446188e2878b0a1446488a7048a23cc47484cd271d0446088823388b208cc134c89b118908ce22c826511860a1a088c229044e099c52788c708b209941128e85050e0a5446d40a5878a116429f828511c2229c43c80cf014a1eb413480f18462236a052c267114e0a1443c874b08b2033c2a0888b041208a41138a4f118e05cc43b835d044a1dec0f280f901e2114c05380a50c4639fc75f83f7046604448a846238452089c1338a4f0c451d2e114822704ce293c311889e8a7f229c1e28229044e099c5278459044a188c73f8899046223121fbc227113e35841df88a51d9d0f16114822704ce293c22c82651192229c14388fd113e020c6b04325807a32b2159c70511d5099e45388ff078a0c9429f8267031e224447688e31192231c159872f15d6081c3578173228a1f243e184f70a421e243df883711aa1b540ce88dd09221372133c8ed064a14fc48283c511fe1d2c1e183250a7e116413288c9118e0a24445872f103a47143a788d10f82180c069826728210f161fb874b078614fc22c826511fe0a2446688dd103a0f1446849059226232247fc53f11f31164425c265050d0fde29f83f7119114961128e9d048e35ec1df8f7307f63d5a1fbc53f08b20994144874b07860c9429f845904ca23b445388c7050e23343978333103a234442583f307ee0fd4222941b1f022384292888a909708947b98e9d0806091c6e181031af51d2e42588f9064a14fc46488ed1116231c1998229044a116445388ff046223143dd88d904ca0a2400b8591004e15fc2c685870e9647148b488d508f626cc46e845f1ed123fe00b845904ca16442bf858d044a161c74d8289238a4d444d9484b91f20c9429f845904ca089446488ed114e222c46388e10e5e0ccc8b287c1213a238c1438267193e23444808e9d044a020c99b8d57119a0ee442588fe84cf427422c822704ce227c8d58d6111a20ef448042678452089422c8231118a23842a08267249a19ac481c14705cd23fe11291d88e9f08a4112836922ca0ba43a788b691f30c9429f818f112223b447c82b29097101c74c42b39192231c470872f15d61abc0b985110f921f043e187890f6e20dc99882b3109523e6476853f064a063c448845904ca2324463872f15d61abc3e487c10f861e243db88371096238c143914509ee452c159c2b30da923de337878c91e7116411282310e0a2312471c45904ca0a22465c8f307d10c964768229044e0c8c0bf888b0a7e0c9419f88c8864b11644658325113708c44534325844a08a47428227064605fc19286a70c9e14fc46488a711ba222c17885050562221a29fc229044e229c29f83250e12226a29fc45911b6229c1188229044a231c29f88df852a3a12465c8cb1189236e46188c4913315fc1128587044e39fc12288991d89232e1148225044e0c94191871327311d460b98750918708a41128b66913f089411382471cfd226e22c8591045215fc11288ed043610e41bd88e90cc20bfc32988c504623a241568ea691330c042e8489584ca40d243fc21b22151d3e178914111ed188e4638335111514fe4768337118d1166453874f11c222543118225044e230c29f860b04fa033410688990e761164433855d1ab220b4036915c8e73142c46a445989ee0894113860b04fa1cec14088db08b223b428488d488b303340fc81f3045215fc011858d044e005488088c7065e463c051873907d2116239cc22510fe0efc6b785cf0e712266461853f0502232244ac8c3112a14fa311c8c30a7e188c44ac28310f1))) (q (q (ReplayFast.packedGroup 6 0x4dc01081fd03de05ac48f83b919b9247e95d8d050a96153c2178cf10d42474c1f647f78a5e4aec98c47cd809604da297c52f09ee1c5c38786e48a5f00943e6852f25b11f362a4854b0fee1f3427c850114111f362a585490fee281c2848a048c6318c428185490a96153c4f7850b16dd18c62a4854b0a9e27c427c89ee8a5f00942a4854b0a5e4ad44fc452f8a92152c97e44fd80fa00aa1b5c62d0c5e18c488a8c888597041c148402586d60b2c27e8501004a13dc38b870f0a922b4448f86e5257630cc24b8d1886d70094165836b0a924ae42978349123e2a2c3e68c9b12430bdc50f47cd8a92153455f87cd159e1a8469384951a311f362658d188a5f0b2c27e8501004a152456844fd92420096165836b0a96142427c84fd004a2b2c1a48a8889fb15342a58abc804b0b2c264873b09f20dac196854b09fa2b2432a82f9004913f62a5854f154e13f48d4844b0b9e2b1a27ec54b05ee2872165c54b156613f455d836b065a0d24542854d1562152455a873b068e29dc358820f059629ac0fe871d0f9a0b8c149852e8f9b1534558873b0d62083c1658a6b05d21f343e287c110ae1edc838830315720ac499644fd8a9213f455a491b991212b4640436b8a960dac48d8923124b2aec27e8ab29247142427c8aca9237246c48fc5490a9a152c55f8ac508be2ad248dc91b09ee07bc0fb81c92572341248dc36b09ee07dc1f992430a92246c490891f156924862a4854b1589247e2a4850115a1246e2a7891b09f213f45b2844d1359246e2a5854f12361134984491b934a14244db436b89ee1c5c38786ea859719cc175829505960daa1f9c54907e6246c54d491d9a4e0ac464444d799ea135c68c491b8a960fcc54a84f91531246648c850909f22d4248ccb4509fa2cf248bc2c11a4d245648a8c470562305248ac2c1055e3252489c767005d0ffe0078be687e7244c1f9840b07fe33ba1f9ccfd07e63442489c54b0a9e428c966891319a6105c5fb49138822104c603490f899e44da374c3030e0a16e48c2823f02d23fcc82046b388f618ec35986e89217143443346d58cae145c36a49098ce64e82483c09d02c24e2a482c44d089e2e4a47fc35f0e9a190a47ecb311372482233ec1b7204d053633e814d098123ee20e93788317062c36192b3064e1e1c0e787f891f336f41588da891e70b0470c48ed8d6e2d22475c6a1239523a6237900b24d1239e06688a691cb169433348e380ce4d22470c5cd0b8e165246fc0a9211d23760c586c3248211e419341c79136071a0ebc1d72419236e16b868691b3038c01547518d5e1d4246ac21103e20714468c0b301721d2a466c44f12c119f625f92090cfa0a8a464c31b069d231e35b86e6918b024c9f048c3a4823ee43fc48a38266228a45ac0b5020d00be0178076802f005c522489f802e294a07dc01701f51aee00b86ba8bd7005c2f54185802e061226cc01709b1226e00b91bc9133005c8414891802e511233bc0170ced21e600b944c90ef005c5ac45c3802e170a43ac0172801212e00b942c8c1b005c306407b802e01ea03fc01700fd20c600b923e903b005c8c547ad802e41d2309c0170c251eae00b91e48c0b005c302476b802e42fa065c01701951d3e00b8ffa8e97005c7fc464f802e3ff2015c0170055165600b859487c70f8c845459188061054754457f8b9e0a2a066c74f014a0cb422c826505da15fc1448287119203341a5888b0c9e081c46e83670e961f222bfc74f05da1dac0528591045215fc11283711d060a5415888c71d2e0d14333477b8cae142436a476b88b208c43a7c229044a23148a080a5065a116413282e906e20c0c1448287119223a406687350696222c1b4864f0f9223743a5c789033a2352236c1f508d91ce639788e68c470cfc45a414f8e92053a1e8c3fd07a1062610781888537060c14d46038e76500a2c6c6b72769156e17f87aa80f3051403c43c9812e0f2229fc03d185914c601e8cc08a4b00f45ea445b807a342a1fbc03d17f10f1601e8d0e870f00f4676430d807a340a166c03d1a250b2601e8cda856700f46834269802e099422c8f9e84cf08248a340f3841a03ca126c2f927f508ce39690a8843f12747ec419d840e4f62078ce81048e358a066c0cd002e02942c8857f0b1a161c00a88e1238a46849a888cd0386405c0ce40cd814a0cb4066821f22ca03c210fc459045208943dd88c504621f0484e8c9f23d22342066c0cd014a0cb422c88d9118a08c409f867301e2459417882cd0f89033606680f1850a2322066c551019a029419691650f9220bc119820f11da4e7446a40cd814a0cb422c85910452009c011858d044a0d2410f85311782232447088d1041e459439d860301a61f24066882f046223143dd8233224e157c27b844501e22332119c229044a1eec46c88e10b2215fc2c68587099a0aca078c0bd01e2109a10fc0a5069223e20bcc5cf239503c629f83ec814b229c00b826708b602940bc8bc110f244f447080f1119a114c39f82690b2215fc2c68587211a26cc2928267014a116c0bc8bc104d208941198e9a82f3099c052858d01e2008c1f4917d043e116446688d111ba0e1c1e240f188b6087c13480a504ce11641ae8229044a14cc1fb830d236e150c0bc855b10f2033c1068623014603c44688603089a46fc3b58775027242743db82e7109e) (ReplayFast.packedGroup 6 0x960568025011607f40f7847d02ca070431881f7065215242a5853707de01cc1b58487023a04dc007852f0a9a12641c9454d925e33aa297c92f19790e4e49792ab17a20e4c62b44878c6211f438781f70a5e3254644892918fe4c44241839286d702b4012808b038214bc0258137023a0ee46404073815a009404581fd03de11f40b281c10c621c3c0fb852f0a9a153c1d0807325a6012c09b811d192a322448d892709062d6a039c0ad004a022c0fe81ef02ca070409684870742152c2a48025011614dc1f785390d8e07dc056832d0a5e15342a78c95191224a463f891b06d6120c2d0805300e6167c5c08b5b170627d43ea844d02ea20d45a387330cb1121e2a58549015a009404581fd03de05940e0853707de14e43638329023a313c09b800f255607dc29787f7090e2f94669871718c51fde6a388eb0fee2efc5fe8bf70e2f091c38b48eb98d22f1462c8c5500a6167c256900f0f9e15bc9bd47f78fee2f3c662807726161f323fbc8a504021f3c12387db0fed18c623e80ad065214bc012808b0a92152c646891d1872070408e8537026e0fbc007804b255618c226bc03109ae48ca23ec32911d611f40af8c3888fb245c47581f70652247c48a847d188e120c1de85351852304402b85af077e309401f937d2465247e0af8328922f0ca40af88eb187207dc23e84ad077a30a2475c70f03ee245c48e83bd11d612b41608cea91d707dc3878917090a15242a6854f16b62e0c475844d0106268a475c1f711d524760fb82c11a6523ae1608d1489af42ac03b4201882a504a0fbc0ad004a022ca038328815b02b42d2832903ee1a842979221264a057c60a41f7815a0ca429781f7178e18f447541f7815a07dc11582470b4a0ca4350852f004a022c2a6854f0cc648843638c4b192244841e092d324ca320c493900d17e107de05685a506521a8429781f7244232320fbc0ad06521a8426b40ad865214bc012808b123a080464a8cbb0576311c08e8d33189e30340af8beb03ee247c09b818f0e2e33649368d3f07de34542ce80ed0159247e0258cd90e2f120452841f7840232ec15d8c470a5e3254194871703ee091c48f8c6884030af465982bd0582307c194815f040114d602e92aa8403247424182bd004a022c100854d03de2f2c4968ca7077214d46548bf3195e041c25680ed134524b615e82c1183e2f2c2cf87d90ed214bc63c83290e2e07dc03b891f18a101de0188051048e01da48fc2cf22064c74905491d8e1e349c15e8cb08e1f117495d92b908f90ca638783291946247415e8c96923b1c3c012808b0652328c1608c1b038214bc63a811d12691c76010826086530ca40fe81ef02cd0ca62d2870f0a5e31d431e8229004a022c38b81fd03ee1c749688ff525da0ca4172452f855a0abc149870f004a022c297891d1836501c48a491d8562009404592d103821c3c6518d3305264ae448e815f1252247c60692f7004a022c96886c71a7e24cc9368cd9082a24b2499c59d004a022c1f7892d19b210641dc8d151a0224cc675492d890221641c987cf125a4bc248fc02501164b440e08d330e2e07dc023837106960cac04a80c907de107c6278cd9003612041c992a318d114be2978c1f0e1e325c6598025011615342a786a10b4a198c363815f1972167465784d7123e448465483c124da10648188cab17e624ce217900c89af15242a684d70c0e24c64f98a5686530ca4910470f8e1e0ba40fe81ef0b4a059c38782e9004a022c38b81fd03ee1c7449992d127920b8c172863d24424bb4194c5b90b2a1ba412b83288e1f24f417d82f705d21c3c38e8939127e04744a0804312621a94012808b0e1e15242a681ef026e07041bd8b1d164613245934941927a0ae41258bea927b24f449c893f023a0ae415a8941197524d60fe81ef12692506012808b038215242a58537026e0fbc025941319b124fe15482b9192924f62a6854f05d21c740fe893d05ca4484171863d056a2394012808b257615343718cb3195232c42568a1a927b0ba40fe81ef1266059a49cc2b70572311a49bc043026d24d609b804302d524ce174802501163fd4968930c92630ae4699492f8a9a153c495492d90023122495c5b7076d14be2978cbb055a3252494cbeb05622f1a48fcc51048e2f2a3fbcbdd178a2f643e6c4ad20d118c66648c5d17ba091ca09452f85620af463c447d8a96153448a847d122e30ca243c54d0a96324423e8d2087e70bf457d402587e600940fe81ef02d50fce29785a50d4218c4332402589ee0fcc24380250856108404b92da8c63121c1f984f7123d121e0fe81ef090e13fe1df816489af15242a686071495121e1df804b0a5e16a424392bb004a07f42a4854d03de152c2a7816b026e008431887cd0cca16241f684d709fe27e44fa84cd13f913fe31884870a9213fc55a47cd8d4214ba318c025009614bc0fe81ef02d604dc00d802105d216a424385490a962e2c4fb82090d42152c2a78b5d0a9a2e042a48b8b0c9619945c785830b1213349a990bd07da33842178cf4890f14bc01286310fee122c23f848707720efc0fe81ef0a96153c61c8ce10f9a00840b586a11a12472c217858907da33d2493cc83190e10bc64044878fee121c23f8cc8923f1624215930508411fde29792bb0fee33142498d188fef0efc29792bb004a18c43fb8c330096)) (q (ReplayFast.packedGroup 6 0x424c3b582dc98c73d7488347218e420d5261dc219017a07040998c3a98c308bc4dc8c9f1202285a62ed429151e0bc45384c3d8b3650ec2f74c39a15e35b2584c89b187123166de84171e9d21c612582451ab5167e117823d0427303c2cf4179a492084c58482e911ce0a1462e834b060e0d8435c88c5106a19ac3428871225e19fc0bc487189ee149c6308c3d10e22a2c9fc89d490e33ab454288711391318661e8c5f15162754562819d1569317e2678ab1899a2ac261eca8f13b22ae40ce8ac89877041c61d842a918b0a144738b0904263174183834b0d720d8441a82d306c220d434281470432020c2e58165118a0cac9a08105187a45641e04c5d98b20d2a109c8e70106084c0de81a71146055c84d88ea98b706ac08242138432059410988d1269931663a286290d362912280c50115892c26473828506aa0d341b0817f0b9e0c1c041814711d62c2262bc6bb1069315654d91271501314e11f801915950886110810687670ecc1da84f298a3228c9b24beb88f221ba425c84b1eba450a5a2c1ab11a20412584c219220e059445192f6945f45e484d90b117d52316462917893cb24a4a3185948b5b28a41798a2e803f2d142d68b0913ca2d0c00f8b3e989f19dc5224c4b86c2080a623c047122d30fe0de835480cf019c0a483b6987b45e484d810711c6454c2c083b69877012c4184c39936e0d4261bc09f030a0fb2601cc0310e90b76082832b05ba2eba61ac0bb016a1d2a2eec5dd011a10bc94592f898671d2c015811902cd23f620488a48a931a1447e854902a530c62f2847c985b092c6c54c2b844e055c08c804b040601ac04e802a985314dc463853c8d0f16d43434c278e7e1b9a612c2b7057239b2611c91f2629307e5e29192983b07e40f5816698370c441508589267530665e282e6982f447c0b18be2982b086c1af907321be2f8a608c4b908f930362f4859484c302741304c0787724d849f746c18d821af44704c0590a64242601c04702d1212e05d80b5109530062d2891d0cc12ffe5e38e7a90e3195443848c5808e23125fec0970bd12fee38d870d0d492c06580903697f30d8423e86cb8a921b2a5fbc5e90bd52fd635e832a97e71c4c5f94b939726187a18cc5e506312fce2f48bc497e304845294bef85c6246a5f5c8e3076d0c6618c825c97cf190c8844be587ae407214dc29b06990e4e303839297c7250411d4be18e260c541734bdf978a11f2171c713062a0b8a5bfc26508b206ac05c8b7e97bb1cf448d4bdb88fa167c5e2824097b30b5c23e414d839e0532365c6bd0b291a0636586810b292f5e33882ef26d92f5614e832b0d8216525e9c21b122d2f4627092d48e4b1c948844b0d8a7a2c342124bcf979e12842518f2e979f3cac2528f4e979b127c71b4bcb894a128c7d24bc78936127424b8fac978b1a0c33f8594862f099422c836504aa0c5c3a5820289e71aec0c284f2977f26345df4bc38bc611f25dfc453133d2eee12b8594977321cc7d346998d321a7c23e4931842224c25d9c2b11b592ec6499812a975f11f419587ad0d0d2eae3d68668974b12e423a4ba3862e0d2a5c9c31704052dfe1b2874b12912dee10881c496f3407c6f44b73812603025b3c0a516b31cfc43b86e6915716fc4554b518e7a1baa5a6c1f303d60722017c769005d230e04a85e721f2230c1f64b499e3e0b047144a9995323dd25a3c74b125d2cee0b08159123d2cc60b0815904052c9e48f80c49647226c1014b21823a00aa082c10501fa080a25ac4c910da473c25a4b178b522c8257dd0f524f11b9606586e495971aec5274abd8e96410a368c6d30da23f4a559c59d0b4239f2327c64f0981211e01b88468e231c7c38886a4954f027c04d891483a349e40e8876c95330b047214a8985823dfa529c7ad0545293e2f183ec94971aec2794a498baa0e0c2cc862f209a4122523c6b7031929161b0887d08f928c6217902a940f0c143a486a493e72c5c16082af1e2526f64de82b7055238824dece31055e3b924dbc187030600aa4d9c6a50cea0a8a4cdc657099e14247ee49619062041a109c21302ca23540e18f5c92970d8c0a382028dd30c0c33d873d0d4a171c2e6889f0a9a183c37449498432036410146958bd61a524a3d1250849251618890528723168c1c8494384d209f24a0c06500c2080a077c44701dd24fe48b893d834a080a49cc0e520f124d604e820291ff08540bf83430389009601288fe91c700944714907804a241a499c02528c124c60128b4c8f0300943c0492f804a2dca00bc025002d187e012861e854f009415344b3804a12ca496c025283124a6012945e924f00949a14879804a21e248fc02527d1190e0128642923b0094a2c491b804a51a248bc02526b12456012903291d700949a24853804a4d5241ac02521b91fde012905a8f5b00948d647ab804a489a3b5c0250f591c96012922a8e2f00943d5470f804a46ba02dc02500b51966012903e8c630094429459f804a444a2a7c02521751536012876a8a9700948144549804a41ba297c0252045121e01290208233009408c447d804a1c92101c02504050e4e4988a4a833b081c19d945503390dae108934d02cd0ca617e84cf25e907f633b86a481571bbc4de400b8016001405541f7885e0e920f7d2f9085e4b943ef40ad878216dc2e8408b8af61742039c5830cc9) (ReplayFast.packedGroup 6 0x29d4152469f8c1a10ea1b2c4091ebd0a261b2828785120a1a34cc69f123a1a62595cb2b12b531ce87c86ee90c73bc41578e42898f0af4a02440d90c6131c2064c7188aa5022206c40d1f56103c6eb4c6f8b9e0a42636c64311c131a654288671569319e7ce82b11df517767088e031c7e177472046998d8a1a62144c07b0511318e15e82ad1df931867b08c5f8932120c7ac4c5595762a1419f89ce8b7718542dd4c53a54a1bba628d0cd0b75312e0ba84da982b113454141bb83e230520d7c1bb035e080a61ec24528252f560c284f48307060c5ea41a381921ff40d141b78d7613c20d5c1b70356080a583cb0713712f7e38d8bf2955711145554a75824229d23abd35d0b121d5a5e8d3f10c7a0496092812118960a821f5c99507d52f0e2ef85e30a9e15ca59aca411149212e3a1884a93cb4f4c48e49958bbe2f0a4c6cbd1131a26542268b348c4f189c4f2436386c62f7a617cf711bda06447344b45a44a2d12613cdf7032239d24a3c5810af216244a346838d0646125e8c9931666113c5a9488f953a223c54d4a41a09e4ba24b3c96708ae29b24afc42517a210aa045c5830115233659f898f08ae2d021f3c95f1482257c46683e695472ad44b7844d154530560f481c4948b461c60a48c18e8a2912374c3630dd11d4628b93b2866f0cdc3a8438b89960e2a36ac3410da91dee396877a8887081c2214879882a230226cc0a509b1146610888788a1f143c28c4bcb893a2f2a5f8c1fb17e12dfe0598b7e91ab167423748b5814a235206ac0d51169309601c91ec9197179c46542858c8a0a12487c733121d303601f9232912710744494bff889e457a5e3c4e1083215e41f580210af611ea109c22f04252dde1028b768887150c22148c18bae230231bc73122090d6e1ad86368db31ca436c44e5824e13922abc3370aad2826108944e8a27144c50449f991d614644fc4b7985760af471d4b4587de2de22d5c5ab1f4e37e42048fca95fb2d142038afc968b3cdc1f88f3e9657124c595495b968a2f1c4ad4bf7880e30f25e0ce15094a3b725a2cfa51f52128c7294ae99c0a3aca4a4c8e712910fce1f98ae905ea2c72483c099120d2cae24c8bfe88173e9c7cb840b1f49232e05088ca95cb309492549e39656278a558c643098529d609282029063029441841878042061c97f471f8292481c38f89e48a33145428c8b9694c3081c3978ae494b74d1c72382af1de5231e37688c70a6d27ae2c485e50d0e11f219ec33d21d925263028c0c91d7154491483cd0a12142c4f5485f89da05241de816a8d031a0423e47f79122153a06bc0d7277e2a422f9c7d1043225044a4823e8ad717cc5454549808e4a1219ec7130d010cbe17d82f7151d0a1618a82a08507250411f418b8b96165207fc6cf1b1902f618a892680ff29b41188a6080f70a1403d807f142602f40c58363065a239c07f817f27ad02f603f80bd2492287a05ec07f00f60a1450980bd03170cec4df40bd80fe01ec1428a13067a28945078283141a0cb45e08a17065e0bac508907721fe062c3e48a150ad6287203fd24905060a1403d80bd0a92173c5458a8f0e66217c39f82fb065a239c36b88eb0c5201fc4e48209066a29d435c87f70dd619ac27b92e280ff03fc03f90e7034a45e248cc7330caa4f1c48748eb951e0bec52d8a67060e08c403c823b1d21217e10c832d11ce2a4453f834106c227240bf885f01ff08640a3894b11d6041407f8c5090bf2a3c548865305f6296c533830717c608c43318e968a930a1405e8a8b0b9e2a3c2678a84817b01ec47382830b9e18a4315854910be21dc17b832d0dd6309c27b92f514c202f4480c91d2395217e42f85498b9e18ac10c82850506020c2e585c50a92424c0bc45498a920c1a435c14902f1217e03d828505060bdc42f4331866230ba42fc32d067a2b4455d92f5275e29fc27b886b1245212e35b847c8e070d6456745f3a7522b42199c33314f1054e39a872f15ad035e19e833b13b502f61b18c0f046229b2058c66f0e6a0da442f870280f7054c06b85cf1446212c1428a130e6a02c44739249143e3a3c8b284f70f9220bc50c890f0a0e26fc50a80bd00f5054e174828501ae284c2e78a2317ee1f1442b87350c5618a447382832492172c2e28a1f0be61a4c44e866b0cde283c5fc8153143517ce51182dd899e286206bc28501ae173c04182dd168a317216ec0d7010602c41418d6b048e3a2c03c9182831b092c1228d5681af020c2e780b111ce0a1414186290c56172c2e28ab112020b7411791032306303c16b800f0032006c06b883517f221dc35d8c53043245fc4a59207020e063405e81ad02f2405c2f98a9b1232315261dcd4d048e380a5fbc73506d10b7605880831562173c9248ea105ba2b0e9048178957f1c4c5fb4ab1a492173c14189b90b8a172c315808301623a8416e85498a9205e216ec285060d05e60bc82dd159e132c55f42dd98be1324561417995722ac455a40bb880e103c6df40b182f20a1405d8a130b9e288c39a82f906d21f143e08857213a0b7442580b10d26283c3358f98909708649248a1f099a286c041909285bb0a0c6308a0c817705e44738083251e0b744258c3b18c6086407e80bb122d2d160a3910685bb05e4041928f0c5618a42e788e7050a318c5a2835506964f7c3fb86b90b6a03f410c90df02d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6f405288d080d30d6c0b4804700f2441c0a4892b004a4ee47f2821901c2075c0f680690b9a0f041da94170192455c5fe8bfb0e9232421dac219016a300c45d88b3116e222496288ae86b703840eb802502d204e403490df11ce0a44145821b20e610e40b581451fca22c413e871517f616cc7fa889f11c20cac1a981c10976287c5108957142e28644919332867b28ec51c84c9146d07ee1dc842481c307b409c816903f601e410c80e083f7075c148821b02d60514012828b04e609bc3a4822703da04e40b485cd067a1a9433b8259103a07ea19ec5cd0b8e09361138c7a83f7086c0f6816903f6012c65841fb82d204e448b81ed83da07ec0b541d78b9e009206ac227008e0254626874b0cb1009609c802501aa0a1c1488079220e051c0a48fe503ae09f49e18c510b4e0f020ebc02501aa0a4410c8079051205a409c80e18ed6041a06ac0250aaa15cc14481690272086c0b58119028a03542d980e104fe185c85888a31fcd068e51182ef141d038601280d505164f0c2d39095043605ac0a285bb078103560129073043605ac0a28fe501c204e413e828b02d242542aa8069020e228c0238c0301aa1ff40d1892b07820e4c8ab8f3b05723f32070c21b051205a40b5814502721dac8398025212a01a40838a1f1446255c5078a1b1442133422b82ef1e7500960eb862902720094143827d0b721f440b5821104ca01ec315828900d2172c070833d143e288c5098a1b137e1334337824c867b0cf490440e18b721f440b5821111ce01a47f28a33001e006c96783c106b6287c5118a13141e286c17984cd01c10d6e26089290e3e11ec35f85e907b2405a012c281148a00920ebc1d702e709bc5228286827307ac85c402583ae18ac034816921be086c839909506f605ac09c8a1f144600944df8b850382198c512899b143100965118a1b099a01ec4ab8281141a033c1ae8733141e172c2e288e70c5218ac144835b143a1aec5d7883514221a1c0b98025281e40b212ec81f12c9075e473806903ae287c509866514461ccc03d8957041a283c33882f306de1f1442b82dd0d25075e314862b051205a410d9073212a0a041bd89eb04ba097c3f9834300222f4a034c1d70512437c0348871050e09d413785b904ca17cc3e8829102d6173c10883b50b220cbc070459182d20334438913302d6084431585cb0b72196404b8bf3106a2fe48c9887725da0d5463c824b1b220af46be43b5850e0994438826f1fca4b3c62e80e19ae23d2c79d8ecb21e236da034c1d70512437c07085b90be631bc07085b921be0a242f981d705220ed42e580e10b721f44144806900360064007822503ae0a1c899826f0c560f040bc90170c9e1314494862708f60f6455f43b581c216e486f82890be6075c63780e10b72437c14485f303ae0a440708fe5076a0ee456143b581c2172c7f28289078205e419ec5b91602315c81740e183ae0a1c19e814500f203840358291076a173c0bc433d83ae05a414380cd0512199419e85cf0522441c10c80d9028616440258f5d00561dac05a8c9b22ae2fea2c8c1d7019a199419e85cf05220a1c2e390df10d6357447790b30b2629a42c8901f1906326c4708bfb0cb643ac1a68a7f03191646122824b0b2235022c9c593187123be883814901b208646598c028b2742cc4778415153a2a4c5408593153521ae8838149043228bc06a8c028ccb0a1c0b481471f324504883816b0e3619fc14881eb0b9609f45e2825725d50cf60eb8169050e0a2419e85a70cca0a449e19107043203647ae876b1935199643581690c5218ac19e83b903ae0a1c02585a7019a0a240b581eb02f24a0c313811f04b200aa19ec86b03ae05a414380cd0512441c00b816b052207ac30c85c50b9618ac3148d5d04fa35bc8918665283a289c61c8cad11de21543e9883f0bde174c2ca8643067a05e2332c91d0cc9075e10d907302d605140eb8fe510e1075e65b80cd0e92086c0b58145028641cc14481690b9e3f942e68cbb009621d45fe8d6f0772173c10d915703ae03549ab8a5505da259a5fec1f9117a2fec352867704b20a2c7ae876b17f9075e6b7804b0772173c21c832d043604b43259157026e03549ab887b03820d0c52a88e518fe12ec4b38ac503ae29e265dc21b02d605148398fe5196e173c0668289197232c47ae828a9973086c0b5843902d206f40a18fe69963086c0b587490b8e17340a281f9212a0f042dd806704fa31ec3778cb10d49096612c827c996f42540bc4cb585f60bb45384cb3878216dc1db85bb0dde028413e425d93d60972658c67522492ab65678aad12e932be22080e3230532b66b78d5d081e23ba64bcc971c5612747974caba2c22a02654d22507cd329e429859490e321c4a104a2f945e0f02652c1bd018d328e2d3913499431854072827c993f469c2ca4c9d84fa0a1a62bc6290c56239c3c084b918ad326e143829101b209f264cd2250515320e1438c830521325e24c849b1c7532562d285d099230a1c14880fd04f931fe6b7855318fd323e04b8420955b11345564c8d857a3c62645c257050d322613993e6990f0ac47a04c85926608c414a8e82990703644584c7b8d3a1a5c63d4941834e2502640c6390db62392260d02f146612fc26085bf272131fe6b982471d2531ee2a6891d11c90a261af828898f33c6c15e8f4c98eb) (ReplayFast.packedGroup 6 0x27ac4dd8b108d070b7c341919290bb1fcc42e861e979b31cc4444919944628644df8919143d2f265e4850b0a12276a5e4cad10a2e275257fcaff137d299e17b82ed14cd01ce2bb8072978b1adc9c2431d84ee2f6204ec09d063a4aa463a4bbf855a0af46b44baf84ca11625d4c371050d2e0e5aa863716652de620b91b495570fd493b40ef9f2a03bc5558acc96031c643734625a4622c022aac82b105a215c41c86250d1913d627a855517a92dc65fc86be862f09c418b4b6da0d60b4c21f455f8c56265203fc07f143d0d96396855e817702ec1b28dc8829b48240a641b9818e06e45934b11917619a4308498b98c6262a46cc3ad0d3d112e2258b1108ae2362587cdf10582365a529c8e700562c3c06049e393c6294a53bc605051529ae1588d648d030a2434041dd94d62ae455d81dd14ed2dae60a8a8a96af28445128a0f03ba288a4c9d1850b02493a4c8c993099a26425a9c6a1225503ce06880f2925724ac1e04b4996c626ac2278b98961f226c09545c98b922c3a582d187160902f638480bc8307009c0c140e381c6476a4dac34321f5212e1af884a84b3037412c45e1868a26d213dc5e104f52c861148b2096871ca49ff4b2582be30aa58ac361175d2afe38d8abe961f1d146274b05a4c2305a49fc047127d02f638a80bc9233133c48c4b0386be2f4a580cad1158a14144ea43b1876228ba52ac5111569065e52a810da73e04344b8419595b6065c0ca8d9295ff0cd45084afd9136072a57ccc8908f91ef63de8c2e95b738a478e81931b61259e08e866912ce0a7a0c4c9c913aa275c0c4894c92df02a44b74ac38152285218fc31f08f9223e6298ca088ab223c22a845308a225ca558c0e5051909ee13d87f2952709e4146445592e21154566499f933e2de45a44a89810213f2536ca6d05722db2536cc8d16d929a610693b6933f0adc15a82b91c9925ee17e82f512f5208653a829e8c2320844cf43af875e184421d48df91be1f224cfca891c8d236e37789b911b51ef64cf87bc948f08740b244919cea3f742488fd4928325041834a45824e00aa51cc2d3062a11f2517c0df0881289e71e82c11ec1278e1b0829e830b061445949878056037c5f2444b8896261a464c34f06c22322259c4b30389232610188c908f926162f592068897112c4c2499f832a065c6cb499d964a2d4a035c06b0055218e43182bb055a3882347c7330d1d263611b8306849f317c12749558c8625524c0c2cf19a925065e2890291b710f421d80e30b79111e4c68bbf088d11b6117823b181e2504820432185a20b4c190846d04051c8e39189e28983130446d444b8896115c4c048d9889e2c3a223cc71133a111c4cf40df81be2362481c903060d19ce57f8b030ce62ea24fcc9b102c926ee6c78481093226ea4f5c8bb18c631824ddc2471d7523be47793f2936306d40d48202935f0aec15e8e5892ab446c2718c1112a9269e75582471b05266e4c189ad067e25424c5ceef05623d824b3c64523bd0c86101832118e925663a782e692ab190c887494f903640bc18344c38292130c466c70b11990f364fc83cc926b361c1238eb2919b1c4c38d86808e03233438042a38cd20a8c0a1816491af19a45f8816491a3234446b492985424f4c49948ef857a4fd2468c2bd055a3c5245dc8bb057a0ab478948bb9efe0ac47794125824a0a8a444d225146632823cfc79f172d1c0656d898f15de2d0c5a08701146d131e2638a988f3f2be45c18b050f3e2e2a197c32f111122de97d85ee8b0708f410986b9116d16062bb85810b064bac60f48b7845e303c11e823b17c6084c00c801b148d1c760d3911e863f179418f871d054d22ce35d84f4916309a414348af92ca0bbc4ac45ad8b5a290a451c8eb16e22d5a444ca1305f2288a179ca8b159e0bcc536487181961b9a035c74b00d521ae5e28f9887172a7c4b58a9715020e2c54a481fa6fe17c23d0c09912691dae3878c9e8e83004c9ba41a3996a068a05fc0bf016e1d2a362c91f23e91afe08e89268d272a441ac8ad0876b0c7c1da4665943e0d64509464f93aa253422689cc8c4f354c2528d908b6716cc50f461792aa262c4a745f3979e38ac5e68e3a8bd33134618933a8bcf175c5e4440b881610142038fda8b67113450b459381da255a2c8c7a110a9159e54d8a93089a25aa050c5e701422b2c340455583e601aa265c53b28a512f689685950bd62ac223ac64308e911ee4d3847b135e132c4dd448d9efe3d6c2468f7689773b841588f2e8443113411084cf09922daa23dc4cf099226c2110cbb5089a13345ad416b95fa3cb4a1c8f248273120479c4025804a05ac09c90b522fe088414843b58bca1b12165c213050507b625e872482d705ac01290b502d2422c3a08c3e82d7029401290d3050e437c0f68025043a04e4101814512963f941da827d02d6159c16543b58e1a422a1adcc871dc90906025891683af2c5463c416b827205a406a80950432300a070c21b0e9a0dea05ac60900f61ff48fa407982924824a31824080d33ecc2568fc6804b03840eb813900d205ac10c810703ae0384034816b220e05a406481d701c201a40b58025277201e47f28c07016a505c4778cb9050d02d60eb80e100d205ac10c80b511ce300a0b5c13905220a2c10d861502d6203c13e406986b604e410c810706b6441c0b480690193)) (q (ReplayFast.packedGroup 6 0xa42057c9cf005a42d44ea402d80ce25342a8802d01b6115c4eb402d80ce25341068551015e133c26489d913a213b40a483df07422734068802d13b62f249fe85fd0b9e275a016c81b0cf200b4445873d1132246c23e81cf138a0d7c1b089c9138e4f3c1a5829518ed02be033894d041a06244eb80af13b60d94413909d02760afc033894d138627144df823128ae27348e6823b1d690afe0c489d7057e0a044e442bf82762714033894d041a02bc4ed836510661f2c41289be827702bc2a8813b01ae0afa09dc067129a083405789db06ca20b43bc818913ae0bfc53040af8312275c033894d041a00b444589bf05c604ec4e4838905fe0a044e180cf015e27643ff882d0ef203e4036855b2082160411f8d6e82770b8c4df860306b2209c17e881902762762171c9c5137e06244eb8067129a0bb41ac89c905c627643ff882b10ae2272171c21b06be26fc4e282ed0e7e00b4182843905020d144e18583190a271a0c4c2e30d8e06244ec8067129a083495688330f9620b441c888d137e187431089c91f1a1a2c2aa85f90bf61664326904a85c7276c0c489d900ce25343458651139d0626033894d041a4ab441987cb104e206430c855105c627141b689c924ae06221b6c067129a083495688270f6e206441987cb05c6271441587b5005a10e4196836d068a271c90689d3109619e44e893e505da26fa1b6c067129a08349568827103220cc3e582e3138a20a441b882b1022276c211867913a2242422e836d00ce17b44e58439065a1fc44a6839b0d5a274c3fc83c307a62ffc4e6442393b610e4196874906be019c4a6820d255a20a441b802d08fa1a9c1cdc77b139d0db61a9843885c71cdc0168147060604ec1b684390e92246c171835286db019c4a689c901ae0db209dceaf005a2f7435c86b7139e271c4e9864709f2218440d89d081b701ec4ea802d11162794211864f13960e7406d91cd130e1d041cd40af91222f72016c13b13ae00b42e789d8805b02bc033813b13ae45fc32789d5139a00b44a6413b8e1a04ec84589d48277186409d80af139a019c4a6844f005b03441068441005a03da09dc9d913ae273ca218067129a26fc2fb871b111627541068457257e3e345e484c909262744374920714660ef41dc89a6815f182430a905d0d2900b636b820d0882419406887330bee1ffc90888270fe210dc1d080530ffe20ac4088089005a1c6c446920713a2273c3378507015e04ec3b645078a0e15544e48329137d1b5e26789ce888303442fb871b0eea1de43f8882d086e1ffc1d084cd240e274206dc9d501b6110421189d708ae1a56033894c888327944e583d313a60f541e18419083627944e78067129a083422b89d70b9e2764267943d1bee3f6c41383b9103211048c691531db600dc3d940db93aa036c21d894d08ae275c1dc842393aa01ec327860900f6253410689e51396108c2e789d90dae0ef49ab843b07860f4c1ea89d30c1201ec4a6820d1116173c2e285cb13b2165436b8081077a28bc34a8441127227443f984cd053a50f44e38919104d1b5e39983c1004a0eb417489d1099a4b82211c60900f6222c27b855307361b5c3fe91f5243246242e28a2d0f4e172c91883d50b2a1cfc48e86e4873713dc304888b13d60f4c21191f9075e0e6c35d49eb93a613e44e7455580ce086c4a6820d15f2275c3a6855513b627ac1bd82e905fe27149c489ce95f3019c2f689db0aab155428389ce8aab26fc17d89e50aaa21fc17f89c50ce24abc4e7455585f61ccc4f28067129a08342ae8af913ae155432a89ce95f31ccc4f2820d0aba20b43bc837114c30a044e180cf01f2282e036802493d71ccc196894d041a2794286855d105220dc87b86f9137e0bec95889ce8bdb2534286872d13ca08342ae882d107217b431049e588a2114c4eb807b129926ee399872d15ad26362dd847c909b3aac4268eb092c3485c57c49558bae094a49fc28717522e1248cc819231922ee2d085a31e5d22d67fb8f2b1e8a12047a44029805238ea418cfc91f951e7623e82d312651c7e018906080b30164073470385ae08f22f2c5e504c11b0e29986ec8b77179412f42e797be0b9a28ac5151b32309a28ace471b8e064c7bd43b5859e049215fc9d5279a272204ec2d1013a080a13fc703151d08664eb8515156d081e9e08a8c828b1eb41da847c820f498c54840678512019a07ec1a7090d036604591ca810744ac472869d13c9019e04180668193263414340ad850e0bfc11e406780ce08640568067043205a40b288b51eba2dfc5d440ad826a04cc06c80c90159036610c88e712c102b649f879d1061019e1448083015a086406c8107188e02b413284590432059403385a701f9019e03d80ad04320094132845901b2041c0b28c350bea051c0a2924705d209fc1e085b70b76019c8488bcd111e1b0c2a7808b0e4a21bc92084f70e3e0afc62a8a85152a273c55b8abb040e17b453086fb22191c7e27b802505d20a8e0bc9432815b020c012821900f602b42d383b9050e0de45d482ff060a42d4052808b0ae64f0c38f91cb054605e445d40fd9eba30d492c40ad878216dc10c807b050e2ea484882ff060a022c05682a30e0e055c48c80fd127d246603d8219175216dc848828705fe0c1485a808b05461c1c4dc837905d242c4505891911de03bca17842b12aa) (ReplayFast.packedGroup 6 0x1a8c2e385cd01ce09e42a786bb06bd0e3606e828e81070844041838d02ce0c14224c5cf01b50e3604188e7071a05a462c8083071a06fc0b4438d810607e41c6821116ea05fc033815921d222f45fd8449065609f426f8bf08893020c1c68159117a11241a18bfb00ce239c1488c8b0b9111260ac806711ce118422491de871b020c35081690d3a0e342e792b68893010405f936a888b09c45d444418ace11044b8844512d91106224845315510d8620c8440851b14cc5f641bf860a036a041c133026a020c1828157116224ba0c3c09904f616ec2a74083826a04cc0bf83610422239c12a8019004a0afc04191870e09020e1b0817f004a24540df8211026604d412a80911fd226d403388e701be006415f828d2372061c45e887d0105061e0c393630c7a190426f86a4851b08441b0817f026604d412a81bf012a0264498802484ab239c38b8874837f04cc0bf88e7038210e42fe85fb0c060a340df81c1026a04cc0bf83610422239c1348255096621d2146c0670519180e0bf8967064517f609a813302fe08443828ff3129609a48c345fb8e8a21f41938ff5136510f621d827b08790e36182838c83eb07c40fa8b928b870dc401241258f5a04922c8c03724f1152603d8a208a0f26dc87e44d78b2a184c12c44bf8e261c2c109870285a71c2c16989e288eb038414544058e6a0bf47c943eb88a64aba124c8cd097d02b615d8f6e80eb16741cd404f85220a2c85a8ca8805f019c01784051dfd00be0278e8907d635a4028824700623c2c0568efd0b4e00bc03a87610ec61f6c3ca92f91e063f8c78b943f1b5d00be0568efd0b4e0fac6b48f0b0062013c74480ed1b5e00bc77682490ec21f6c97c8fe31e0500be2d3802f07d635a478580ed1b5e1bcc78b8f15009e3a241f58d69048e00bc64984751df21bb43698a24815b0fac6b4804f1d12014412380ad005d10160278e8907d635a40288247005e0ee477e80ad8b4602b494043eb8a0e00bc0278e8907d609140af8eec87d700bc0339413015b3c2c20283f108123c5478188931b5d00be71380ad005e35a41df8efd09363c4a017c04f1d12091c028802f07de0fac9b78efc87d700bc1f7804f1d1201441238e271e16135c78185491e2a107c1f58dae8a93389c05684971e25135e1f7804f1d12091c785841b09ad00be0568e27005e3c0c2a48efd0b4e405c00880131e26125c2428f150eae3c3a2a4c04f1d1201441238f0b26de101c78b402f809e3a2402882471e1600bc77e83f126dd00be0278e8900a2091c7138f0b07723bfc97c802f0fc90fae07683ea89af10646d78f171e2a03b42ce93bc815b02b42a48d6909ae0ee477e44d7809e135c7444549877a02b21f5c03b0eca211a056c04f1d123bfc02b8e27015a35a412383eb12261e621f5cf170b3a4e5c71340ad9c4e02b478b8eff0b3a239c314862b0c3200ec785804f1d12324c1df8efd1e260e5c3e787db0f9a41a478784ab0c862fdc2e9908b0b8605e2056c0ad1dfa0fac77f83bf1ad205a40278e8900ae389c01d870717520dc41328291232e03a498743eb809e3a2412383bf1ad102b6033804f1d122944122870725e63bb2027c0ad04de3b0c13a82651926152478b859d009e35a41df86031e163bf46d781f78b22201a027c0ad0a9217d413a804f1b5e07dc03383eb0126324c97986590e0d07de0fb8c93015a152478b804f1b5e00c4036826f1d86175c2fa82750c3201ec78585151dfa01241dc8f13097a48240bc91dd083e06e225ec5f51fca00649678659048507de2e78c93015a152478b826f1d8609940fb8bc31e0620ec3d287d70eba244477e83b91e163bfc2178aaa83ef17340fb43eb992604143c8820283ef15247898c93015a09dc2a786a30d3608942dc8f1704de3b0c2eb85f504ca165435d84bd0d7a190c78781f70f4a20ec1288f03010a293c7578bcc83ef013c6d780ad04ee09d43f187d707d63c0c80e91211dfe014c25681f71e150fae64980970c3a0faa2a4c0ad04de3b0c13286151b5e17f46b48f171dda092c76f80310b3a175c11687930f3240543eb883b04a23c0c042861d0a9217ea30ec03108363c2c8628efc8bfb18546d780410bf91856056826f1d8609940278d69077e3bf478b8807070a511c3d2460380ba0894020810302be05640b08b3b14a6291410145fd9dda02b413a8c931dbe0adc7138103270624522fdc2b71c4d17e603381330e8102b605685ed80ce0a2a056c0ad1b5e460c03080650032324c03d92cf0cb206ac383457786020a1a0a7c14f050d02b68c38d69009f3c5c2ce8577230602b40278eed04963c2c07690628aef3c5c132826f1d8643c478540ad8b7202b22aac629145d14562cd8407116d141e1df8efc89f701049c193150122245223ac1bd02ba055c362444b8dda26c47f58b00888310ec80e83bb231110de38584fa88471b7c36d891d194d0f9e4d78a2687370144123871e86db1ae47ff436592860a2a1afc4751761067e929884308dd03ae0ed80eb033d0d664b78a9486433a9c1588e8485ef010c0b342e383da080a15fc1550a3104961908124852b15ec2bb93128463073428a802c839f239c34d87f711820d320c4c65305f21a3209dc175226102bea21806700ba1f4411f8167244a086c1f382f7089500b64e7802d13aa02bc8bf89d6815f02bc30c80db80ce))) (q (q (ReplayFast.packedGroup 6 0x2e3458c8b8f089e2bac5ae87c507c6215c0c4cb810cde0622089c14128861ab40898b9916360cfc575835d8f8620dc87b414186ae0d7456c4113889e1ab4102908b0e4e510c01e811315c22b7456c83e3067e2bac8ce8adf0f82186c47b411398aa033c0ba820502262d8c58e83e322da16148ce8b7708862e1c3e480a7021604f43df808922ed044e3568175040a044c43290f6822717fc06786ad213a20643af878d2192213c8bb84dd0cde19c493b805502261fac0a04675a392019c4cc89ad0aca2694356867507c6268a33ac067135225e42ff835d239226b4a2189ab0e5245ec4a8803d0cde1e343e090b50cb32bac4c1419f806e16740cf435986b200b21c1c28904f62632044c38301124b9a008c41900210a5e57d829703a119462eb85fa89471334a1e421f8a72109a0e2c215038900a6014821f0946122c7eb464f92b62f2c59584a11fb9193659d90468c8f019c81346418ce229ba090c07b053e0c4c4948121268111068708c25115a49e2008cbc7202e0044009875681df03bc03d84408c6b026c06f83e88c43019c0634507a5222eaa26bc0a50a0d008e01184d683eb07cc0fa43b18b362df209dc5030275007600e83b083db07a40f640d580ce0352169c71b05a5075603081d4817b1c6405e42598c1e096230ec047018206c4144893c8c2b083c0338a688143089c05045fd8b4a31ea2dfc15d164913062df84c08bf7166c45b422181d208822e8c0a50ed50ec600783b08b270a2436245878512308a2c0c5870b0107e6052887083db07e40f6424d8b4a0932238c47123e60f542e585ea8aef019c4ab45758c12240225ec59507b22522200c1db0801097e3d0825e896302941088afc84ff194c13f43c98096401216ac02d1586255a0cad0b501b506360c68e948323065456d8db9032238da131c02d1792295455d42178422071a0a7c3bd244900ee018803b1aa102b60568e66809f228c1e64029843e1242006ce6d05aa355473e80291cb2101c0069412805300a416a8d550772397c0298e6d029e2acc83180e9009d053e73682d51aaa053c72c80331cfa43143ec879b0b3600a4116414f80520b546aa807b029e366c2c98e6c829f01ec0a78e1700924dac73e83ef0052106c73285d505aa355430c8ba0829f39b40148e7d0bae0b546aa807b0c322e844ab83f5081e114c7328d9b143e085c1e4402985aa3554006c00d049638ea006c2d51aaa00341238e0c801b0b546aa8c43044a16e4014826504de09dc13a800d1c2e186403d862b1cda39f42eb90f11b3600c42fd85150bfa39642d38bf905ae12f2014cba90b7208f41678706801b003418485f505aa35541748c4304de09dc13a8e170c3a00bc1858e4d005239f41488031156603a4621834b069a316c0d786c71b362de473d400d9cfa12c48c18019029e15dc2bc82631c2e15d40068d9a8aef16e411e85770ba1053e2dc823d059e26e430a87150c42053c2e846219cbe169c16a91711aa9185616a8d551372397c62186150b4e45c2258cc4304ee17f425886158b7208942e886c10a9d15d616a85751aa917f613a82770bea310c30e85fd04de385c6cd82d51aaa15d473e45fd8e0e310c1b885fc8bf717d42dc82e918860c242fd827704ea1874017830b0c29187616792ab252e006c15386a30c5644d230acc431c9a00a42fec1ab069517ee11e82cf005e0c2c5d48e4c8aeb43cc736455f8abe2f0a006c00d226a12c614a870707e3019c979400d8b7200342bb823c801b0894470862d0d46173416a8d55006216e470b8c4304ee153c63687ad0d7639cc0178115001a025c1f68303111100367398e791aaa3994583808d1cbe0f04006847f206239ea1bfc54f00490b668bf817885ab0efc72c8e6d00ce0b541f7840907e2366c2dd8e6485ab0ef416a842d077e39642d1803f1cbe48948c383951482383216ac3bf1cb2168c01f8e6d077a397c16a8e6507e210bc1ca87cf0fb6406497c92771c1a302c70b42d5877e396473682d9077e39641de8e5f0b4600fc1ca87cf0fb21f4c3ed8773107e39f416a8e790bf6383497487cd1ce60dfc73e8e590b4639b46cd84331c2e411422785908867257c80f437f9cda0efc72c83bd1cbe019c16a8e79007e168c1ca87cf0fb639f42fd8e0d20d212c497484330f9a16bc3e9883f06fe010404b85751c2e4dac060841d22f62cac5514575988a31042eb88d5208a15d439586190d521e3c979863505261c1a2fdc3bf1cb200fc2d183950fa620fc033805d254614d470b90450c324bcc38342d59cfa0efc72c8e6d077a00fc2d183950fa620fc0338e3b0bf63834874805d0b724a8c70b90452826186417d82d5225202bc4d045fb987a38ea2ddc041011d0b662038e7c85ab0b5416c8e3b0b1f0aa401745678f7a00b22a6d1b722321532280c291050e182c13e44fd9246140456844df89aa191a259c14d08f10e3610888e716f63f1454490e686bf084447381c9039a439c049817b008213f20ffc35f0d42019c108874716ea07fc041828b179a2f440cb89bc86bf019c1af858f02d10d7e0ff85c70b9a08445ba90e906be019c4738711042201f40408c33256e281c33a84d705150d7e03388e7010201f444d821102b24a3410141ff80ce30741828ab1042207cc0ff918900b6019c473808101062dd460e8305071a00ac0fc83bd28a2) (ReplayFast.packedGroup 6 0x152e1448c74849b0a24126452f851229d20d7c289035d14161448bc28a070a2439241ab851206aa275c2891329137614487f6895f0a245c944ab851230ca24fc2891801121e1448be2820b0a24082447d8512238a23cc289120d113e144893288870a24498443d85121e02218c2890c3d0a9e14482a688370a24496440f8512249a202c289123d0fe6144864287eb0a2448e43c38512245a1dac2890fb90ea6144891487170a244294383851220d21bfc2890f59016e144805a86e70a24318436f8512153a1aec2890a950d5e144852e867f0a2424341198512046219ac28908f9080e1448202866309dc8b5431f85122f6a18cc5110412243484c833882171284085430185720032168c33500150b2e30985ec858b002c14cc0430f45084e109829788721122109c70505321d2414b891b04260b1413b91850ab641042de429784361d240a38eaf06061c5414b8b74858b0a2410d87490e0a0c0c48d821304ee461438e82ca8533239c14c80830dd20d5214cc8e70dd20d3214bc28917de1afa136c2890422247c0764107805a0cc4083425f85120dfa0fbc7130d95061e305870f0b9617145dd85d081ab0a2459d940a81570a241438271044e019c0ae81570522080c055854f18b21792055c28900ce0a44143827102ba055c06a826f02be027418387bb030e02ac3d589f921f2109c1fc838a81570a240c38307120619fc0ab923b0f7605743d085cb224a02ac820892a830f0a241dc85be828b0a241b88445028a057498f80fd1746252a0a2c28906e2073c06d409d85120474169809d0d46061c09e831f0a9e1afc0a282d117c1061e04e8273030d051614486a30a9e1afc35c8289023a0b4c28386bf16da051204ec11d05a6057404e81f706f20c1a04ec28905a202743d0915304e20e0c3158572830f0a241138287030e0c041bb80671042316414541f78cd2141c314808a83eb0a2460286dd16a5079614487a11865074614482111645062624c849b001903b610884d881d70a2434c866281a748943c3843c80ef18249128cae801701dc71e800b1c8603ac72080d30b72169c1df83b91c8e38fc21788db01da107c7248553031247749d89134831302945af90e706be292c4f8850316dd03b603b8e3d001603ac0698e431c9639041fa83bf1a9a236c1dc8e3f085e01242ce8067146a4dac1258e111c522aac2fa8a472032111c41e927c81d701dc71e800b0b4e3f8a069c0771c7a002c024806701a6023e20d808e81a701dc71e83bf1876002c72180491c96019c72083f50772391c71f85dd085e4dac813843d083e45ec7248553147d002e03b8e3d1b2a002c1df8d4c8017390c03b8e3d00160ee471f400b81da392c005943f049638a40368c3b006e01dc71e85a701d638440698a311c81034e2dc80d3224903ae029838101da392c207800b287e092c714806d187600dc2eb90f321e20a5c18482651302386a069c2890b7209bc8819273097e0b3c35e8707106a4242005c06d1c9600dc03b8e3d0b4e16743c987990f5e1dc4721840f01da1e5c82890c3001639040038e1120c630ec06985b904de449488192730c5a0b1416783090532386a057c59b07f649fc41d407780ee353405783bd1c7d02be1d08e4b1c86101c03b8d4d01d601749518e110bae00fc2fd900f0c321b1c057912b133e14d438340af80ee353472180eb0b7243a418180af1c5105062cd81f681d7380c0a08e3f0b5e015c07587cf0fb60ea42558e4325f2390472387cd1c8a11e4383863b271a23948e5927b09d62d42075c03f01d6392a0a0c077077a3532075d0c51c8501de144806d00ce01dc505828b05220ddc1bc80eb187616e40ea827721221c1c3d683b480ef00cc0368e4b0b361864314862b1c86009420390c50fb21f4c3b4883f208a384403b813d85124a8c1378019097e2632087c289120101de03b8e028217127c00640eb9c96504c2038e4281a701b40b440898512193202ac28904de0c64143837306ea07d4165403d8512097a01ad17f216a034c02a9443239245ec01a89fd13f6277c4ff8729089e082c4f694670f52159427b89f513ee19bc01e836f05fa270201ec9ff0d5a277c1ab803d0f821e3430d8c55233d00d68e48abb006a2bac542403581a60154a2183ef0f8a215c01a80890e56113c075856516322e3c3d4818881d7044c5ae408982262e3201ac7c3106e1f243df87890f82510c033803d02ea1ab428291770f160f0c3778b490e5200d458d8b6106ae0cfc3118431242a1e343368a48806b11742828205089e2c2c845833f119e1c2c2c2919d01d600d408790ed0886022409e8b5a81a7510c8e4917b00ce25444d589ad0226269485a899b01a6019c4d6810b12a1044e29094668217019c32c40d38a0a1ab41ae4055a39245ec03383ef022625444d689a9110225e433a85ff01a642d4a338983133613dc2908aeb134a1f243e084430b0a1e2484e88cf04d609b401a810b00aa0742089d443239245ec01e83ef216a519c84584f70a421c9c0a0811313fa27ec4ef89dd13fe27dc227820b0bfe1ab44f683e313ea19bc4e0878d05fa2eb2089c14121161c9ca21803d02262c7c5cd8ae3173a2e4422781e518aa45b20f2cb6507c62e2433781750bfe033c10287c90f821efc0f2909d0f1a432435888511896293425784048227422c39394430226)) (q (ReplayFast.packedGroup 6 0xb22002c0050a7e0114013815b02ba0092022c01111ce047c0238001012200ac03182c8804f0044033802703e2024c30e4027822e18ec1da910e800b00fc002830c801315142a092c3181900162a28541090213442a185451026205c40087d5008a1192000c0050012004429882b3078a166c0008387083a116c2498176800b0f1400280090a6200041c381e1002100160048005022e14c4159830d0a4a166c000863b0d6e0e1c3ed87cf108a4d7c208853f1826116a001c031048e08b2000c5470a8a166c1fd86a9000640641d287cf000100261df80110092045c2d485250d6e1fb47f187df078a0fbc1668386800b0acc002847f090a14fc071811500dd00160028531001220143f581170022499422d85a90a8e3f8c01383c481c720143f580050022045c2a3853124ca16a41e2845b1fc6009e96e83868013151c2a1854508ce1194004857107561f8440b86de800b151c2a1854505661204071846708ca001401340e38a8e151440187590eaa1f541d183a50ad24c82037c01102224f5422d40458ada0e5a013c0090ada234c1d24015a0220452008c011078a166c01380150a7e0fdc01c81170d7a0f443e78387100201bc0888115008901be1fb8011078a166c1e8838700de045c00a853f004e08a47fa863d0cf61a74275869d11ca32041c5889e80df045c03781110c7a472a037c027022e436c1568324808b470c1864027878a116c008802709260aca013c011071e10ac22d841307ee045c2a1854110b21f54411851b0d8e2cfc9d88662802b0fdc00880390a8615041e28415002a116c250859718410056008801509360aca00ac1170b4a005418683f700220f1420a859b0c76151c2a183fd070e1dbc93d84e1004e048c8508b3d07aa17ac2ca85b7098900561fb8011091e1fa43ac87d510b20f12008c06f07ee14c429f839900220fdc22d8193002a045c2a3854301c6061402289ee830b0fdc22d81930a8a0f8c1e589e681c7064c2a083cb13d1005608b85a90a8e150c2a28541073a00544f888a1140a280c1e983b30ff5005622d81170b52151c2a293b12392497c186848b13da0f8c4fa4011802214fc2a38541002a038c4f8813116bd038e20c81170b52038c1d6843b1092239c31d860c81c7106407183af073a045c2d485430a8a15045cf893b030a18ec3068360802b045c2a185450a4200541f18b81271a0c3424282b2802b151c2a189ef02622d72008c1170b5214fc3f68013002a0acc5f4830d0c7600445579287070e23642018523162d100e2a385411666100c1e243cb882e0f121ccc2b30a7e0fdc08b85430a820e6422d8be9061a004458b8387078a45f4299913d08062d3a1ccc399077e14921ccc4f700da2822037c3f700de0ee429841998a8a15041e48399061a200c23f819880df0b2403785308733012c2a1854507921e8c09b830d02220424935406f822e455c1f7804b0a860efc15985250d6e1f843ef875910461fac03783870832116c1cc818f07921e8c186811108fe11aa1ccc1170a86150428e851f08fe1b1c58b830c822b18cc08a8428859b1fac26940c38186055c0ae8404846b025c04a83ca82ef151c2a2854109a2204c40b87db0faa1b1208bc2cd02ee045c29884990565078e11a853082ef05dc298811783c6045c1fb8235883e496a0bbc1e3059a0f142cc811707ee150c01f8177061a08d41cc87cf20321aa41c3841d0dad08d60bb830d07f60e1c2708d230b12446c160853e82ef00fc2a18cd702ee4b7c1f782c1070e49bc29f41e3859a0f1422d81e3046a14c42088bbd10461f541c84235822e0fdc22d81e3078a0b342d38049202e3f8c1f78235070d078e16684950565045e16683c503c6116c15986f3061a1254365882310820af443482b1064a045c4a2811083c70b341e286f3061a1b4c29881e3070e1ee4158811083c716642a381e307f91b4e379830d00220e1c2a392930fde1dcc20186f3061a00dc16092670da614fa379c2b30906335c40188150dbf15142a084d08daf138459e46d3831e0f220f1c59903c51b2e20b8bbc879731ac1e58cbe8d8b4c841d245978faa064c2cb43fd87fa01bc3f391b088270fdc22d84130a611afe01c86bd8b3649c235bc5470a8a3022354c3fb09a51a9e2ba884c8d33020403e881d157907d65a986e103e91a5698b827706dd1a2e0bf8343039119fe8b182428ceb082ca24455b8422019c121807d0102156c076438d96f605f41c640eb8dee03aa336c06722fe23d232cc8e7026a05540e842f7829208440e882f7212519362ff80fa8c872ed45ca4631954631a2316cb6b12d1188e06c873f021d122618885dc832306440164029891200a4738800c8923124400682af005d124615888f2891300a4248800d091239ba2bac5750812105475b45759b4a101c6d14289851215d230fc28916610486144812084ab0a2412a455f8512157a2a6c2890a99186e1448b3a8bff0a2455344fb851213ea171c28905c517f614487a088470a242114249851209220e7c289039d179614489608bbb0a243ce4125851204922e8c28910b903f614480fc84830a24120431d85120c722dfc289104116f61448a3883730a240dc428385120a0a2d7c28916e1161614489b089870a24261456585121afa2adc289164d028614480a083db0a240f64553851217f22a7c28917cd) (ReplayFast.packedGroup 6 0xa662c1829884bb239c12e8081062e0caa1c3c02f241600321bac07b12ca295c2268a43117e11c41c9436d9932111a1b0c991132d0d6e0e68566868f16842ce8fd2822f0a443a18349236e44640e68b4d022e09f212ac103018d06960eb849b002502de05b8abd042206942fc8254865f143c28983cc831717140c54329992e075a192cbb910e6395c24e8fae800b18a4002431582820d6a187c03f006e3742126c62f090612b423440df81be00ac126901c861b102c41841b983724a62180d245049b027c1014101849a1a9202dc60b0c124e92007c019001e0404081938300b50b36546807b12d10b2e9b49376814b029443b90ce8593019c23a42bb88724ada159c3d50d3d0a8617a9372852b0a5489a429385d20092146cc4921c6303212ec07d010226da054c0a90059094630a865f13c1075e5058d7103ae0efc79441d7941635c40338f3b03ae0ef4148828b244a42d40cb41d7807e0e3c2318f4b1e7618641288db703ae194476541d78c5218ac30c803f0b36239c42a85fb0fa6174c2ea883f1e6a17c487c86c70b92127c0eb83111dd10946314862b0c32282c6b8803f1e96166c1c784631e760ef486287d3107e411476580d3218a1f4c41f861911ce40ec2fd83b10ba63cd42e2933b224a230c31f8bf88367069c0d98202844f08347c64223866a0c5420740098012267a0a5c2bb057a00320a0c2b90b1d048627e8925156902ce12e897b0165023e024808e82373dcc3668f70820b1d048138942816725944c482f112fd02be6cb8e4f082a39aa04ac65901d9015e8228895100d004e0098e3080730efc01240139416352c00983bf1c55004e71c80250072101c30c806705160a4445287cf0fb640640098d93077a38b491280571c5e4be42178e01155609bc70740578b761074111810c8027101c01c88a50f9e1f6c30c80670516099414881410026383c70083bd1c5a034c97c81971c5e232c1114013807e239c1c7805d066216e48c392a304ca383c05780131c5e325434e828c807338e402b8e0f0072364c203803f012a352c28a94130ba6091c08d8e00812b00e46c980571c1e00fc2038095044e010408192190bf6174c0594057807e38e42038650807300e45058d4a807338e42cd84090072028c1c781051c0221542fd87cf0ade17542eb87db1c5e383c1de8e351c5a015c1d387cd085a10cc71941059c7201748c392a304ca050470740b3a2a62d1c99d408d842a1a2a009c00d0b42124400986010be604143dc8e2e80270034715803f09220a4c1c887d90fa61dcc41f88d50d9a38dc2208d93011a004c717408d883a2a52009c00d1c56004c70785d7007e16842488229133e023408285e7072218643e787d3202a20fc4aa825111aa0c2413286c70d9a0a1c14583531c6e08541ba80b30241041632b860109be23a2009c99f09220c4499d8095183616240d882a518ca152c009814b020a19f20f3c1e70a790a6611e848716d2167a146c69709d60012130c1891781096e7e786cf1fa102e61228eb4816706b405c80b30e9e041211dc6fb04d508d610d830510bd072e068867481c7010c0819315270602441d44017802e0874874401781c608ec02e815f02aa019c47380170469038e02e804302be055410d88e70476038c00b86991136264c0488343039508ee0af815500ba0a6412d86830475096e02e804302be086c473825b04ea12aa12dc043004204da11cc9b50b0108d60e08474843b086c0a39326842f140c43741f1959a4f3454641eb91ce261a0f4d373150d030e02380c283cf453c29c41e391ce07dc58a41e19b1a1b346c541b993c616f420741b5856e0c020c9c0952431061631e91cb0cba1b7431e822906ba1a5c1c182ca81cf18f40c283490dba1b841a392ed054a0a84010801b0296064c0d580e70bba3072073c27901ce2a4a0d8c27104b5064e0c2834725da18f437182a50026006c1148216830b18f40c282a502f64bb41088b7b051a0722073c60901cd06160bf91b9030a15e4108915312962f420c2c111244105de0c2828a8223196c32e8177032604420ccc8e70c0904460bb86dd0e7a04420c9c93f030b099422c861282ef020c350817708c205dc35080a50cb6197439e818500ce04d40c986db066a184c53b419384222e14052873d0dd6153425881cb0d6a098411c8286830b1a84052865d0e261c6c33b91b7036a06a4099813504aa2a940b1858482ef1a840528177036206945c2802500b60afc14341778b9e07fa0b1c15702aa0092092ca15152a2a7c54083291535048e0ab8518822f0db42f4400180022d0a08ac6e10dba0cd2088c35d021d038e09a81d080df0cbc1098a6714260bac507406382c6051c02081b8808b051c0e840279656256c327810b1ce900561b884388013049438340058b4a0fd42ca400185660004002849b0011001600285308023086c92340058002004408b85450a8249942d4804908b6125c2688813202e3f8c80c83ef078a134c1c340018a7e00140088001002a079c0d88027043a14c40088097022e49948ab845b061e16341314027802207ac0f480670c39005600280010022239c00a8027034a11f440e4027800a009c298819908b5009e0f18010802b004408b8091012e024c4a583b51fea46ec0139265046a330c00a8c7c804f150c2a2854109de158c5cf40018002)))) (q (q (q (ReplayFast.packedGroup 6 0x5ec546820303360be4569419b84260bac537417b82f608d4569417b826205ec285890f099e1954415880b094e1174876417b8cd61a1433c8a6f15a6243c267882b10ae0bbc08bc6550d1d000655b8001022e14cc54e80db025b019c4b9887b170a2b4c17482ff0c820faa08bc0010bda01fc03380db170a0d243a182ff033606ec08b817b14661acc941400195aa00042848ab680032adc56a812d005a1cb410a8ad3121e133c41588271052215c41b86d50db21be437d86ff0001085656a812d0aa20524033823507be2a34103819722c104b60338973041a04b41748203151a0c1417f8ad314de4e2455b42098a1213e456a9175158d080e97a82031582132455b4203a5ea080c56984cf156d080e2a8867900ce47cc0cb886683b70cac546406395aa154429e820d09ee1cb4074855108aa1574414883700c62b4c21c8083065a29ec357877a80c7083407484cf00fe08542a8845517ae155c5378a7b05fe018c47f40a981522a720e7c27703b60154390834b05220c6c31581cf063a0c1a0edc2cf050a1a5488140cb80aa0b040ed862901960e0c1b782d7060d032e0ed862b0c521c4c10180cb1db1080e2d283f50d42045433040cb8c5216e40ea85f51be20d1c7e982030366032c41e9015100e09948209182840718a40e793172531076e0fa8ed9051e080c13b81db0e1206e494c801b2555080e0fa828f0d2a4a640edc1f51be20d1c1328fd3100e40543c9925d107a1e943eb815f1b1a091c75c85f50b72075413b80cb06de328c35f8f9c819706cc1b888e70e261c24065815d1191032e36380cb08de169c2ec400d89220ae400641c991d60cbc02741bb80fe47420cdc215030201fc0e440f789ee287c0dd80f703362854293857703b6028c50f819b142a115c2d98a2107a60b841dc907e83b7289450c8a1f03362854016820900ce255c22b85b314420f4c17083ad143613241e3882b1052202c84b8339142206863fc845d0ea1066e22984510a92255a07bca1f09ee03dc0b8ca13025f01bc43340f7837600b450f820909ee019c4ab812f0a4e285416a8a19026205c407b81db019e066c5068737050228820b8c7770ef2425c41681a1121e0cb421c8a22825f019c4ab81bb09aa00b450f8209115213dc512872d121a209c414882d213a1fc484b88370ef20d043c2812f03ba285450c86d50cae04c486b86fb0d5608cc9c981db02e2029c07c8203141a08a48b98a16845310d43fa83cf00a647aa101c84f0eb609aa0eec72d080248720ddc577143e13dc0dd8a21218e20cc3e581dd142601bc47841dd89ee287c0168a1d02ea14e450c81bb1442115c86381dd065a20ac42b84391446133c43f82e905fe195450786712011077639b813104cd06ee50c8537143e13dc0dd8a1303ba458489384cf0b9e0dd20eec32b142506ee29c873f143200b450e8175143e082445384f7026206ec2d986090b9e21dc5118335229219ac1968fe10c962d9a0ddc02d0a72286450e8a1f09ee06ec0168a19026205d4104828103ba47fc8a487831446206411a813b1435077610d832d15fe10e435c85e10712474c90f8bd11ed906ee098817504121bc437c86b10aba099c508882b065a178442b864b071210e40d18a23099e1a3a0d4c2a90cce18f4782419f87724a0a09ac06702ba055c2c9413383f2070c372412d80fe08440a48166824719b45454121823a0b4c114411b82363dd2075cbdf12b103260dd855a80eb36447ef80751d7901fe099813502c6032403f892f04d20a1c1a182c880ff04cc0b180c9024604d41088121040609a4075834d047204b40de81c1086219b40c781a9046e198c16581dd1d9a3d4474b8f4f1b7a231403f8509033d08de0998163026a0844090820304d2019c2bf41a98266058c0648123026a0844090820304d203ac1a68239025a019c14581a78b9e068a096d20f1f31048e0b18211026604d4090820304d203241d34121819204d410888e7034e226c09082c906f61c2c09182371f31048e07581a7024210e433180c924163b7a090c181034e06a407580c90cda29fc03781211e3903ae0648163026604d41088067170a0a1c14882690c16080c2c281a70dda044431140c981920dc4075830502c6048c2c2812d0895048e064837106f203ac1828133026a239c13481230bd904b688c862282472d6407ed1d300e60012075c0c906f20bfc182837102be058c0998135025a084433180eb03e609a424380fd0c060b2c5ab8387055a22e207ec1f304f6278c1cb40eb81920c1433182ff06e2058c336821106ae1eac2c2818124160eaa064c133026a019c4738287052209a4091860b01d6032414140eb826604d4143826901fa058c0758111089503ae0b18211026604d414382690f56084c90583570302161407e80670522182c33680eb0757048446842838156140211cc1a7037a0704108846d04720a0a1d3c2c9050d0e9633182cb02423e0a19dc5890d0e13aa195c33b00590a362bd832a83ef120414641eb8c1207aa0d8c59d2089040e38481f681ab040c06a4099813206c200ec01b0039016e03d805a83db18fc0f643a391ce12f2114c2290b5d0e661bf88d6872f174410143938b4a108a15fc8e7057d0b8e31f82e281fb057407e438b80b2080a155ca59001b003401782ab09210cae2c4863d183d0c5e1b8814111f1) (ReplayFast.packedGroup 6 0x2d9c8bf83c9033e01d205cc03d06e21d3417f8305043618a408783990e0d01d6165817900e9029601e837100fe029487381c4814b01fc01e821b11ce02fc0b2403d85020dc403388e702be056403e8081007a0744136855b01da0d7c0158059083a016c1de843a807b019c10d830506e20a048bf815f02b2020406e803d014a13fc215842520fe1dfc27483db07150296331853d039208c4a3b8b2b06b20b2c6fe403d82b2057c1b882ff060a0294033821b0e9a0a048bf807d0102239c43b80b90dce474c01e84d7005a045c4318a5b1546133c09882d114f10296033808100fa05648bf828106e21d3417f83050436239c06a80a50a4e21dc37391d3007a135c5388acf005a2ae44ba8ac914fa08343d840d5860a45fc1b8874d11ce03f446340b990ee0a2437340ad8e9207f2041c8e7031501a655f8bdf0d0d013e0ca8069027e013c1df8067018e02241ff85bb051605ac15f82b71cc101a60278067077e37a41de8069004202b42b98082815b019c1df804f1bd210341de80690042139c1458b45112e0dbc046406980d202b2041cc9907d101a61df804f081a37a42c4933d0116239c03480831b7602e412286a721d21ba429e40b9877e013c07b840c815b0efc0278de911ce02b447085050bc6177c6dd835d05721762056c04f077e04fc2b9840d1bd24cf4473808100d218d46dd83a9056e02ba034c0810c6a187a02ecdad070a3c22027c067017205341de8067009e01a4056805d244a1c02056cc950b6a16949e191350ae6019c473814705ca30640af81f52256039c1c9802d01aa1ef202ec14d0b4a019c47383bd00d215cc4c2864b00da044408a813900ba057c0fa80ac827326741b0815105ea1cc4338868d10b620e431b8b83041a04e20a8cb550efa2cda02ec05d03ad04e659782a1166d045651d8a3d12ba1df451a411182ea25f2034c04f077a019c0368b3f146e2d044c7877d165a48948c38a5f0e0a406c577404f82a205341de88e7077e036435084ed0d2e0cf408888e5051a18ec041853d009e01a445a82ed15e1044619e81110cb600b4098811500263c948878138822b091415482b502fa061408a83311d0d05f61628dca82a305342d2806701b21a8434b81d702a228ec51e895d044e06a415a85f7022a3dba0bacaf515e61df4576414d877a019c0ba817d029a4894147837102be131a0a6c15f077a0efc94c814d17d62cb20bec175077a0efc033806d02be4a640a68beb167e2d043be898e82eb020403e817500422b940bdc07f126d05d618a8b2115c9054602e813f80ce02e61de836c80bb017404083bf1f2e239c05c92a30b7243a48c38ed503aa01141328255114a37ac3e79015100e3f2a02ec05d017104ee18b8daa822f045c227413780fe0daa096d08f0f91045e14f805b0b7d044e4dc8076821b1a4489c886c81bb186c90c40c180fe090a054c07f23e9029e127848c811b009403e8081042643a42e78ca1288602345fd894304fa30740108b210002043418a408d8b9e020c2e685c7004a084c87488e7011a008406e825900464fc4280889f0c72086c21c825d06a502362e780830b8e009403e808111ce00ac04688e1113e0a741a982ba811b183c2a9408380fe07fa031c07f02b605540218067080a030202fc11d00fe04da000c17b00c62adc033897300022b042a8820d099211540538ad5273a209c4148833103220dc3e5805f005a020c53d81510d5e1ce45638a8d0a520234196877a8107017c0168ab700ce25cc1068001158213240538ad5273a209c40c882b1022018c2a8819708aa020c569866f01522b1c294916e80bf2adc0338973041a000456084c9014e2b549ce882b1016018c2a8819708aa017c56383d30226068453d41138e5a083419b40a780ce018c2a8819708aa0004053802d00be2b1c29383d323f62f14953863b11d9017e55b850b00ce018c2a8819712e61134229800115821324106817502262b4c1098a6f027e0df402f880d104e44da089c17500022b0422f850b0992243c33781d3096a20ac41383a11022427440c9225096e136c09d8a6303be214411d40a780ce018c2a8819708aa00045608ab70992084410491750bda14cc56380e508be106c7ea406380ce0a440008ac1156e029c016866d159a13240318343069229ec2ab8ad480c700045608ab7014e00b43368acd0992019c4b9843915a619bc3ff882b104e204440c8063153a02342948ac7015214cc56a40a988be132428481d8811b10e4569866d159a01fc55b8001158202340dd8a7b0302074c563406380022b0421c8ad30cde019c4b9866d159a083403f8ab707de04b456a8063256244740dd81cd05d244440be9366814f2adc033897300022b040c780a7153a02a40cd8acd0226045c56a80630bb6077418c8ac7065a237453d419b80ce25cc0538a9d031e08648ea90b515aa063c546820711be2baa053c0a715aa472408bc06712e6081455b800115822b3428584c90ab220ac4148857212e044c10d93cb14f60e241a2910b058e19cc174811715a5044e0008ac1159a13240c781db03e1029e1f78113159a243441488371056202c396800115822adc264851700ce25cc09886570daa08cc9c984a90d56029c2fd4113956e000456090b5151a2bac3e487bf2276044c5634001800205ee3368acc80032adc000802d0a16)) (q (ReplayFast.packedGroup 6 0x21e050873f0b8a239c00285cb0dca2d9c27b86c702da0c3c00182810c32021c1f791c9072a1f4c41f85f11f963f4c15c849918d1021e27b832d015645fc04340ab800601ec03085ab0bb20b0424c80af03820d62050d17f000600142e7860b0502028401282e902d202ac55a8abb150a31a44858963152902ae00180ab01cd05a603082cb023b18647e98d8d10f23b62050c00502da0c3c0018281023a0e543e9883f0b9e18640508fcb1f9a17c415c827e814300140b6830f00060ef408e83950fa620fc3e79015244a18ac2e585c50b9e182c132861900c205a47e9880707623b647dd80a102f105a62e782ca823b000c03084150bb20b0405782b902be3cfa076ca1f05ba1992030c061000a37c2030c0610c960ae415e8b0f01da36d46e1811d05a605ba0a6c1af06a101860028b0f000a01840a6838f078237c40af82b91b6905360a683bd004905361de81bf00c235242d1839b1b4617048538c9501d901860308d97000a0b046f84061800a37c403082bd1b85051e60e82f682070cb453f8103064d03fe82090e681fb03f407f410790de12cc0a340ff820e062407f8d74820f2ba407fc535028d03f6117824701fa03fc43785b1077a12ca07fcd851a9e24d207ec14d065203f403392f30312184207ec03f0312091c30c86290c5621bc19280fd07f2101c86287d3107e06c413084790c2221bc01384450bca058430f82170972139207ec1890c4d03ae1228d5e819b035c0bf8a7e81970ccc568408799562a6a014c477005101a6001803b00c21bb402594770d86472407b4053800600ec030805300d200141dc8f650d9e3eda034c3b91f69014e03483bf1b16014c0028fd280a7014c2d0871e80d301a400283bf008d01a6029859d0e3d0196368825a80c3000c01d808700d2019403081b3208101a60348039026a4aac7e682b11e0901a606580cd0d12089402585a7077251dc9418985240e162488d83d900aa01a2066c5a701961a2489a917f0c0d032e065807f2082288c1818fe481970efc511800517f622f412f4087800600e4043869b013f239c04f408780ce03f42d388e7013e03ac07f807f020d00ee001803b0072169c04380fd0196033404f869b01d601fc03380ff020f027c1b8836f0d8222641a740ff826a1c54314864902ed03ae34d86a3023a019c0b78223051609e41ab83030625027e1b881350b4e012c98f806700fe027c08e82d3258e05bc9e18364813f0dc40ab807f02ba012c48189410e261c6c04f8355225e0e7c120844501d5032e01c85f50b72012c0ea81b302ba0f0a060c1d50785021e01d8003007204d4025807f0f4623ba023cd8b01fe35ea01dc003077e05a40018047000a00ec028808705823ae205fc37f062202fc2444087848e021a01dc5a700760a041b88439226900ee01d80da810f0b046c6403b901e18ac2dc85a7000a00ec0fc817d0182041c54c403b877209bc13b862b00f6001401d82650302032c6a88e131cb639ac6cb838100a6021c08481b8830301ec40782750356073a0bec26508b2439c0c3405d80ba3c240d88ec082eb0014038416f8c5218ac11140519aa2091c703404780a2011c01240bd90123c62042cc2d1e7d01c66c6824b1e8101461df8002808f03242f6403181c20a1a003c0d50049000e0028f9d05723c940028f9d00063b4c1608c67013a393a001cf9b0006360c0be815f1e4a0ae40b7400382fa011c2eb859d0062000c6e880511e4a092c11687930f3240543b38253000e021405e8f5700e24c5205ec051056a3c92028c17d000603546e84003806205f4023859d24a240543c98003045a3aac12580050b723c947ce8c67057a04741678f57017a08f41b88694808f05d40288dd102fa011c02f417d800a3e741608e4e82eb3bec0ba82af1c9d05d60288dd106163d5c0de830906960c2c7ab837105523c92028c05102df00147ce4051861216741608e4f05623bec08e816f05a60a949058645059e3aac0af8d83134e0144161826507060a2c074906282df0ae47924087810e05bc403416b814605ac215840d154105ae56882e909ee219c5488371007a0004863882b10ae2aec174843905fe2b5c53984cf113905960eb8013090a12747a3415191ce03940f28ca0829b2d2c0738f9d093a393a0a3c5b1031227ca0a1c1cd032104060b580971b75036631493c2811b2bdc1788b12800b001409a85c70b9e1a7434b8067051602341398100800b001406c41358d4204d406c413f8e661a3489c855c813f2a942fe833f013e0b9a09cc20b041e25c209ac6a1000b171447391d3000904c62f1862b07060b6c19d4115a0823f92088d13d2392031a087c07f071903f603f83c881db2ecc6f840e783122d2a06ac07f0269032601e8286800b18ac00240bf881e4c1c01092170a0102e63d48286812b01f40408094814b07846c44075828604aa01ec3710e9a0bfc182806700ea00f40638bed00fe02e201ec2ff007a01fc03a917f06e21d3418285c50b9618a408781f90a0e30a40e488d0807b01d41b880c900ea00f48bf83710e9a0c1410d8629021e30a49238179046101d61b8874d05fe0c140528075026a019c3a080b98c52043c4f1870680eb029401e917f05020dc43a682ff060a239c05c9041220617142e58629021e2d9c03a83c10856109483f83b70efe2c341ec84c280eb) (ReplayFast.packedGroup 6 0x45040d18dbb062e12ec42a87d3107e17c47a882b11dd5016601e821b043a045c0064055a082160411f405380b2014c064802480a70164029807b00aa1cfc0638527083e1074296874109ee182c002843d0dde0a0403d802505d20354437863080b3172c2e2805300f601544738877018e10743a092cf0e7e01040c9921901ba2dcc4a480910752162402c860b063e250a02cc8e70e7e460c43580050c520a1c2f082a70019014e02a81c3000a2d9a023c03d060d00de023804507de00dc007804507de01fc8bf83bb183a41e407740478b9e084403f91d70345011602381a7010201f403f88e7183a0112023c053042201fc8bf807b11ce01f404080471136003c60e869903ae02dc2e7894b012a110c010832d21b613dc299852903d611ec23b822102ca2e5c5c58b950f3e1ab43298343110e048a029d17f00f6014c02080c50b7602443d380ef001d014e8bf805305022a6c54090770f9220bc8bf8a9b00f625ac106821100fe239c03e8081008e071c54b84f70946173c54f4053842201fc8bf807b11ce01b452e8a9b12d6033c106805301de47342e78081008e071c26c8a9f152e13dc196893f099a4eb4550405380f625ac10680f911061de4540882d01c20d2455091a309ee04da028c3ef006d011e03f807d028d00fe2d6808d05ea0bf4573403780f604049b38dba806717f402c84ae80631cfc476400f800a00cc5368037014600c400784f700e201ec1748867007a25a2018c00f09ee00c4038820d234620b43bc803300a646fc07a806d007e0ba401e800f09ee01c443382871506173c3d481e9151d00fe05e81750d9e0212018c033001e13dc01f80710062028c023812f1521011e03d8977050210e453289bb0ea500c603d800f09ee00fc4bb803300e21544029803b071e0184043816b006100ce029803b00660dc4057403780a600dc01d4033801e13dc038832d22c200fc03d8619050e2a4416680870e5a028c47d86c90dde0344541400f800a239c028803300da003c31585cf0ac22b5c0128ad105d200f455d84cf0d2500ce007800500660ba402e86ed007a014c01d8037014601ec4bb80f50ef21f1c1438a91041641dc1b38ad12886011a02ec03305d2014c01d80370146003c03d832d06e201544bb8a9101ea082c2c54055800a239c028403380a600ec01b838f000a00cc0028a6c80672b9403d9315191e3292007c05300760e3c002807b0d8e019403780690066029405083bd0146003c02a821b15ca058c2c340558e5a001430c8287244a0174288802d00fe2b92007c5cb0b8a173c03d80412706003c1de88e7175202241b8861b0c3e4894210802b04e22b2c14d931e806701a4002806f00a600ec30c803301520a1c043808f01aa02ac2868509019601547e940cb8d8e1b342f38ed925964a62055cfd1058239a2047c06d011d02a603685c2811f05d404286cd04963cf2037c065023501a6038800500a600ec31586c70ac2098c55a807f0215014e31580ab00a6158450f4053800a02a402980ab00de023c065405380d2014a065c35b06e22b92047c06f0152000c1df8005004a170c06a84c680df02a4001807b12ae0a1c50980870e76028c04786ef00de072c50b40ab89ee01c40b880a9000600f401c40a9815200f405780e08153173c3148287010e01ec4ab8a130146288c39a806f0cea034450b87fd071e02a400280e7143100fe002803f050e00f401c8b67015e000a01fc5cf000a239c01f805190ee416201fc087000a01ec01f83ef26f22d9a01fc03f050201c42a880510a660492028c0050d8e186407b803b114a1f4c41f85f11fa60ae479f403f810e0a0431480050e7e1b1c038807b11ce186417484dd10ce284c1668a8f0b8a172c43b8b670076083409986e5070603549bc80dd259e19ac455803f00a20fbc09f8dcf094a207a038c0ab00e201ec1438087000a0444051873f00f6239c5458a1f12e204e42e785c50b962d9c5678133065a0bf49fb812d005902ae038803d216a287c01d8005015e2d9a038c071007a01c400290b5143e2b4401d80ab1e7e3d043678f19015f00dc002807b15ca13ec01240aba16a287c2e782fb159d01c61438071015645fc490407180e202ae8bf8a8a80e3021c051807b015e19b44b88ad102721cbc1b380ab0f9201b4847802d0b9e01fc33f404782a60cb4002807b0cda2b44038814f008d02be315908b065a18ac002808711ce2b442b580cb00ca06b40c340ab951625c437e836880e32a2c4b88885155101768b082cd01e62a0a029c053144901561608e6a806f02840438061006e00147e98201023a02ac0384037815e192c2d18061006e0284043861901da0e54a0982bd0fa60ac441f80f122060b3c778805500b903c66e79045015603c2076c0af0b460e3c05090811bde03b41cd857481db10341f78087022612fc1f28382815f0094050c3bf000a028407685d90582057c05740ed877e000c002816d061e0e543e9883f0142021c30c80ed1fa641140558ed881db0efc001800502da0c3c1ca87d3107e028404382c10156057c30c8e6b208a384a055cba9098e027447740a1877e0c3c00180050c32028479f8f411b760af42fd8ae51e32175c18a86290c563b24188856481430ae41df8003010e461c00285d9187a3ae2043d17f010e00e417485cf071e00ec511828101d9))) (q (q (ReplayFast.packedGroup 6 0x1dc03a40198b1200342e785c50b960064043862b0c5202a40234021810e13c420c80bc8033007c0038019084e13dc020917f001a004e01e82e90b9e003c00e801280331624006801f026a17142e5801d07da0064010873f00c2033c20c892b0c52028a010c00d003a2ce41f6809b06ae008401e801f026a0ba48bf85cb0082001c29c862508560ee407d80c70051003601c8045003e001c21584250b9e17142e5862b0c5200941de807d010200341bf87b901064494941813107ba039c5908c1c801b007c012808100fa0ef40028045000e10ac27b842522fe173c020800d02b6055407680c105be4a0c01f84cb05450036002800c808b007c003842b084a45fc2e285cb00821d3402c828101121e1c29c8629010a13a41bf8bf506a500fe8bf85cf001e007417980b3089a00fa020c01f008200f402a404187de011401240318062007a011c13d050e008c035401f803a007a01bc0a500cd00ce5df804a8057253c495401f801e45fc077401b834a000a003c5cf003e006c002899f00c6001a00fc01b00a6001c00f85c50b9600dc02086290c564b6c323809300c60d5410e81e306a5006e003861b007a015496d400780ba45fc0268049006617142e5801d00a60f0400390e72312006c295802b0842040404b934b25aa3272015c41d0055006e019917f009a007402980510a72138c034892b0036042c8844069809a014c8bf803300a214e42718069078101460248033078201342e285cb003a108404b809d00a201a625c838280a302ac495404980a20092019c02500aa1884012805526c245fc02485c50b96014c20f80330c4a024407f8094806700942e7805522fe00cc1dc80472412007400782e900a601a42b58c55016e1c8c1108655021901a620f80250b9e45fc02a83b9008e482400e800f05d2014c034807b044202e405a80b1172d02e6012813500a60d547c140b58ca6195c075406986aa3dea028c0550c41004e0198105005a03cc0648ccf0f9220bc436819d1589000e01c80250006004c06d90b50169004e79680691d8e175c00288bb1e5e186402886290c5617bc41e90150582004c0318db31bce0c242b284ba816b17b40a7808c80d3001405a806300d2004a05ac00302e63a3479680051b6619b40eb83bd1e42034c0f780ef011a3c8c4a3842b12be173c2e5878709ee034429d82810545029e40387a5202a1f5c41e83910cae2352052c09b0c3d028600780da80e315e4038408f80fe030a044c03d01c1021604383a280f316cc2bb40718b1203da037c66d0191015609a866d00fe01341de83bf004e036c00e81070191013603f84490cfd00ce047861500e203d2015c0bd0a71009e0028ae5098e003c1f8401f803e45fc2e585c50b9e00e4012808100fa0ef401b80792506481c90480c70e36001414380f104b2019c044812702520d541558b0d0206050c50083f2803f05242e5801d0502038410d909502ce00cc03e83bd2506481c07680a4803b015400e801f029202e437a803d1839007602a8609003a014c02c873f00c20e0c1438005225e10dc49c86ef01ca0ef41dc802521ce01bc455804d111e32841f084e1017e0214095802a803f029c050917f00aa173c01282e9007a04d48c490790f4e0ee433f81e7061a009c00f83d30221028602a80a1077a307483c40a181020154304801d007a05840ac80df050e039430f852f0142296a053c5cf05b101de315837e80ab18ac304807700aa010c012807f014d015630480050b96171403b807f014e00941de805f01a6489406e8183050e01541a940a7828a0dc45d480f9194101de304801d02c6029c01280e100860ef40ad828700ee0542053c07f016a422c304800516ce003c0ae803d050e02e449c80e507720d5c08c80cd0a9e41fc05d80a7152901be304811307f20dfc00e811706e22ea449c86ef07720ef41eb804d03d601bc873812a822f1824089837f0e0d044e2e5808301ee0f540fd41118c4a0a8a085c63f070503062dc80c081632ca45db80b1174d01c6105807080cf239c544403380ce00ca082c0671559040e47381028203239c0db40bf80ce02fa056c8e7015903ee033863081f3019c0e7406b91ce01aa07bc8e70565037e47380de81eb019c12840f380ce18b202bc06700ad03c6033810481db239c32640c380ce030a075c0670c8503a603382d481cf019c28040dd91ce1552068c8e70491033e47386e48197239c27a40c980ce2a8a063c8e71309031603388ae8167019c05940bd91ce22ca05bc0670c2d02be4738c368157019c96740a991ce0d8a052c8e7157d028e47386808143239c584409d91ce2b2a04ac8e71495024647384f2811f019c32f408d80ce065a044c8e701f5021e47386ba810b239c3a5402b91ce00aa03dc06708f501c6033895280df1d2c5d7828680d30b047974065800a50c40758d7680970a4c6b581351b020194535804b1af235ec6bf8407052635ac09a8d810582002c6a285a300d21f3c3ec87d3202a1dcc41f809d1ac21644074805680d3012c6bc8d7b11fa3512032c2931ad604d46c082c101aa002a025c0051b02012c160800a8097012c03f87a314d50186473887680bb00f40124059800a015614085e10e7e00f4070821b170a016414c80551609016601e80e10b9e003c31485e100a61cfc3638619004a0efc2be80590aca) (ReplayFast.packedGroup 5 0x7400d80010296002c16088b8803b00040c682bd00c9003e00780248013005c0148005000e000c004801b807a19a200bc297000f007c001c0250003005400280030002001c0af800982960f9c5008a508007007c000c06d0036001c0018009008601f40aa815b0032007401090b5002e288c177800102a2450451480c5005628aa010c04300bd0026001801b003a08740d140078026001c00d8009000a06d2004c0070036020402f80050281001e10d802102be0bfc1b8830506f2002401c803b0016001c00283bd004e0b041f790b50e0e184451384b325063d9c01a8ea700462cd201dc15f000a052a01cc15f05d2008400280fc8013057c198924f222e09d403980088043004c1dd838f216a008401d4003804a00142e68015077a001c01c8003004e041c03740038006010c03e815b02aa00fc21280e3080a2c8476f403f808617fc5908140807301c491280ad050d00d601a807a802b005433683b90043008400c4015807200fc00a80a0807f00e409a85a7077e0364009837106ee0de417f839911dd00869128020807b0bfc009403781aa018c012403184e2006200dc0250007006c001801300320ef401390b5244a0322001c00502f60424021805f0062000c0eb80371e8e00bc0fb83bd1e6100de00d8003181a1f3c40081d705623b9c12683bd1dc5006e001838f03ae006c002853b0063047c0bd402b88ae1df2003c007009d000600380008053001c0454023800e2412010c0070119007e00383f0803b001c95b4019800e17b2009c00701b5003e0038294801b0ab40174007803e001c00983bf085613dc006815f007a04d4174917f001e007407d80fd00f1004e0068041004245fc00c8625002500660068023003e00a4389862b0b960064041803d026a171402080cf16ce10644a48ba904ae0d2a011c029004200641e08ba5001a007c00380190106251c0118029007a173c8c484c101cd008e01480210032003401e8041003a446c0119041005500a601080190106007c006917f0082001c2af8373043d008e00c800d026a008488d803d22fe173c02084c1013e2d9c29c80d70749008600c8083001a173c2e285cb003e001c04383d9070610941ce83b9077e00840ab80230982032a011c5c5001a172c00c81990c560084090801f010a051421f815d000e020c1ec84250772109c043838309ca02641714021803e001c00c808307b210941df83b9073a172c2e2808707060214213800d026a00c43158199007a4624873802103da0a1c09a8257029a008c09487068033003400f801d000e162400c815f077e01f40ac808102c2109405783010c3e00dc1f6847300b6)) (q (ReplayFast.packedGroup 3 0x14000800b026a0022005c01306e2003403f82ff0229001e09a800b001e023c03f8005000e004c074813a801f04d4002801f0e0d002e000802500260dc40058037001b001409a87068017000400a8d470016004c1b8801904ca0fbc002822b026a001c4c580331b560e5412387cf0fa60c8480a883f04de00341588ed100ae3e12006c005005e3bdc0538ebe8017004c1b883ef000a0c1400581352826262a005c013216a288c0028001073a043c0058b0314b600440bc400b800a07cc018832314222bfc50f8a19272a00b2004c0070066091c1904007800a0af40064005802a000400b800f0012005c0148005000e) (ReplayFast.packedGroup 0 0xc003801306e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27676 : (runProg 6 (evenMask 217) (s27676,get4 s27676 0) p27676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h76 h82 h84 h86 h88 h100 h104 h106 h108 h116 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s27676 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z5178,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1933,Z6087,Z1933,Z1933⟩,⟨(R u63 Z2824 63),Z7056,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4023 u106 106),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u88 Z1217 88),(R (R Z5364 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2138,Z6416,Z2138,Z2138⟩,⟨(R u127 Z3061 127),(R Z7300 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z390,Z4510,Z390,Z390⟩,⟨Z1427,Z5643,Z1427,Z1427⟩,⟨Z2354,Z6628,Z2354,Z2354⟩,⟨(R u63 Z3241 63),(R Z7607 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4851,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5838 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6838,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3425,(R Z7728 u118 118),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3743,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z793 79),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6130,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7100 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z239 65),Z4174,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1283 u90 90),(R (R Z5389 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2154,Z6480,Z2154,Z2154⟩,⟨(R u116 Z3112 116),(R Z7348 u108 108),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4616,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1492,Z5738,Z1492,Z1492⟩,⟨Z2376,(R Z6668 u118 118),Z2376,Z2376⟩,⟨(R u127 Z3260 127),Z7643,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z696,Z4881,Z696,Z696⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6922,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3517,(R Z7757 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3814,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z5289 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2028 u104 104),Z6165,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),Z7120,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4252 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R Z5405 u22 22) u86 86),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R Z2237 u108 108),(R Z6543 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R Z7416 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4694,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u26 Z1519 26),(R Z5799 u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6715,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7672 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z716,(R (R Z5066 u84 84) u106 106),Z716,Z716⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5958,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2636 113),Z6983,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,(R (R Z7810 u108 108) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1074 u86 86),(R (R Z5323 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2087,(R Z6287 u118 118),Z2087,Z2087⟩,⟨(R Z3013 u90 90),(R Z7145 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4298 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,(R Z5492 u106 106),Z1389,Z1389⟩,⟨Z2326,(R Z6584 u108 108),Z2326,Z2326⟩,⟨Z3216,Z7568,Z3216,Z3216⟩⟩,⟨⟨(R u76 Z608 76),(R Z4780 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5820 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6782,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3351,Z7696,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z737 15),Z5144,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1912,Z6016,Z1912,Z1912⟩,⟨(R u113 Z2739 113),(R Z7009 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3706,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),Z5189,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1937,Z6098,Z1937,Z1937⟩,⟨(R u127 Z2840 127),Z7062,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4122 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5368 u22 22) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2142,Z6428,Z2142,Z2142⟩,⟨Z3071,Z7331,Z3071,Z3071⟩⟩,⟨⟨Z406,Z4538,Z406,Z406⟩,⟨Z1447,(R Z5718 u106 106),Z1447,Z1447⟩,⟨Z2360,(R (R Z6636 u104 104) u108 108),Z2360,Z2360⟩,⟨(R u127 Z3248 127),(R (R Z7616 u104 104) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4857,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5842 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6865 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R Z7739 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5239 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1975 u118 118),Z6136,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z7107,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z262,(R (R (R Z4191 u22 22) u84 84) u86 86),Z262,Z262⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z5393 u22 22) u86 86),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2162,Z6500,Z2162,Z2162⟩,⟨(R u63 Z3125 63),Z7354,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4636,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1497,Z5749,Z1497,Z1497⟩,⟨Z2383,(R Z6675 u108 108),Z2383,Z2383⟩,⟨(R u63 Z3265 63),(R Z7647 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,(R Z4886 u106 106),Z704,Z704⟩,⟨(R Z1789 u36 36),Z5860,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2575 113),Z6959,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3536,(R Z7762 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z978,(R (R Z5294 u84 84) u106 106),Z978,Z978⟩,⟨Z2034,Z6242,Z2034,Z2034⟩,⟨Z2961,Z7124,Z2961,Z2961⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4270 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1355,(R (R Z5410 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2243,(R Z6552 u108 108),Z2243,Z2243⟩,⟨Z3182,(R Z7427 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4716,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1542,Z5804,Z1542,Z1542⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6724 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7678 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z720,(R (R Z5077 u22 22) u86 86),Z720,Z720⟩,⟨Z1892,Z5982,Z1892,Z1892⟩,⟨(R u116 Z2684 116),(R Z6990 u118 118),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3618,(R (R Z7823 u104 104) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1150 u24 24),(R (R Z5343 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2107,Z6292,Z2107,Z2107⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7154 u104 104),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z353,(R (R Z4306 u22 22) u86 86),Z353,Z353⟩,⟨Z1394,(R Z5601 u106 106),Z1394,Z1394⟩,⟨Z2330,Z6599,Z2330,Z2330⟩,⟨Z3226,(R Z7573 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4788 u22 22) u86 86),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1628 u24 24),Z5824,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2509 49),Z6817,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,Z7706,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z743 79),Z5161,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1920,Z6027,Z1920,Z1920⟩,⟨(R Z2750 u118 118),(R Z7014 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1941,Z6108,Z1941,Z1941⟩,⟨(R u127 Z2849 127),Z7071,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4142,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5372 u22 22) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2146,(R Z6444 u118 118),Z2146,Z2146⟩,⟨(R Z3095 u52 52),(R Z7338 u108 108),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u1 Z420 1),Z4592,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1478,Z5729,Z1478,Z1478⟩,⟨Z2364,(R (R Z6648 u104 104) u118 118),Z2364,Z2364⟩,⟨(R u127 Z3252 127),(R Z7623 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z688,Z4870,Z688,Z688⟩,⟨(R Z1733 u36 36),(R Z5846 u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2538 113),(R Z6877 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,(R Z7743 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3763,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z922,(R (R Z5261 u84 84) u106 106),Z922,Z922⟩,⟨Z1980,Z6147,Z1980,Z1980⟩,⟨(R u49 Z2921 49),(R Z7111 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4224 u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2197,Z6512,Z2197,Z2197⟩,⟨(R u63 Z3140 63),(R Z7360 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4658 u106 106),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1503,Z5791,Z1503,Z1503⟩,⟨Z2390,(R Z6687 u108 108),Z2390,Z2390⟩,⟨(R u63 Z3269 63),Z7659,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z708,Z4892,Z708,Z708⟩,⟨(R u100 Z1798 100),Z5864,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2619 u52 52),Z6971,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3566,(R Z7774 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5301 u84 84),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2044,Z6252,Z2044,Z2044⟩,⟨Z2977,Z7131,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4282 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,(R (R Z5414 u22 22) u86 86),Z1370,Z1370⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6563 u118 118),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3196,Z7443,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),(R Z4761 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1550 u86 86),Z5810,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2454,(R Z6741 u104 104),Z2454,Z2454⟩,⟨Z3317,(R Z7687 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5082 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,Z5996,Z1897,Z1897⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z6994 u104 104),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,⟨Z3633,(R Z7829 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3882,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1158 88),(R (R Z5350 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2122,(R Z6343 u118 118),Z2122,Z2122⟩,⟨(R u63 Z3025 63),Z7159,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4336,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1399,Z5619,Z1399,Z1399⟩,⟨Z2344,Z6608,Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R Z7581 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4795 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u88 Z1643 88),Z5830,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2515 49),(R Z6824 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3378,(R Z7714 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z747 79),Z5168,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1925,Z6052,Z1925,Z1925⟩,⟨(R Z2777 u22 22),(R Z7021 u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1955,Z6123,Z1955,Z1955⟩,⟨Z2859,Z7095,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z4158,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1261 u17 17),(R (R Z5385 u22 22) u86 86),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2150,Z6455,Z2150,Z2150⟩,⟨Z3101,Z7343,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z434 65),Z4606,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1482,(R Z5733 u106 106),Z1482,Z1482⟩,⟨Z2368,(R Z6656 u108 108),Z2368,Z2368⟩,⟨(R u127 Z3256 127),(R Z7636 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z692,(R Z4876 u106 106),Z692,Z692⟩,⟨Z1737,(R Z5850 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2546 49),(R Z6896 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,(R Z7750 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z962,(R Z5279 u84 84),Z962,Z962⟩,⟨Z2016,(R Z6152 u108 108),Z2016,Z2016⟩,⟨(R u113 Z2943 113),(R Z7116 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z284,(R Z4240 u84 84),Z284,Z284⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2229,(R Z6528 u118 118),Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R Z7382 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R Z4672 u106 106),Z512,Z512⟩,⟨Z1510,Z5795,Z1510,Z1510⟩,⟨(R Z2397 u106 106),Z6699,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3273 63),(R Z7667 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z712,Z4898,Z712,Z712⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5938,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6978,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3591,(R (R Z7801 u104 104) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1065,(R Z5312 u84 84),Z1065,Z1065⟩,⟨(R Z2051 u36 36),Z6272,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2986,Z7136,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4290 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1381,(R Z5457 u106 106),Z1381,Z1381⟩,⟨Z2316,Z6568,Z2316,Z2316⟩,⟨Z3203,(R Z7473 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u76 Z599 76),(R Z4771 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5814,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2476,(R Z6772 u104 104),Z2476,Z2476⟩,⟨Z3324,Z7691,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5086 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1905,Z6008,Z1905,Z1905⟩,⟨(R u49 Z2712 49),(R Z6999 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3641,Z7839,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z3986 u22 22) u86 86),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1165 88),(R (R Z5359 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2133 u106 106),Z6408,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3050 127),(R Z7166 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4456,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1407 26),(R Z5634 u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2349,Z6616,Z2349,Z2349⟩,⟨(R u63 Z3237 63),Z7587,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4806 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1650 88),Z5834,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2526 113),Z6829,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,Z7722,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),(R Z5174 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1929,(R Z6075 u104 104),Z1929,Z1929⟩,⟨(R u63 Z2808 63),(R (R Z7029 u108 108) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3699,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z5179,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1934,Z6088,Z1934,Z1934⟩,⟨(R u63 Z2826 63),Z7057,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4024 u106 106),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 Z1218 88),(R (R Z5365 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2139,Z6420,Z2139,Z2139⟩,⟨(R u127 Z3062 127),Z7320,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4518,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u76 Z1430 76),Z5650,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2355,(R Z6631 u104 104),Z2355,Z2355⟩,⟨(R u63 Z3242 63),Z7611,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4852 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5839 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6841 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,Z7729,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z794 79),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1972 u104 104),Z6131,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2883 u24 24),Z7101,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z247,Z4184,Z247,Z247⟩,⟨(R Z1285 u90 90),(R (R (R Z5390 u22 22) u86 86) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2155,Z6492,Z2155,Z2155⟩,⟨(R u116 Z3115 116),Z7349,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4620,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1494,Z5741,Z1494,Z1494⟩,⟨Z2377,Z6670,Z2377,Z2377⟩,⟨(R u127 Z3261 127),Z7644,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z697,(R Z4883 u106 106),Z697,Z697⟩,⟨(R Z1786 u36 36),Z5856,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6925 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3519,Z7758,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z5290 u84 84),Z969,Z969⟩,⟨Z2029,Z6166,Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R Z7121 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z295,(R (R Z4254 u22 22) u86 86),Z295,Z295⟩,⟨(R u26 Z1311 26),(R (R Z5406 u22 22) u86 86),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2238 u108 108),Z6547,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),Z7422,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4696,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1529,(R Z5800 u106 106),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6719,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7673 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z717,(R (R Z5073 u22 22) u86 86),Z717,Z717⟩,⟨Z1871,Z5959,Z1871,Z1871⟩,⟨(R u116 Z2678 116),(R Z6985 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3615,(R Z7811 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,(R (R Z5324 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2095,(R Z6288 u118 118),Z2095,Z2095⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7147 u108 108),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4300 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,(R Z5493 u106 106),Z1390,Z1390⟩,⟨Z2327,Z6587,Z2327,Z2327⟩,⟨Z3222,Z7569,Z3222,Z3222⟩⟩,⟨⟨(R u76 Z612 76),(R Z4781 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5821 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6786 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3352,Z7697,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z739 15),Z5146,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1917,(R Z6023 u118 118),Z1917,Z1917⟩,⟨(R u113 Z2743 113),Z7010,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),Z5192,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1938,Z6099,Z1938,Z1938⟩,⟨(R u127 Z2841 127),(R Z7063 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4126 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5369 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2143,(R Z6430 u108 108),Z2143,Z2143⟩,⟨(R Z3092 u52 52),Z7332,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u1 Z408 1),Z4542,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1452,(R Z5725 u106 106),Z1452,Z1452⟩,⟨Z2361,(R Z6639 u104 104),Z2361,Z2361⟩,⟨(R u127 Z3249 127),(R Z7617 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4858,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5843 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,Z7740,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 (R u18 Z879 18) 26),(R Z5243 u84 84),(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6139,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z7108,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4204 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u26 Z1291 26),(R (R Z5394 u22 22) u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2189,Z6504,Z2189,Z2189⟩,⟨(R u63 Z3126 63),(R Z7355 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z455,Z4638,Z455,Z455⟩,⟨Z1499,Z5752,Z1499,Z1499⟩,⟨Z2384,(R Z6676 u108 108),Z2384,Z2384⟩,⟨(R u63 Z3266 63),Z7648,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z705,(R Z4887 u106 106),Z705,Z705⟩,⟨Z1791,Z5861,Z1791,Z1791⟩,⟨Z2594,Z6960,Z2594,Z2594⟩,⟨Z3539,(R Z7764 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z984 18),(R (R Z5296 u84 84) u106 106),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2038,Z6244,Z2038,Z2038⟩,⟨Z2965,(R Z7126 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4272 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1364,(R (R Z5411 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2245,Z6555,Z2245,Z2245⟩,⟨Z3188,(R Z7429 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z550 79),Z4732,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5805,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6736,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z721,(R (R Z5079 u22 22) u86 86),Z721,Z721⟩,⟨Z1893,Z5988,Z1893,Z1893⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6991,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3619,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨(R Z1153 u24 24),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,Z6311,Z2108,Z2108⟩,⟨Z3018,(R (R Z7156 u104 104) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z357,(R (R Z4308 u22 22) u86 86),Z357,Z357⟩,⟨(R u26 Z1395 26),Z5606,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2338,Z6600,Z2338,Z2338⟩,⟨(R Z3227 u118 118),(R Z7576 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4790 u22 22) u86 86),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1629,Z5826,Z1629,Z1629⟩,⟨(R u49 Z2510 49),Z6818,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3365,(R Z7707 u108 108),Z3365,Z3365⟩⟩,⟨⟨(R u79 Z744 79),Z5164,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1922,Z6028,Z1922,Z1922⟩,⟨Z2755,(R (R Z7017 u104 104) u108 108),Z2755,Z2755⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1942,Z6118,Z1942,Z1942⟩,⟨(R u127 Z2850 127),(R Z7075 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4144,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,(R (R Z5382 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2147,Z6446,Z2147,Z2147⟩,⟨(R Z3096 u52 52),Z7339,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4596 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1479,Z5730,Z1479,Z1479⟩,⟨Z2365,(R Z6651 u104 104),Z2365,Z2365⟩,⟨(R u127 Z3253 127),(R Z7626 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,Z4872,Z689,Z689⟩,⟨(R Z1734 u36 36),(R Z5847 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2539 113),Z6889,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3488,Z7744,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z923,(R Z5266 u84 84),Z923,Z923⟩,⟨Z1983,Z6148,Z1983,Z1983⟩,⟨(R u49 Z2932 49),Z7112,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z275,(R (R Z4226 u84 84) u106 106),Z275,Z275⟩,⟨(R u26 Z1298 26),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2198,(R Z6516 u108 108),Z2198,Z2198⟩,⟨(R u127 Z3151 127),Z7361,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4660 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1504,Z5792,Z1504,Z1504⟩,⟨Z2394,(R Z6688 u108 108),Z2394,Z2394⟩,⟨(R u63 Z3270 63),(R Z7660 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z709,Z4893,Z709,Z709⟩,⟨(R u100 Z1799 100),Z5865,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6972,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3572,(R Z7778 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5303 u84 84),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2045,Z6255,Z2045,Z2045⟩,⟨(R u26 Z2978 26),(R Z7132 u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4284 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R (R Z5415 u22 22) u86 86),Z1371,Z1371⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6564 u118 118),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3197,(R Z7446 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z4764,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5811,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2465,(R Z6743 u108 108),Z2465,Z2465⟩,⟨Z3318,Z7688,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5083 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1899,Z5999,Z1899,Z1899⟩,⟨Z2700,Z6995,Z2700,Z2700⟩,⟨Z3635,(R (R Z7832 u104 104) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3883,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1159 88),(R (R Z5351 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2128,Z6402,Z2128,Z2128⟩,⟨(R u63 Z3037 63),Z7162,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z375,Z4356,Z375,Z375⟩,⟨Z1401,Z5621,Z1401,Z1401⟩,⟨Z2345,(R Z6611 u108 108),Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R Z7583 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4796 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1646 88),Z5831,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2518 49),Z6825,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,(R (R Z7716 u104 104) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),Z5170,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1926,Z6060,Z1926,Z1926⟩,⟨(R Z2778 u22 22),(R Z7025 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1957,Z6124,Z1957,Z1957⟩,⟨Z2862,Z7096,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z233 65),(R Z4162 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1273,(R (R Z5386 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2151,Z6472,Z2151,Z2151⟩,⟨(R u116 Z3106 116),Z7345,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4608,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1483,(R Z5735 u106 106),Z1483,Z1483⟩,⟨Z2369,Z6659,Z2369,Z2369⟩,⟨(R u127 Z3257 127),(R Z7638 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z693,Z4877,Z693,Z693⟩,⟨(R u100 Z1750 100),(R Z5851 u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2547 49),Z6900,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,(R (R Z7752 u104 104) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3791,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z964 u84 84),(R Z5281 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2024 u104 104),Z6155,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),Z7117,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z286,(R Z4242 u84 84),Z286,Z286⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2230,Z6532,Z2230,Z2230⟩,⟨(R u127 Z3162 127),Z7387,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4678,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u26 Z1512 26),(R Z5796 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2399 u106 106),Z6700,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3274 63),(R (R Z7668 u104 104) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z713,Z4899,Z713,Z713⟩,⟨(R u100 Z1848 100),(R Z5947 u118 118),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2632 113),(R Z6980 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3593,(R Z7802 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1070 u86 86),(R (R Z5316 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2052 u36 36),(R Z6275 u108 108),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2992,(R Z7138 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4292 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1382,(R Z5474 u106 106),Z1382,Z1382⟩,⟨Z2317,(R Z6575 u104 104),Z2317,Z2317⟩,⟨Z3209,(R Z7479 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z602 76),(R Z4773 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5817 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2477,(R Z6774 u108 108),Z2477,Z2477⟩,⟨Z3325,(R Z7692 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5087 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1906,(R Z6011 u108 108),Z1906,Z1906⟩,⟨(R u49 Z2717 49),Z7000,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3642,(R (R Z7844 u108 108) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z3988 u22 22) u86 86),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1171,(R (R Z5360 u22 22) u86 86),Z1171,Z1171⟩,⟨(R Z2134 u106 106),Z6410,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3051 127),Z7169,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4470,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1409 26),(R Z5636 u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2350,(R Z6623 u118 118),Z2350,Z2350⟩,⟨(R u63 Z3238 63),(R Z7590 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4827,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1655,Z5835,Z1655,Z1655⟩,⟨(R u113 Z2527 113),(R Z6832 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z7723 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R Z5175 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1930,Z6079,Z1930,Z1930⟩,⟨(R u63 Z2811 63),(R Z7032 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z5183,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1935,(R Z6095 u118 118),Z1935,Z1935⟩,⟨(R u127 Z2834 127),Z7058,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z194,Z4034,Z194,Z194⟩,⟨(R u88 Z1228 88),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2140,(R Z6423 u104 104),Z2140,Z2140⟩,⟨(R u127 Z3063 127),Z7321,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4522,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u76 Z1439 76),(R Z5689 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2358,(R Z6632 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3244 63),(R (R Z7613 u104 104) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4855,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5840 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6843 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R Z7732 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6132,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z7102 u108 108),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z249,Z4186,Z249,Z249⟩,⟨(R Z1286 u90 90),(R (R Z5391 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2156,Z6495,Z2156,Z2156⟩,⟨(R Z3120 u108 108),(R Z7351 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4630,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1495,Z5747,Z1495,Z1495⟩,⟨Z2378,Z6671,Z2378,Z2378⟩,⟨(R u127 Z3263 127),(R Z7645 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,(R Z4884 u106 106),Z702,Z702⟩,⟨(R Z1787 u36 36),Z5857,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6930 u118 118),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3524,(R Z7759 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z972 18),(R Z5291 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2032,Z6167,Z2032,Z2032⟩,⟨(R u113 Z2956 113),Z7122,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4262 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1341,(R (R Z5408 u22 22) u86 86),Z1341,Z1341⟩,⟨(R Z2240 u108 108),Z6548,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,Z7423,Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4710,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1530,(R Z5801 u106 106),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6720,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),Z7674,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z718,(R (R Z5075 u22 22) u86 86),Z718,Z718⟩,⟨Z1873,Z5968,Z1873,Z1873⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6986,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3616,(R Z7813 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,(R (R Z5326 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2104,Z6290,Z2104,Z2104⟩,⟨(R (R Z3015 u90 90) u106 106),Z7151,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4302 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,Z5499,Z1392,Z1392⟩,⟨Z2328,Z6588,Z2328,Z2328⟩,⟨(R Z3224 u118 118),(R Z7571 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4782 u84 84),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5822 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2504 u104 104),Z6807,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3353,(R Z7698 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z741 15),(R Z5158 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1918,(R Z6024 u118 118),Z1918,Z1918⟩,⟨(R u113 Z2744 113),(R Z7011 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3716,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z767 15),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1939,Z6100,Z1939,Z1939⟩,⟨(R u127 Z2846 127),Z7067,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4127 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5370 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2144,(R Z6432 u108 108),Z2144,Z2144⟩,⟨(R Z3093 u52 52),Z7333,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u1 Z414 1),Z4550,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1465,Z5727,Z1465,Z1465⟩,⟨Z2362,(R Z6640 u104 104),Z2362,Z2362⟩,⟨(R u127 Z3250 127),(R Z7618 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,Z4868,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5844 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6868 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,(R Z7741 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z5245 u84 84),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1977,(R Z6143 u104 104),Z1977,Z1977⟩,⟨Z2912,Z7109,Z2912,Z2912⟩⟩,⟨⟨(R Z271 u22 22),(R Z4208 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5395 u22 22) u86 86),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2191,(R Z6507 u104 104),Z2191,Z2191⟩,⟨(R u63 Z3127 63),Z7356,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,(R Z4652 u106 106),Z459,Z459⟩,⟨Z1500,(R Z5789 u106 106),Z1500,Z1500⟩,⟨Z2388,(R (R Z6683 u108 108) u118 118),Z2388,Z2388⟩,⟨(R u63 Z3267 63),(R Z7650 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z706,(R Z4888 u106 106),Z706,Z706⟩,⟨(R u100 Z1796 100),Z5862,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2608 49),(R Z6964 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3542,Z7765,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3832,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1038,(R (R Z5297 u84 84) u106 106),Z1038,Z1038⟩,⟨Z2039,Z6246,Z2039,Z2039⟩,⟨(R u26 Z2969 26),Z7127,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z300,(R (R Z4278 u22 22) u86 86),Z300,Z300⟩,⟨Z1366,(R (R Z5412 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2248,Z6556,Z2248,Z2248⟩,⟨Z3194,Z7433,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4752 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5806,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6737,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7681 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z722,(R (R Z5080 u22 22) u86 86),Z722,Z722⟩,⟨Z1894,Z5991,Z1894,Z1894⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6992,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3620,(R (R Z7826 u104 104) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨(R Z1154 u24 24),(R (R Z5348 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2109,(R Z6323 u104 104),Z2109,Z2109⟩,⟨(R u63 Z3023 63),(R Z7157 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z366,(R (R Z4310 u22 22) u86 86),Z366,Z366⟩,⟨(R u26 Z1396 26),Z5617,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2342,(R Z6603 u104 104),Z2342,Z2342⟩,⟨(R Z3228 u118 118),Z7577,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z4791 u22 22) u86 86),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R Z1630 u24 24),Z5827,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2511 49),Z6819,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3372,Z7708,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z745 79),(R Z5165 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,Z6030,Z1923,Z1923⟩,⟨Z2767,(R Z7018 u104 104),Z2767,Z2767⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1943,Z6120,Z1943,Z1943⟩,⟨(R u127 Z2852 127),(R Z7077 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4146,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1236 26),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2148,Z6448,Z2148,Z2148⟩,⟨(R Z3097 u52 52),(R Z7341 u118 118),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u1 Z426 1),Z4600,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1480,Z5731,Z1480,Z1480⟩,⟨Z2366,(R Z6652 u104 104),Z2366,Z2366⟩,⟨(R u127 Z3254 127),Z7629,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,Z4873,Z690,Z690⟩,⟨(R Z1735 u36 36),(R Z5848 u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2540 113),Z6890,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,(R Z7746 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u17 17),(R Z5277 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2001,(R Z6150 u108 108),Z2001,Z2001⟩,⟨Z2935,(R Z7113 u108 108),Z2935,Z2935⟩⟩,⟨⟨Z277,(R Z4236 u84 84),Z277,Z277⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2210,Z6519,Z2210,Z2210⟩,⟨(R u127 Z3152 127),(R (R Z7378 u104 104) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4664 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u26 Z1506 26),Z5793,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2395 u106 106),(R Z6695 u118 118),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3271 63),(R Z7662 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z710,Z4894,Z710,Z710⟩,⟨(R u100 Z1800 100),Z5869,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6975 u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3575,(R (R Z7780 u104 104) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1063,(R Z5307 u84 84),Z1063,Z1063⟩,⟨Z2046,Z6256,Z2046,Z2046⟩,⟨(R u26 Z2981 26),Z7133,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1375,(R (R Z5416 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2295,Z6566,Z2295,Z2295⟩,⟨Z3200,(R (R Z7469 u104 104) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z593 76),Z4767,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5812,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2471,Z6747,Z2471,Z2471⟩,⟨Z3320,Z7689,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5084 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1900,(R Z6003 u104 104),Z1900,Z1900⟩,⟨(R u49 Z2706 49),(R Z6996 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,(R Z7833 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3885,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1161 88),(R (R Z5352 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2130 u106 106),Z6404,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3045 127),(R Z7163 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4436,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1403,Z5622,Z1403,Z1403⟩,⟨Z2347,(R Z6612 u108 108),Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z7584,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4797 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1647 88),Z5832,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6827 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3392,(R Z7717 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z749 79),(R Z5172 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1927,Z6063,Z1927,Z1927⟩,⟨(R Z2779 u22 22),Z7026,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1959,Z6127,Z1959,Z1959⟩,⟨Z2873,Z7097,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z237 65),(R Z4164 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,(R (R Z5387 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2152,(R Z6474 u108 108),Z2152,Z2152⟩,⟨(R u116 Z3108 116),(R Z7346 u104 104),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4610,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,(R Z5736 u106 106),Z1490,Z1490⟩,⟨Z2370,Z6660,Z2370,Z2370⟩,⟨(R u127 Z3258 127),Z7639,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,Z4879,Z694,Z694⟩,⟨(R u100 Z1751 100),(R Z5852 u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6920,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3498,(R Z7753 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z965 u84 84),(R Z5282 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2025 u104 104),Z6156,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),Z7118,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z288,(R Z4244 u84 84),Z288,Z288⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z5403 u22 22) u86 86),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2231,Z6536,Z2231,Z2231⟩,⟨(R u127 Z3163 127),(R Z7391 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4680,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u26 Z1513 26),(R Z5797 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2400 u106 106),(R Z6711 u118 118),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3291 127),(R Z7669 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z714,Z4901,Z714,Z714⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5951,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2633 113),Z6981,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R Z7806 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1071 u86 86),(R (R Z5318 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2083,(R Z6276 u108 108),Z2083,Z2083⟩,⟨Z3002,(R Z7140 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4294 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1383,(R Z5481 u106 106),Z1383,Z1383⟩,⟨Z2318,Z6580,Z2318,Z2318⟩,⟨Z3210,(R Z7482 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u76 Z603 76),(R Z4775 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5818 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2478,(R Z6777 u118 118),Z2478,Z2478⟩,⟨Z3326,Z7693,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z734 15),(R Z5095 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1907,(R Z6012 u108 108),Z1907,Z1907⟩,⟨(R u49 Z2719 49),Z7001,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R Z7845 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4016,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1181,(R (R Z5361 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2135,Z6411,Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z7172 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4480,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1412,Z5638,Z1412,Z1412⟩,⟨Z2351,(R Z6624 u118 118),Z2351,Z2351⟩,⟨(R u63 Z3239 63),Z7596,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4829,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1659,Z5836,Z1659,Z1659⟩,⟨(R u113 Z2528 113),(R Z6834 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,(R (R Z7725 u108 108) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z753 79),(R Z5176 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1931,Z6080,Z1931,Z1931⟩,⟨(R u63 Z2814 63),Z7033,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3703,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z761 15),Z5186,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1936,(R Z6096 u118 118),Z1936,Z1936⟩,⟨(R u127 Z2837 127),(R Z7061 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4036,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5367 u22 22) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2141,(R Z6424 u104 104),Z2141,Z2141⟩,⟨Z3068,(R Z7325 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R Z401 u104 104),(R Z4526 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5693,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2359,(R (R Z6635 u104 104) u108 108),Z2359,Z2359⟩,⟨(R u63 Z3247 63),(R Z7614 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4856,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5841 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z6847,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3455,Z7733,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5236 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6135,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z2885 u24 24) u52 52),Z7106,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z258,(R (R (R Z4190 u22 22) u84 84) u86 86),Z258,Z258⟩,⟨Z1287,(R (R Z5392 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2159,Z6496,Z2159,Z2159⟩,⟨Z3124,Z7352,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z4634,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1496,Z5748,Z1496,Z1496⟩,⟨Z2382,Z6672,Z2382,Z2382⟩,⟨Z3264,Z7646,Z3264,Z3264⟩⟩,⟨⟨Z703,(R Z4885 u106 106),Z703,Z703⟩,⟨(R Z1788 u36 36),Z5859,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6939 u104 104),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3525,(R (R Z7761 u108 108) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z973 18),(R (R Z5292 u84 84) u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2033,Z6168,Z2033,Z2033⟩,⟨(R u113 Z2958 113),(R Z7123 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4266 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1350,(R (R Z5409 u22 22) u86 86),Z1350,Z1350⟩,⟨Z2241,(R Z6551 u108 108),Z2241,Z2241⟩,⟨Z3177,Z7424,Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4712,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1536,Z5803,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6721,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),Z7677,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z719,(R (R Z5076 u22 22) u86 86),Z719,Z719⟩,⟨Z1885,Z5980,Z1885,Z1885⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z6987 u108 108),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3617,(R Z7819 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,(R (R Z5341 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2105,Z6291,Z2105,Z2105⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7153 u104 104) u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z349,(R (R Z4304 u22 22) u86 86),Z349,Z349⟩,⟨Z1393,Z5600,Z1393,Z1393⟩,⟨Z2329,(R Z6595 u118 118),Z2329,Z2329⟩,⟨(R Z3225 u118 118),Z7572,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4786 u22 22) u86 86),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1627 u24 24),Z5823,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6811 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3357,Z7704,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),Z5159,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1919,Z6026,Z1919,Z1919⟩,⟨(R u113 Z2745 113),Z7012,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1940,Z6106,Z1940,Z1940⟩,⟨(R u127 Z2847 127),Z7070,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z218,(R (R Z4128 u22 22) u86 86),Z218,Z218⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5371 u22 22) u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2145,Z6436,Z2145,Z2145⟩,⟨Z3094,(R Z7336 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z415 1),Z4590,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1470,Z5728,Z1470,Z1470⟩,⟨Z2363,(R (R Z6647 u104 104) u118 118),Z2363,Z2363⟩,⟨(R u127 Z3251 127),Z7622,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,(R Z4869 u106 106),Z671,Z671⟩,⟨Z1712,(R Z5845 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6873,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3464,Z7742,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z5260 u84 84),Z917,Z917⟩,⟨Z1978,Z6146,Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z7110,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4222 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R Z5396 u22 22) u86 86),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2193,(R Z6508 u104 104),Z2193,Z2193⟩,⟨(R u63 Z3128 63),(R Z7357 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4654 u106 106),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1501 26),Z5790,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2389,(R Z6686 u108 108),Z2389,Z2389⟩,⟨(R u63 Z3268 63),Z7651,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z707,Z4890,Z707,Z707⟩,⟨(R u100 Z1797 100),Z5863,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2610 49),Z6970,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R Z7768 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z5299 u84 84),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2040,Z6250,Z2040,Z2040⟩,⟨(R u26 Z2972 26),(R Z7130 u104 104),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4280 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R (R Z5413 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2254,(R Z6562 u118 118),Z2254,Z2254⟩,⟨Z3195,Z7434,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),Z4757,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1549 u90 90),Z5807,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6738,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),Z7684,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z723,(R (R (R Z5081 u22 22) u86 86) u106 106),Z723,Z723⟩,⟨Z1896,Z5992,Z1896,Z1896⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6993,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3632,(R (R Z7828 u104 104) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z147,Z3881,Z147,Z147⟩,⟨(R u88 Z1156 88),(R (R Z5349 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2121,Z6336,Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R Z7158 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z368,(R (R Z4312 u22 22) u86 86),Z368,Z368⟩,⟨(R u26 Z1398 26),(R Z5618 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2343,(R Z6604 u104 104),Z2343,Z2343⟩,⟨(R Z3229 u118 118),Z7578,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1631 u24 24),Z5828,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2514 49),(R Z6822 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,(R (R Z7713 u104 104) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),Z5167,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1924,Z6031,Z1924,Z1924⟩,⟨(R Z2776 u22 22),(R (R Z7020 u104 104) u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1944,Z6122,Z1944,Z1944⟩,⟨Z2855,Z7081,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),Z4156,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1241 26),(R (R Z5384 u22 22) u86 86),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2149,Z6452,Z2149,Z2149⟩,⟨(R u116 Z3099 116),Z7342,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z429,Z4604,Z429,Z429⟩,⟨Z1481,(R Z5732 u106 106),Z1481,Z1481⟩,⟨Z2367,(R Z6655 u108 108),Z2367,Z2367⟩,⟨(R u127 Z3255 127),(R Z7632 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,Z4874,Z691,Z691⟩,⟨(R Z1736 u36 36),(R Z5849 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2541,(R Z6894 u104 104),Z2541,Z2541⟩,⟨Z3491,(R (R Z7749 u104 104) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3773,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z960,(R (R Z5278 u84 84) u106 106),Z960,Z960⟩,⟨Z2002,(R Z6151 u108 108),Z2002,Z2002⟩,⟨(R u113 Z2940 113),Z7114,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z282,(R Z4238 u84 84),Z282,Z282⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2212,Z6520,Z2212,Z2212⟩,⟨(R u127 Z3153 127),(R (R Z7381 u104 104) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4668 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1507 26),Z5794,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2396 u106 106),(R Z6696 u118 118),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3272 63),(R Z7665 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z711,Z4897,Z711,Z711⟩,⟨Z1817,Z5871,Z1817,Z1817⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6977 u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3589,(R Z7781 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,(R Z5308 u84 84),Z1064,Z1064⟩,⟨Z2050,Z6260,Z2050,Z2050⟩,⟨(R u26 Z2984 26),(R Z7135 u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R (R Z5417 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2300,Z6567,Z2300,Z2300⟩,⟨Z3201,(R (R Z7472 u104 104) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5813,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2475,Z6768,Z2475,Z2475⟩,⟨Z3321,(R Z7690 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5085 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1901,Z6007,Z1901,Z1901⟩,⟨(R u49 Z2707 49),Z6997,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,(R Z7836 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z3911 u22 22) u86 86),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1162 88),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2131 u106 106),Z6406,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4454,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1405 26),Z5630,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2348,Z6615,Z2348,Z2348⟩,⟨(R u63 Z3235 63),(R Z7586 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4798 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u88 Z1649 88),Z5833,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2525 113),Z6828,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,(R Z7718 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z750 79),(R Z5173 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1928,Z6064,Z1928,Z1928⟩,⟨Z2806,(R Z7027 u108 108),Z2806,Z2806⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z792 79),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1968,Z6128,Z1968,Z1968⟩,⟨(R (R Z2881 u24 24) u52 52),Z7098,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z238 65),Z4170,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1282 u90 90),(R (R Z5388 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2153,(R Z6476 u108 108),Z2153,Z2153⟩,⟨Z3110,Z7347,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z441 65),Z4612,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,(R Z5737 u106 106),Z1491,Z1491⟩,⟨Z2372,(R Z6667 u118 118),Z2372,Z2372⟩,⟨(R u127 Z3259 127),Z7642,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,Z4880,Z695,Z695⟩,⟨(R Z1763 u106 106),Z5853,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2549 49),Z6921,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,(R Z7754 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3813,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z966 u84 84),(R Z5288 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2027 u104 104),(R Z6163 u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),Z7119,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z291,(R Z4246 u84 84),Z291,Z291⟩,⟨(R u26 Z1307 26),(R (R Z5404 u22 22) u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2236 u108 108),Z6539,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),Z7412,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4692,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1516,(R Z5798 u106 106),Z1516,Z1516⟩,⟨Z2401,(R Z6712 u118 118),Z2401,Z2401⟩,⟨(R u127 Z3292 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z715,(R (R (R Z5057 u22 22) u84 84) u86 86),Z715,Z715⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5956,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2635 113),Z6982,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,Z7807,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5320 u22 22) u86 86) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2084,Z6280,Z2084,Z2084⟩,⟨(R Z3012 u106 106),Z7144,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4296 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1388,(R Z5488 u106 106),Z1388,Z1388⟩,⟨Z2319,(R Z6583 u108 108),Z2319,Z2319⟩,⟨Z3215,Z7567,Z3215,Z3215⟩⟩,⟨⟨(R u76 Z605 76),(R Z4776 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5819 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2479,Z6778,Z2479,Z2479⟩,⟨Z3327,(R Z7695 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),(R Z5141 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,Z6015,Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R Z7007 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,(R (R Z7848 u108 108) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4018,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1216 88),(R (R Z5362 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2137,Z6412,Z2137,Z2137⟩,⟨(R u127 Z3057 127),Z7296,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4500,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u76 Z1426 76),Z5640,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2352,Z6627,Z2352,Z2352⟩,⟨(R u63 Z3240 63),Z7604,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4836,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5837,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6837 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3408,(R Z7726 u108 108),Z3408,Z3408⟩⟩,⟨⟨(R u79 Z754 79),(R Z5177 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1932,(R Z6083 u108 108),Z1932,Z1932⟩,⟨(R u63 Z2815 63),(R Z7036 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27676 ok27676)
