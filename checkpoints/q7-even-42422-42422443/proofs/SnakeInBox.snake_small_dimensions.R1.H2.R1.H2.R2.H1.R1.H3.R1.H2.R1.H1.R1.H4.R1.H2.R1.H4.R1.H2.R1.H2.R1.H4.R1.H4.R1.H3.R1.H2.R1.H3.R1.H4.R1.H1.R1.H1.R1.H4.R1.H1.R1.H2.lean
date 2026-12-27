import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s32573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 1237135) (lf 14630469684) (lf 1237135) (lf 1237135)) (node (lf 1035945575395639430) (lf 828743701672427540) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974505) (lf 7305649324896429572116) (lf 1974505) (lf 1974505))) (node (node (lf 84122371432581) (lf 1597516) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736881380117200906) (lf 95662612316206) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852433491) (lf 891817741525762098) (lf 7852433491) (lf 7852433491)) (node (lf 13872528070710259417144) (lf 8707664933691781955620) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1187983) (lf 1134986279256752144) (lf 1187983) (lf 1187983)) (node (lf 64324987297813) (lf 864793388674187322) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990885) (lf 1098993765584724050) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 9002920932959310135346) (lf 2056383) (lf 2056383))) (node (node (lf 10330428900450345598996) (lf 9150666008041444212760) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7010609527555859234970) (lf 860264503768612872) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315742763) (lf 9002902895471056437256) (lf 7315742763) (lf 7315742763)) (lf 3195179))) (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 12482871354) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 747687704472633380) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315731) (lf 7453286327881157722132) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 7084234350616960499728) (lf 11476885643) (lf 11476885643)) (node (lf 16040452263) (lf 1116992771199516724) (lf 16040452263) (lf 16040452263)) (node (lf 1108003719927611542) (lf 909828286174543928) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615707) (lf 8707773020082839044132) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 102264782405656) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 981890277923520576) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852630117) (lf 6936606350433440595976) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 8707755016679445807160) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 85767544537116) (lf 6107144219) (lf 6107144219)) (node (lf 11658900736126696767540) (lf 891817738707189768) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 68727060930667) (lf 8707529812508821061644) (lf 68727060930667) (lf 68727060930667)) (lf 3277113))) (node (node (node (lf 10000343173) (lf 3309941) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 13825065032) (lf 12282355879) (lf 12282355879)) (node (lf 12322920488879339945998) (lf 1098983323445657636) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028083) (lf 7748479269057321205780) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720901) (lf 9664266256) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225610018867) (lf 5637734452) (lf 63225610018867) (lf 63225610018867)) (node (lf 137453652033738) (lf 1044940129527726140) (lf 137453652033738) (lf 137453652033738)) (node (lf 70926889492573) (lf 9002857875967457067046) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 83418980840616371656237060) (lf 83567984410648) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524816023605) (lf 117653516222536) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047274567) (lf 6936714436824497684488) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 8560199080687033729084) (lf 3457297) (lf 3457297))) (node (node (lf 18143888187405) (lf 981870486714122268) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 860277698176778252) (lf 1564859) (lf 1564859)) (node (lf 138554371817700) (lf 8560090967907697573900) (lf 138554371817700) (lf 138554371817700)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 1515685) (lf 131955220676686) (lf 1515685) (lf 1515685)) (node (lf 50033618214931) (lf 860285396771553322) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130775) (lf 1062930883168403476) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 9150404794865009737744) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864371) (lf 864791188845625398) (lf 64325255864371) (lf 64325255864371)) (node (lf 12839352759550854397980) (lf 945866978798223434) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 139105000128700) (lf 8560199070791429079082) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10268893319) (lf 864774696439644184) (lf 10268893319) (lf 10268893319)) (node (lf 1116998273120780440) (lf 1117010363385823308) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66528037642313) (lf 7305739390291907379208) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 8707908146763358076998) (lf 3408159) (lf 3408159))) (node (node (lf 103364630364308) (lf 11677532206) (lf 103364630364308) (lf 103364630364308)) (node (lf 1459221259950292996) (lf 76972190040076) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 8855513644349823500462) (lf 909804096717406220) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490127)))) (node (node (node (node (lf 155655) (lf 3244381) (lf 155655) (lf 155655)) (node (lf 2214830105) (lf 102266795671606) (lf 2214830105) (lf 2214830105)) (node (lf 7047028745) (lf 909832138022010900) (lf 7047028745) (lf 7047028745)) (node (lf 7986896979) (lf 8707601874500905631764) (lf 7986896979) (lf 7986896979))) (node (node (lf 1138699) (lf 16107462768) (lf 1138699) (lf 1138699)) (node (lf 1053944578863022218) (lf 864786791604420654) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241820693) (lf 105015306584114) (lf 6241820693) (lf 6241820693)) (node (lf 136905775554745) (lf 828752497564123172) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1187977) (lf 6715317487938654404632) (lf 1187977) (lf 1187977)) (node (lf 31339772796967) (lf 963872580610654266) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 129749620613212) (lf 1990887) (lf 1990887)) (node (lf 137455464202430) (lf 8707908135768241799218) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 84122774184073) (lf 102265050841116) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 860277697908342792) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181262891) (lf 1044909887320719368) (lf 7181262891) (lf 7181262891)) (lf 3506479))) (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (node (lf 1315079680977813508) (lf 136351925076026) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 6241755211) (lf 860290893927120932) (lf 6241755211) (lf 6241755211)) (node (lf 66528306159701) (lf 8707664924895688933396) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1155085) (lf 9150269686876188377104) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 102260219002932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2039961) (lf 1044940129259290680) (lf 2039961) (lf 2039961)) (node (lf 8255135803) (lf 1098968476817260580) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 113259898847256) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9150666030031676768320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564517) (lf 8707493781512778776584) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 945857082992246840) (lf 3211529) (lf 3211529))) (node (node (lf 10537361555) (lf 7084369465202851627036) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472861) (lf 945860934235734024) (lf 139101174472861) (lf 139101174472861)) (node (lf 110016824881924623630630988) (lf 6936714439023520940044) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3277117))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 16107044936) (lf 15503646887) (lf 15503646887)) (node (lf 13893197967) (lf 860288695038050342) (lf 13893197967) (lf 13893197967)) (node (lf 138555110105330) (lf 9002857866071852417044) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 85771571798154) (lf 131951059927056) (lf 85771571798154) (lf 85771571798154)) (node (lf 92487031301390908245950482) (lf 131948912148532) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1126020317460381850) (lf 909835989198389318) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 68726792364093) (lf 7453286339975785627690) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 702645114753925252) (lf 1080947480969248792) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11511308765289750364184) (lf 1117024657037197384) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16577798375) (lf 6789149491433807593480) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 8560235109484052758588) (lf 3293461) (lf 3293461))) (node (node (lf 51129237020685) (lf 927827290783072284) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 860280996711710732) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584210991) (lf 7453313345080875483148) (lf 7584210991) (lf 7584210991)) (lf 3211591))) (node (node (node (lf 1122313) (lf 10939924496) (lf 1122313) (lf 1122313)) (node (lf 15637880997) (lf 14630469716) (lf 15637880997) (lf 15637880997)) (node (lf 12470512451469814947858) (lf 909832139498405930) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16577781975) (lf 9003074038853966594068) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 9150449830861283524624) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 9150449851752004452406) (lf 29140480991253) (lf 29140480991253)) (node (lf 778327) (lf 1044946171204460618) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 828760194145517618) (lf 1056887) (lf 1056887))) (node (node (lf 14429642899) (lf 9298023787849274884120) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 1135043453861691468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196226605860044872) (lf 8560117987306438590472) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522847) (lf 1062960569982353482) (lf 3522847) (lf 3522847))) (node (node (lf 270351) (lf 117659421818926) (lf 270351) (lf 270351)) (node (lf 47834058006599) (lf 1062926485121916940) (lf 47834058006599) (lf 47834058006599)) (node (lf 13577380161132323242088) (lf 945832893736435724) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3227987)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 4362346521) (lf 113261912113206) (lf 4362346521) (lf 4362346521)) (node (lf 58829979623499) (lf 105013293318164) (lf 58829979623499) (lf 58829979623499)) (node (lf 7718199347) (lf 9002758786880050085908) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885902347) (lf 4832264227) (lf 2885902347) (lf 2885902347)) (node (lf 61026049810471) (lf 95663149383726) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 1062954527366152242) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114409) (lf 7453331372673524531236) (lf 16712114409) (lf 16712114409))) (node (node (lf 3422773267) (lf 702645110390882328) (lf 3422773267) (lf 3422773267)) (node (lf 65424633258023) (lf 1116998268757803072) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925283) (lf 1062977062656868447) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 7453331383668640809016) (lf 8658034801) (lf 8658034801))) (node (node (lf 12416393367) (lf 10469670940) (lf 12416393367) (lf 12416393367)) (node (lf 68723839311931) (lf 860280996443275272) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906726059) (lf 9003056017858387312648) (lf 15906726059) (lf 15906726059)) (lf 3326259))) (node (node (node (lf 73733) (lf 3441009) (lf 73733) (lf 73733)) (node (lf 10773348927598900822020) (lf 113262583201856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458688525) (lf 945860936114782244) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727597867061) (lf 7453313349478921994260) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 42333143932933) (lf 7084252365015470014480) (lf 42333143932933) (lf 42333143932933)) (node (lf 12953444497) (lf 105558753935412) (lf 12953444497) (lf 12953444497)) (node (lf 67626206978123) (lf 1098983324787834936) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 7453250308979743342630) (lf 16980598971) (lf 16980598971))) (node (node (lf 46731190542357) (lf 131951596797976) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 5637767240) (lf 1515577) (lf 1515577)) (node (lf 15638241445) (lf 6936642379230459625480) (lf 15638241445) (lf 15638241445)) (node (lf 3178765) (lf 1062950674377703480) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 9150404801462079504412) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198940) (lf 1044940126038065160) (lf 138551150198940) (lf 138551150198940)) (node (lf 13429788191944845590604) (lf 8560027917512914272268) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 11208532105) (lf 688204) (lf 11208532105) (lf 11208532105)) (node (lf 131405532717255) (lf 945847187588923430) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 909808494763917332) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 837748699420852240) (lf 3154255887) (lf 3154255887)) (node (lf 837769598262853778) (lf 117653516222516) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718605901) (lf 108864469696582) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 7453313361573549899818) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85772108734596) (lf 7084369463003828371480) (lf 85772108734596) (lf 85772108734596)) (node (lf 136902151184567) (lf 981897974504865868) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040911015) (lf 7453250292487068925960) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 1098981670956793916) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280084) (lf 1134992876326518812) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 860290892316508172) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194343) (lf 9002839847275296391180) (lf 16175194343) (lf 16175194343)) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 10940022812) (lf 40133852274697) (lf 40133852274697)) (node (lf 1908873) (lf 136354072559706) (lf 1908873) (lf 1908873)) (node (lf 1089990970954113218) (lf 1044940128319766570) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 6936741473815424745508) (lf 2039929) (lf 2039929))) (node (node (lf 1224988445433233416) (lf 1116971880478736400) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538930286613) (lf 1116992771199664182) (lf 33538930286613) (lf 33538930286613)) (node (lf 942181) (lf 1098989367538212938) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 7305757427780161077298) (lf 1007727) (lf 1007727))) (node (node (lf 7896026202252887867526) (lf 1116976278525247512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393267) (lf 1135026961187029076) (lf 138001394393267) (lf 138001394393267)) (node (lf 16712016103) (lf 7453331357280361742344) (lf 16712016103) (lf 16712016103)) (node (lf 3260709) (lf 1098993765584699474) (lf 3260709) (lf 3260709))) (node (node (lf 778267) (lf 12214255668) (lf 778267) (lf 778267)) (node (lf 12027736550504451858438) (lf 738671709124853780) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16175194349) (lf 1062926485121892364) (lf 16175194349) (lf 16175194349)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 136351656640566) (lf 319523) (lf 319523)) (node (lf 12175328519691929477130) (lf 1062954525352886292) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16443662547) (lf 9002776801278559600660) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476770955) (lf 5756068777307456864272) (lf 11476770955) (lf 11476770955)) (node (lf 11745452199) (lf 864791188308672564) (lf 11745452199) (lf 11745452199)) (node (lf 14430134423) (lf 860290895269298232) (lf 14430134423) (lf 14430134423)) (node (lf 1121531563521933496) (lf 9002857874867945439268) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013707411) (lf 9150287705672744402968) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 963875879145537600) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315726437) (lf 1099008059235991647) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 8707709980683172020280) (lf 3187075) (lf 3187075))) (node (node (lf 828746454143238280) (lf 783712102706954268) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738221977629) (lf 860288693024784392) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846250155) (lf 6936642381429482881036) (lf 16846250155) (lf 16846250155)) (lf 3359031))) (node (node (node (lf 2483200005) (lf 3539313) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 131954281152576) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315496973) (lf 1044940127917113380) (lf 7315496973) (lf 7315496973)) (node (lf 112434676557187077582389332) (lf 8707691946493453205524) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887797112474236461066) (lf 95667175669776) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1974417) (lf 1116998268757737524) (lf 1974417) (lf 1974417)) (node (lf 138003407855819) (lf 909832140706365500) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 6936804525309719674918) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980732527781374738436) (lf 819738698689445912) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 136347495530568) (lf 35737953558553) (lf 35737953558553)) (node (lf 1099008067021611172) (lf 8559955857719852957704) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3326221) (lf 9003074058645175894072) (lf 3326221) (lf 3326221))) (node (node (lf 14698373275) (lf 8855301932278463594524) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 1098983321566609416) (lf 516155) (lf 516155)) (node (lf 1135039063399416036) (lf 6936723446222775697420) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 1908903) (lf 16643981388) (lf 1908903) (lf 1908903)) (node (lf 1974417) (lf 1044926379995160614) (lf 1974417) (lf 1974417)) (node (lf 7986896983) (lf 8560235087493820203028) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731956875) (lf 79170474770448) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 1080981565829988404) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995575837) (lf 1062958376529264710) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067180221) (lf 7453376411968333201450) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5838675991) (lf 8855256894083166552088) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 136347495596108) (lf 12953526425) (lf 12953526425)) (node (lf 9076870068535266164902) (lf 7305712368694143107080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473693) (lf 945864779573641286) (lf 3473693) (lf 3473693))) (node (node (lf 103914386186381) (lf 9298275991627431346204) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 909804096918732812) (lf 1663171) (lf 1663171)) (node (lf 16040943791) (lf 8560136003903971360780) (lf 16040943791) (lf 16040943791)) (lf 3342667))) (node (node (node (lf 9740205143287027277830) (lf 12215148598) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 32438747488267) (lf 138555109113976) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 1098971775352168490) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515496) (lf 6936777502612443775012) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 79724190736521) (lf 981863889644388368) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 1116992771199762486) (lf 64325255864341) (lf 64325255864341)) (node (lf 942115) (lf 1044950569250971730) (lf 942115) (lf 942115)) (node (lf 909407) (lf 9002857882564526833714) (lf 909407) (lf 909407))) (node (node (lf 31338296188949) (lf 1116976278525280280) (lf 31338296188949) (lf 31338296188949)) (node (lf 102816351084699) (lf 105014367084580) (lf 102816351084699) (lf 102816351084699)) (node (lf 16712081641) (lf 8707709954294892953608) (lf 16712081641) (lf 16712081641)) (node (lf 3211559) (lf 1062977062656868444) (lf 3211559) (lf 3211559))) (node (node (lf 86441664369572614215221262) (lf 622644) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486173319) (lf 860285395295158292) (lf 127007486173319) (lf 127007486173319)) (node (lf 1974511) (lf 9003074034455920082956) (lf 1974511) (lf 1974511)) (lf 3490135))))) (node (node (node (node (node (lf 90117) (lf 3539291) (lf 90117) (lf 90117)) (node (lf 1564823) (lf 16107044916) (lf 1564823) (lf 1564823)) (node (lf 7047028807) (lf 860290892853379092) (lf 7047028807) (lf 7047028807)) (node (lf 1990771) (lf 7748371182666264117268) (lf 1990771) (lf 1990771))) (node (node (lf 10268778629) (lf 1335380) (lf 10268778629) (lf 10268778629)) (node (lf 837765199679471754) (lf 95663149187118) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5704933397) (lf 891810589130145842) (lf 5704933397) (lf 5704933397)) (node (lf 13872528070710125199416) (lf 9002812838871671652388) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731940489) (lf 8043744265628499492880) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025198314593337380) (lf 102259682246714) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1876163) (lf 127556167467100) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 945853784457363506) (lf 2023663) (lf 2023663))) (node (node (lf 10330428896601853558792) (lf 9298239960631389061144) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029098) (lf 630578720997998600) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7449960491) (lf 945830694713180168) (lf 7449960491) (lf 7449960491)) (lf 3309867))) (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 113262180548666) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 860280998322323492) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315699) (lf 7748434233061047418900) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 684626313029550096) (lf 13624369291) (lf 13624369291)) (node (lf 16040452239) (lf 1135007169977434164) (lf 16040452239) (lf 16040452239)) (node (lf 2040023) (lf 945860937456959544) (lf 2040023) (lf 2040023)) (node (lf 8389615675) (lf 945846087875969060) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 105563317338136) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 1080969471202066496) (lf 135801968418983) (lf 135801968418983)) (node (lf 893029) (lf 7305541231908302716936) (lf 893029) (lf 893029)) (node (lf 3318163) (lf 9002902921859335503928) (lf 3318163) (lf 3318163))) (node (node (lf 3959644179) (lf 1080949679992504348) (lf 3959644179) (lf 3959644179)) (node (lf 106115557187741) (lf 891787499385962504) (lf 106115557187741) (lf 106115557187741)) (node (lf 62129722712141) (lf 9002677717688710758412) (lf 62129722712141) (lf 62129722712141)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3342709) (lf 11074084997) (lf 11074084997)) (node (lf 11745419399) (lf 688200) (lf 11745419399) (lf 11745419399)) (node (lf 12322920488879339913230) (lf 1098968476817285156) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028069) (lf 846758099980615700) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 702640716170477700) (lf 9664299024) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225878454323) (lf 131948912115764) (lf 63225878454323) (lf 63225878454323)) (node (lf 120410617757850) (lf 1062954528037240892) (lf 120410617757850) (lf 120410617757850)) (node (lf 68727329366109) (lf 9003074048749571244070) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86321931657363) (lf 927825091356950552) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524279119897) (lf 119852807913544) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047274535) (lf 7305649318299359805448) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 8707773033276978577468) (lf 3490065) (lf 3490065))) (node (node (lf 33537319477269) (lf 1134992876326420508) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 738667311078342668) (lf 1564855) (lf 1564855)) (node (lf 138554573168868) (lf 9002812825677532119052) (lf 138554573168868) (lf 138554573168868)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (node (lf 1351817) (lf 136353267253326) (lf 1351817) (lf 1351817)) (node (lf 63227757748243) (lf 860288695306485802) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130743) (lf 1098959680724238356) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 837748701165731856) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834789) (lf 864791189114060854) (lf 33538661834789) (lf 33538661834789)) (node (lf 105181121517887267174711324) (lf 111063492952138) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139105000063164) (lf 9002920928561263624234) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 12282175639) (lf 864774696976515096) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 1135024762163740748) (lf 1531963) (lf 1531963)) (node (lf 13282196226605860044900) (lf 7453313342881852227592) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 9003056051943247773766) (lf 3440927) (lf 3440927))) (node (node (lf 103364630364300) (lf 11677564974) (lf 103364630364300) (lf 103364630364300)) (node (lf 1459221260487163908) (lf 1044940126306500620) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1974385) (lf 8560199054298754662412) (lf 1974385) (lf 1974385)) (lf 3539279)))) (node (node (node (node (lf 155659) (lf 3277149) (lf 155659) (lf 155659)) (node (lf 2214830097) (lf 105565330604086) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 909808494965243924) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 9002749779680795328532) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885787659) (lf 16644333688) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 95662612480046) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045589) (lf 97862910967858) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130793) (lf 8560118002699601379364) (lf 16712130793) (lf 16712130793))) (node (node (lf 1204243) (lf 7084252369413516525592) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 1135009369000935482) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892515) (lf 134153237332060) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 9003056040948131495986) (lf 8658067577) (lf 8658067577))) (node (node (lf 101715094462613) (lf 105563585773596) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 738665112055087112) (lf 1548349) (lf 1548349)) (node (lf 16040960235) (lf 1062924286098636808) (lf 16040960235) (lf 16040960235)) (lf 3522863))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 1315106070263537698) (lf 138550948364346) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 7315497035) (lf 891817740586237988) (lf 7315497035) (lf 7315497035)) (node (lf 68727329415253) (lf 9002812830075578630164) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15944059559947) (lf 9297843639466133225488) (lf 15944059559947) (lf 15944059559947)) (node (lf 1581231) (lf 1135009369000722484) (lf 1581231) (lf 1581231)) (node (lf 16644751512) (lf 1044936275599810616) (lf 16644751512) (lf 16644751512)) (node (lf 16980599027) (lf 8707908128071660404772) (lf 16980599027) (lf 16980599027))) (node (node (lf 29139004465171) (lf 10201235480) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 9298239982621621616704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 827429) (lf 6051198663690790535176) (lf 827429) (lf 827429)) (node (lf 3227913) (lf 8560235107285029503032) (lf 3227913) (lf 3227913))) (node (node (lf 10537361547) (lf 819740898920677404) (lf 10537361547) (lf 10537361547)) (node (lf 105565801365660) (lf 945830694914506760) (lf 105565801365660) (lf 105565801365660)) (node (lf 13429788193594314408036) (lf 7305649320498383061004) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3350935))) (node (node (node (lf 738671712145571973) (lf 3424633) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 15503515783) (lf 16643981384) (lf 15503515783) (lf 15503515783)) (node (lf 16040714439) (lf 860290894061338662) (lf 16040714439) (lf 16040714439)) (node (lf 136355885498596) (lf 8560181044298291658772) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 85771370446980) (lf 136349106503696) (lf 85771370446980) (lf 85771370446980)) (node (lf 92487031319405306755432466) (lf 138546787221556) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398294605) (lf 909835982755938374) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419772) (lf 8560090984400371990570) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85772108734610) (lf 1116976278525083672) (lf 85772108734610) (lf 85772108734610)) (node (lf 11511308769138242387992) (lf 1135043453861691464) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 15638257863) (lf 6936723444023752441864) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 9002956967253887303740) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569877) (lf 981870486714220572) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 860285394758287372) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449927727) (lf 828739303424589836) (lf 7449927727) (lf 7449927727)) (lf 3227975))) (node (node (node (lf 13745036271623) (lf 10939990040) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637717129) (lf 16107044948) (lf 15637717129) (lf 15637717129)) (node (lf 12470512453668838203410) (lf 945860936517435434) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16577781943) (lf 6936723459416915230756) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 9298023783451228373008) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 9298023804341949300790) (lf 64324987412517) (lf 64324987412517)) (node (lf 778319) (lf 1062960575552520266) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 8560118010396182773810) (lf 1056879) (lf 1056879))) (node (node (lf 12282159239) (lf 83567984574488) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 963883575726997582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196226605860028488) (lf 8707691939896383438856) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178789) (lf 8707908148962381332554) (lf 3178789) (lf 3178789))) (node (node (lf 778273) (lf 131953073193006) (lf 778273) (lf 778273)) (node (lf 12027736550504854519879) (lf 1098983321835044876) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1657395039200723052) (lf 8560235083095773691916) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3277139)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 4362346513) (lf 12214501430) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063703115) (lf 81370236551188) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 111830139851395719213236274) (lf 6789167512429386874900) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5033517067) (lf 10939433012) (lf 5033517067) (lf 5033517067)) (node (lf 11142112669538808283150) (lf 963865983540887598) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12618104422856248573974) (lf 1098976173398417458) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641238713) (lf 846766896073637924) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570453523) (lf 7895909108658213191704) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 1135012667535720512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990819) (lf 1099005865245966440) (lf 1990819) (lf 1990819)) (node (lf 8658034753) (lf 7748479288848530505784) (lf 8658034753) (lf 8658034753))) (node (node (lf 10268876937) (lf 136349911810076) (lf 10268876937) (lf 10268876937)) (node (lf 33539064504349) (lf 860285394489851912) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040943819) (lf 6051198665889813790732) (lf 16040943819) (lf 16040943819)) (lf 3375413))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 125355399856260) (lf 12885590080) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551710733) (lf 945846088077295652) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528305913909) (lf 7748461254658811691028) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9887580933094851559428) (lf 702640712344371216) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16174817455) (lf 963875879145439284) (lf 16174817455) (lf 16174817455)) (node (lf 51133398212635) (lf 1098979471933562936) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 6789203551122010554406) (lf 16846315739) (lf 16846315739))) (node (node (lf 46732801155093) (lf 136349643374616) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 117653516157000) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443613413) (lf 7305577260705321746440) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 1098979471933538360) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 837755298235498524) (lf 14698111123) (lf 14698111123)) (node (lf 138551351550108) (lf 1044909887320743944) (lf 138551351550108) (lf 138551351550108)) (node (lf 13429788193594314358860) (lf 8707601870102859120652) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3473729))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 15637733541) (lf 14362001484) (lf 15637733541) (lf 15637733541)) (node (lf 1071970524325265550) (lf 105014501277734) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147507) (lf 8707773011286746021908) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301739535) (lf 864770297587728400) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322978) (lf 119852807913524) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398229021) (lf 108858027245638) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792886373586534460) (lf 828755796099006506) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237015) (lf 819738699897421848) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 117653516222540) (lf 12416639129) (lf 12416639129)) (node (lf 16577781959) (lf 8560054936911655288840) (lf 16577781959) (lf 16577781959)) (node (lf 3522841) (lf 8707908141265799938108) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736280076) (lf 8043744272225569259548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559225) (lf 891817738975625228) (lf 12953559225) (lf 12953559225)) (node (lf 16175194319) (lf 7453331359479384997900) (lf 16175194319) (lf 16175194319)) (lf 3195211))) (node (node (node (lf 9739988966106397196292) (lf 1116982328255512604) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880969) (lf 138553095848026) (lf 15637880969) (lf 15637880969)) (node (lf 981902380672499858) (lf 1062954526829281322) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440295481) (lf 7453250307880231714852) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1224996691971784716) (lf 1134986279256653840) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64325524332597) (lf 100061195894838) (lf 64325524332597) (lf 64325524332597)) (node (lf 876647) (lf 115461539463250) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 7453331380370105925682) (lf 1007711) (lf 1007711))) (node (node (lf 1253401) (lf 83568521478168) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 1135039055815114836) (lf 103916399583387) (lf 103916399583387)) (node (lf 136905372803301) (lf 7748479262460251439112) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 8707908153360427843666) (lf 3309861) (lf 3309861))) (node (node (lf 188431) (lf 12482723892) (lf 188431) (lf 188431)) (node (lf 12027736550504854511622) (lf 860278798225293332) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175194349) (lf 1098955282677727244) (lf 16175194349) (lf 16175194349)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 138550679928886) (lf 352291) (lf 352291)) (node (lf 12175328519692063694858) (lf 1062930883168428052) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16443662515) (lf 6789203541226405904404) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 83572547584016) (lf 13624254603) (lf 13624254603)) (node (lf 11745452175) (lf 100060390408244) (lf 11745452175) (lf 11745452175)) (node (lf 16577650887) (lf 891817741928415288) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 8560181053094384680996) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 95667712540696) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 1116998268757835840) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852597349) (lf 5460866824533992112136) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 9002857885863061717048) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 819740897712701468) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 828737104602660872) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772246187) (lf 7748299120674179547148) (lf 15772246187) (lf 15772246187)) (lf 3424567))) (node (node (node (lf 172037) (lf 3539315) (lf 172037) (lf 172037)) (node (lf 10846928735012479320070) (lf 136352327729216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59929625468941) (lf 1044925280483532836) (lf 59929625468941) (lf 59929625468941)) (node (lf 112434676557187077582389300) (lf 9002839851673342902292) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9887797112474035109892) (lf 9664102416) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131954281660560) (lf 1135012667535654964) (lf 131954281660560) (lf 131954281660560)) (node (lf 120410684874907) (lf 105015977672764) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 9002839861568947552294) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980840616371656237074) (lf 837753097467363352) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524816023607) (lf 138546787221576) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892455) (lf 9002677715489687502856) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 8560181066288524214332) (lf 3375377) (lf 3375377))) (node (node (lf 8043618171440365453450) (lf 9150449837458353291292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 1098953083654496264) (lf 516151) (lf 516151)) (node (lf 1135039063399416036) (lf 7453250294686092181516) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 12416508041) (lf 16912449612) (lf 12416508041) (lf 12416508041)) (node (lf 16107815056) (lf 1062954526560845862) (lf 16107815056) (lf 16107815056)) (node (lf 7986667575) (lf 8707809040083765051412) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 1134986279256490000) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286643) (lf 1135024762163740724) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718556701) (lf 1062958370959122502) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527037) (lf 8560181056392919564330) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3691175955) (lf 9150404799263056248856) (lf 3691175955) (lf 3691175955)) (node (lf 16711688377) (lf 138546787287116) (lf 16711688377) (lf 16711688377)) (node (lf 1908841) (lf 8560090965708674318344) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 1044943972181180486) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 11677368366) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 945860934504169484) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 8707709956493916209164) (lf 16040911055) (lf 16040911055)) (lf 3359055))) (node (node (node (lf 9740205143287027277828) (lf 12483584058) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 58827831894059) (lf 819750793317351470) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241820755) (lf 860288695843356722) (lf 6241820755) (lf 6241820755)) (node (lf 113643749955258445950943288) (lf 7305712384087305895972) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956877) (lf 1116971880478769168) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 9150666024534118629430) (lf 33538661720085) (lf 33538661720085)) (node (lf 13060808272824844976162) (lf 1062964973599031378) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 115457138689183988937637950) (lf 8560181060790966075442) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759285257) (lf 981868287690965016) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 105014501302310) (lf 138001260109995) (lf 138001260109995)) (node (lf 1117024664621465828) (lf 9002857859474782650376) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309863) (lf 1099005860212703324) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 13825065012) (lf 1269911) (lf 1269911)) (node (lf 1035945575865442498) (lf 801722103908155412) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177961) (lf 6567779561946705330196) (lf 16175177961) (lf 16175177961)) (lf 3539287))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (node (lf 1564815) (lf 16643981364) (lf 1564815) (lf 1564815)) (node (lf 4899528713) (lf 891817739512496148) (lf 4899528713) (lf 4899528713)) (node (lf 7852679251) (lf 738671708923527188) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268844169) (lf 14362632278) (lf 10268844169) (lf 10268844169)) (node (lf 1053944579064422562) (lf 1135002771930906670) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158293) (lf 909832140035276850) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 6936804524210208047140) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731940489) (lf 85772107743256) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025198314593337364) (lf 1135009369000837178) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1876131) (lf 127550328922204) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 9002956961756329164850) (lf 2023615) (lf 2023615))) (node (node (lf 10330428900450345598984) (lf 10469408796) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150620029082) (lf 860268901815189512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8255266891) (lf 8560235080896750436360) (lf 8255266891) (lf 8255266891)) (lf 3359023))) (node (node (node (lf 1335443) (lf 3260781) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 12482936890) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 860285396368900132) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16309182643) (lf 801722103706828820) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 684626313297985552) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 864793387331960884) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761433) (lf 105015709237304) (lf 1761433) (lf 1761433)) (node (lf 8255332443) (lf 9002956954059747770404) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161436819) (lf 10201137176) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418967) (lf 1116998268757901376) (lf 135801968418967) (lf 135801968418967)) (node (lf 7315693605) (lf 630578720796672008) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 909828285973217336) (lf 3350935) (lf 3350935))) (node (node (lf 6107127827) (lf 1134992876326256668) (lf 6107127827) (lf 6107127827)) (node (lf 139101174472891) (lf 909832137216704520) (lf 139101174472891) (lf 139101174472891)) (node (lf 68726792478797) (lf 6567779557548658819084) (lf 68726792478797) (lf 68726792478797)) (lf 3440955))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 14362001480) (lf 15503581351) (lf 15503581351)) (node (lf 13893198023) (lf 860280998456541222) (lf 13893198023) (lf 13893198023)) (node (lf 1135043461982863588) (lf 8560136008302017871892) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 702640716170477700) (lf 113259361976336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284424723) (lf 138546787188788) (lf 32439284424723) (lf 32439284424723)) (node (lf 137453652033690) (lf 1062952873400983612) (lf 137453652033690) (lf 137453652033690)) (node (lf 68727329366077) (lf 6789203553321033809962) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86321931657349) (lf 83568521281560) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023577) (lf 136347495596104) (lf 66524816023577) (lf 66524816023577)) (node (lf 6912794663) (lf 8560027915313891016712) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 9002920938456868274236) (lf 3522833) (lf 3522833))) (node (node (lf 51129505521677) (lf 963856087936237596) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564847) (lf 860278797688422412) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 6936804511016068513804) (lf 1957999) (lf 1957999)) (lf 3342661))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 1908901) (lf 138552290541646) (lf 1908901) (lf 1908901)) (node (lf 12470512453668972429395) (lf 860290894329774122) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16577880279) (lf 8707908119275567382548) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 864770298393133072) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834773) (lf 864791189650931766) (lf 33538661834773) (lf 33538661834773)) (node (lf 12839492372788570325020) (lf 111057050501194) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 139104597409980) (lf 6936804531906789441586) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 14429659287) (lf 8855301930079440338968) (lf 14429659287) (lf 14429659287)) (node (lf 33539064487979) (lf 1117012562409111628) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282160193960349040712) (lf 7748461248061741924360) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473695) (lf 9003074066341757288518) (lf 3473695) (lf 3473695))) (node (node (lf 103364630315148) (lf 113261375242286) (lf 103364630315148) (lf 103364630315148)) (node (lf 1459221260487196676) (lf 1044912086343999500) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 62129856946281) (lf 8707773006888699510796) (lf 62129856946281) (lf 62129856946281)) (lf 3162451)))) (node (node (node (node (lf 9518673074317735018500) (lf 3342685) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 4362346525) (lf 12214403126) (lf 4362346525) (lf 4362346525)) (node (lf 50033081294923) (lf 945860935041040404) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255332435) (lf 6789149498030877360148) (lf 8255332435) (lf 8255332435))) (node (node (lf 5033271307) (lf 16644595832) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 927837185985019950) (lf 1433647) (lf 1433647)) (node (lf 7852433429) (lf 1044940128856637490) (lf 7852433429) (lf 7852433429)) (node (lf 136905775456441) (lf 8707691955289546227748) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3422724115) (lf 702645109585575960) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508531) (lf 105558217130048) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990891) (lf 134148203995228) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 9003074055346641010738) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268893333) (lf 10469572636) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026805) (lf 860278797419986952) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846266603) (lf 1098953083654471688) (lf 16846266603) (lf 16846266603)) (lf 3162419))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069256880132) (lf 12885491776) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5167996941) (lf 891802892548751396) (lf 5167996941) (lf 5167996941)) (node (lf 68727329415221) (lf 6936804515414115024916) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15944059559941) (lf 702640710196887568) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433745) (lf 105557948629044) (lf 1433745) (lf 1433745)) (node (lf 1794139) (lf 1062954527768805432) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 9003056033251550101540) (lf 16980599019) (lf 16980599019))) (node (node (lf 46731190509587) (lf 117657945423896) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 9298276011418640646208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906709733) (lf 6567707497755597504520) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 9002956965054864048184) (lf 3293449) (lf 3293449))) (node (node (lf 12550643867) (lf 819740899725983772) (lf 12550643867) (lf 12550643867)) (node (lf 138551351550138) (lf 105012488011784) (lf 138551351550138) (lf 138551351550138)) (node (lf 13429734148749317144652) (lf 7453223273088327909388) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375425))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 16912449608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893165199) (lf 891817740720455718) (lf 13893165199) (lf 13893165199)) (node (lf 138554908754148) (lf 8707754996888236507156) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771571798148) (lf 138548129792016) (lf 85771571798148) (lf 85771571798148)) (node (lf 102816619585683) (lf 113255335444532) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605909) (lf 945864786217418822) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 9002812842170206535722) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83572884127876) (lf 1134990677303001112) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953526455) (lf 113255335444556) (lf 12953526455) (lf 12953526455)) (node (lf 15638257831) (lf 6789167505832317108232) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 1044938474623041596) (lf 3424537) (lf 3424537))) (node (node (lf 51131384569869) (lf 1080949679992766492) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 801717705861644300) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449731119) (lf 8560117989505461846028) (lf 7449731119) (lf 7449731119)) (lf 3293511))) (node (node (node (lf 40133852209159) (lf 13087473688) (lf 40133852209159) (lf 40133852209159)) (node (lf 1515657) (lf 16643981396) (lf 1515657) (lf 1515657)) (node (lf 12470512453668972421138) (lf 105014769713194) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16577650871) (lf 9002758795676143108132) (lf 16577650871) (lf 16577650871))) (node (node (lf 9346855575561) (lf 79169938063376) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 100060658991158) (lf 64324987412501) (lf 64324987412501)) (node (lf 843877) (lf 1062960569982378058) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 8707691962986127622194) (lf 1056863) (lf 1056863))) (node (node (lf 14429642887) (lf 83568521445400) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 981897974504915022) (lf 103916399648939) (lf 103916399648939)) (node (lf 136905372803303) (lf 9002839845076273135624) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 9003074068540780544074) (lf 3195173) (lf 3195173))) (node (node (lf 221207) (lf 136351119769646) (lf 221207) (lf 221207)) (node (lf 12027664488512367419398) (lf 1098955282677751820) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1657395039200723048) (lf 9002956940865608237068) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3293523)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (node (lf 12175256455500821782538) (lf 1044940126843371540) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16577896691) (lf 6936741465019331723284) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 5100863523) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 1116988373153185838) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134471) (lf 1098983324385181746) (lf 14430134471) (lf 14430134471)) (node (lf 16712114361) (lf 8560136017098110894116) (lf 16712114361) (lf 16712114361))) (node (node (lf 10134659219) (lf 8043483061248158040088) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 927847081589702720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929278100447367282850) (lf 1099005860212703327) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 846777891189915704) (lf 8657969217) (lf 8657969217))) (node (node (lf 12416393365) (lf 138548935098396) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860085) (lf 801715506838388744) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040943787) (lf 6567707499954620760076) (lf 16040943787) (lf 16040943787)) (lf 3391797))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (node (lf 7315628109) (lf 105014367060004) (lf 7315628109) (lf 7315628109)) (node (lf 68727329300533) (lf 828743701471100948) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 81000833945388945089052676) (lf 9150287701274697891856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1581201) (lf 981890277923356724) (lf 1581201) (lf 1581201)) (node (lf 104576584825608357357961242) (lf 891817742196850748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 6936777503711955402790) (lf 16846315707) (lf 16846315707))) (node (node (lf 46732801187861) (lf 138548666662936) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 119852807848008) (lf 31339772813337) (lf 31339772813337)) (node (lf 15906676901) (lf 7748299118475156291592) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 8707908139066776682552) (lf 3244301) (lf 3244301))) (node (node (lf 12550627467) (lf 864776895194464284) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 1062954524547579912) (lf 1564735) (lf 1564735)) (node (lf 139104396091627) (lf 9002749775282748817420) (lf 139104396091627) (lf 139104396091627)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 1515687) (lf 14630469708) (lf 1515687) (lf 1515687)) (node (lf 1974479) (lf 91265841201190) (lf 1974479) (lf 1974479)) (node (lf 8121147479) (lf 9002920916466635718676) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154239499) (lf 79169669464080) (lf 3154239499) (lf 3154239499)) (node (lf 1089971177395601554) (lf 131948912214068) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718605853) (lf 1044943978019749958) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 9002839863767970807850) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1677910035) (lf 819738700165857304) (lf 1677910035) (lf 1677910035)) (node (lf 16711622839) (lf 119852807913548) (lf 16711622839) (lf 16711622839)) (node (lf 16577781927) (lf 6789203534629336137736) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 9003056046445689634876) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 9298140883638609985564) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624304824) (lf 891789698409218060) (lf 106115624304824) (lf 106115624304824)) (node (lf 16175194287) (lf 7748479264659274694668) (lf 16175194287) (lf 16175194287)) (lf 3244363))) (node (node (node (lf 9740205138888510980100) (lf 11678277678) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936279761125512) (lf 136355548954736) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1089988771729391762) (lf 1062942977796333610) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306077753) (lf 9002776810074652622884) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224996691971784712) (lf 79170474967056) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339638464533) (lf 1116992771199696950) (lf 31339638464533) (lf 31339638464533)) (node (lf 942183) (lf 115455097012306) (lf 942183) (lf 942183)) (node (lf 974959) (lf 846774592655032370) (lf 974959) (lf 974959))) (node (node (lf 31337759301653) (lf 963853888912982040) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001394393259) (lf 105012488036360) (lf 138001394393259) (lf 138001394393259)) (node (lf 16175145189) (lf 846751502910849032) (lf 16175145189) (lf 16175145189)) (node (lf 3326245) (lf 9003056058540317540434) (lf 3326245) (lf 3326245))) (node (node (lf 778263) (lf 12885426228) (lf 778263) (lf 778263)) (node (lf 127008023109831) (lf 747678908379611156) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194345) (lf 8707908114877520871436) (lf 16175194345) (lf 16175194345)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 105565599039546) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 1098983322371915796) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 6936777493816350752788) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 684626311687372816) (lf 11476787339) (lf 11476787339)) (node (lf 16040452267) (lf 100061195714612) (lf 16040452267) (lf 16040452267)) (node (lf 14430036119) (lf 891813887665029176) (lf 14430036119) (lf 14430036119)) (node (lf 8389615731) (lf 9002902910864219226148) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013723795) (lf 10200973336) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 927847081992372288) (lf 135802102669491) (lf 135802102669491)) (node (lf 860261) (lf 6051162634893771505672) (lf 860261) (lf 860261)) (node (lf 3219847) (lf 891813887463702584) (lf 3219847) (lf 3219847))) (node (node (lf 1946378259) (lf 864776894657495068) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311901) (lf 860290892048072712) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224444023324234301610) (lf 666609716838957068) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522871))) (node (node (node (lf 303109) (lf 3178869) (lf 303109) (lf 303109)) (node (lf 10847144907794593103878) (lf 138551351017536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1062954526426628132) (lf 1695823) (lf 1695823)) (node (lf 112434528969722038816768052) (lf 7305757411287486660628) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9887797112474236461060) (lf 100065222246416) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1466419) (lf 5100863540) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 103360469106748) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 8560136018197622521894) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83418980840614172431630340) (lf 864774695634239512) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 113255335444552) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449944167) (lf 6567779555349635563528) (lf 7449944167) (lf 7449944167)) (node (lf 3408145) (lf 9002902924058358759484) (lf 3408145) (lf 3408145))) (node (node (lf 1286173) (lf 85767007830044) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 860268902083624972) (lf 516143) (lf 516143)) (node (lf 131957302051044) (lf 6789203536828359393292) (lf 131957302051044) (lf 131957302051044)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 15637880999) (lf 13825114190) (lf 15637880999) (lf 15637880999)) (node (lf 1728595) (lf 1062940778773078054) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 9002956945263654748180) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 7084369458605781860368) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579237) (lf 1135039055815114804) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718491165) (lf 1098987173548294214) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105000128748) (lf 7748542331546732412970) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 5838921751) (lf 837753099212242968) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184537) (lf 981902372551442508) (lf 136902151184537) (lf 136902151184537)) (node (lf 66528037642343) (lf 9002812823478508863496) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522845) (lf 1062958370959097926) (lf 3522845) (lf 3522845))) (node (node (lf 846763051944411276) (lf 100067235512366) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5704884297) (lf 945832893937762316) (lf 5704884297) (lf 5704884297)) (node (lf 16040911023) (lf 9002857861673805905932) (lf 16040911023) (lf 16040911023)) (lf 3408207))) (node (node (node (lf 84122371432583) (lf 12886237248) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994520702000933650442) (lf 837765192095268910) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327672045651) (lf 860290894866645042) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515448) (lf 801730899799851044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956877) (lf 927820693713305616) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299813) (lf 9298276005921082507318) (lf 64325524299813) (lf 64325524299813)) (node (lf 1892581) (lf 1062964968028889170) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 9002902918560800620594) (lf 2056439) (lf 2056439))) (node (node (lf 31338296188937) (lf 1080947480969510936) (lf 31338296188937) (lf 31338296188937)) (node (lf 138001260109979) (lf 127556167467103) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925227) (lf 891787499184635912) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 1099008059235991644) (lf 3326247) (lf 3326247))) (node (node (lf 1269903) (lf 688180) (lf 1269903) (lf 1269903)) (node (lf 963883583311200390) (lf 828743699524943892) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177961) (lf 6789140490831622602772) (lf 16175177961) (lf 16175177961)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3195229) (lf 90119) (lf 90119)) (node (lf 104463940632718) (lf 16912449588) (lf 104463940632718) (lf 104463940632718)) (node (lf 57729259986953) (lf 891794096455729172) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852679219) (lf 8560027921910960783380) (lf 7852679219) (lf 7852679219))) (node (node (lf 684626317392527492) (lf 14631067738) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053937981793255562) (lf 864786791067549742) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852499029) (lf 945860937054306354) (lf 7852499029) (lf 7852499029)) (node (lf 16712130805) (lf 7305739405685070168100) (lf 16712130805) (lf 16712130805))) (node (node (lf 1187981) (lf 702645108243398680) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 102260219150394) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 129755190755420) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 1098976173398655026) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345582600) (lf 100066027552796) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227824150619963546) (lf 666607518017028104) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8255266859) (lf 9002956938666584981512) (lf 8255266859) (lf 8255266859)) (lf 3457327))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 131953878499386) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 860288694903832612) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 8560090972305744085012) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 684626313834856464) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 102259413696564) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711868569) (lf 101161445851192) (lf 16711868569) (lf 16711868569)) (node (lf 8255332411) (lf 1062939679261425700) (lf 8255332411) (lf 8255332411))) (node (node (lf 7748434236364146507923) (lf 10201169944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1135012667535818816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 958565) (lf 8559919828922833928200) (lf 958565) (lf 958565)) (node (lf 3178761) (lf 8707773031077955321912) (lf 3178761) (lf 3178761))) (node (node (lf 6107389979) (lf 6863008536317934354460) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 909801897895477256) (lf 139100906021021) (lf 139100906021021)) (node (lf 68727060930637) (lf 6789140486433576091660) (lf 68727060930637) (lf 68727060930637)) (lf 3506491))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (node (lf 12282290311) (lf 14630469704) (lf 12282290311) (lf 12282290311)) (node (lf 16040714443) (lf 860285396503117862) (lf 16040714443) (lf 16040714443)) (node (lf 1135043461982863588) (lf 8707709960891962720276) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 79174300680324) (lf 9664364560) (lf 79174300680324) (lf 79174300680324)) (node (lf 63225878470707) (lf 5637767220) (lf 63225878470707) (lf 63225878470707)) (node (lf 137453651968154) (lf 1098983325056270396) (lf 137453651968154) (lf 137453651968154)) (node (lf 68727329235005) (lf 6936777505910978658346) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 702645114753925252) (lf 963853888912785432) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11511308769138242404404) (lf 138546787287112) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 16040927463) (lf 9002749773083725561864) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 945859282015502396) (lf 3277077) (lf 3277077))) (node (node (lf 33537050976269) (lf 981870486714155036) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 747674510333100044) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 7305739392490930634764) (lf 7584211023) (lf 7584211023)) (lf 3162439))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416491657) (lf 14362001492) (lf 12416491657) (lf 12416491657)) (node (lf 12470404365078758055954) (lf 891817740988891178) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16577880247) (lf 9003056024455457079316) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 864770298930003984) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299827) (lf 8855301946572114755638) (lf 64325524299827) (lf 64325524299827)) (node (lf 778331) (lf 1044946177043005514) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 7305739413381651562546) (lf 1056891) (lf 1056891))) (node (node (lf 12282159251) (lf 9150449835259330035736) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 1135026961187029068) (lf 32439015923739) (lf 32439015923739)) (node (lf 13282196222757368004680) (lf 828737104401334280) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490079) (lf 1044946171204436042) (lf 3490079) (lf 3490079))) (node (node (lf 270359) (lf 11677630510) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 1062954524816015372) (lf 1630279) (lf 1630279)) (node (lf 70926084186217) (lf 9002920912068589207564) (lf 70926084186217) (lf 70926084186217)) (lf 3195219)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 12214435894) (lf 2214797329) (lf 2214797329)) (node (lf 58829174317131) (lf 945837291984273428) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255332403) (lf 6936723450620822208532) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033287691) (lf 16912769148) (lf 5033287691) (lf 5033287691)) (node (lf 25841409253391) (lf 1080959575597318190) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 1044932977064927282) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 9002839860469435924516) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570207763) (lf 702645109854011416) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 105558754000960) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925315) (lf 1062977068226936936) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 7305757431078695960632) (lf 8658067521) (lf 8658067521))) (node (node (lf 10268893321) (lf 10469605404) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026781) (lf 747672311309844488) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906726091) (lf 8707908112678497615880) (lf 15906726091) (lf 15906726091)) (lf 3309875))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 12885524544) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625469003) (lf 909832139095752740) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727597867093) (lf 7305739396888977145876) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 42333143965709) (lf 6715317483540607893520) (lf 42333143965709) (lf 42333143965709)) (node (lf 1974447) (lf 105558217064500) (lf 1974447) (lf 1974447)) (node (lf 51133398278219) (lf 1062950674377728056) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 9003074047650059616292) (lf 16980599003) (lf 16980599003))) (node (node (lf 29139004497941) (lf 119856968712216) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 113254932774984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443580645) (lf 6789068426640514777096) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 1044936275599786040) (lf 3326217) (lf 3326217))) (node (node (lf 14698127515) (lf 8855256896282189807644) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730652) (lf 74773166784520) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13429788193594314408012) (lf 738667310877016076) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 1368229) (lf 13825065036) (lf 1368229) (lf 1368229)) (node (lf 16040714383) (lf 945860936248999974) (lf 16040714383) (lf 16040714383)) (node (lf 138555110105316) (lf 9002902902068126203924) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1171471) (lf 819734300642934800) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 1135020364117164084) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398294557) (lf 945864779774967878) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 6936804527508742930474) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85771907383428) (lf 6863008534118911098904) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115288719513) (lf 963883575726948428) (lf 106115288719513) (lf 106115288719513)) (node (lf 16040911047) (lf 7305676339897124077576) (lf 16040911047) (lf 16040911047)) (node (lf 3473689) (lf 1062952873400959036) (lf 3473689) (lf 3473689))) (node (node (lf 85835946946058649289785356) (lf 1116978477548601372) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 860288693293219852) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194347) (lf 8707691942095406694412) (lf 16175194347) (lf 16175194347)) (lf 3342663))) (node (node (node (lf 13745036271621) (lf 1116982327987077144) (lf 13745036271621) (lf 13745036271621)) (node (lf 1908921) (lf 16912449620) (lf 1908921) (lf 1908921)) (node (lf 133605361377491) (lf 93464864456746) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 6789167521225479897124) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 18143082815497) (lf 79170474934288) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538930286629) (lf 963870381587365942) (lf 33538930286629) (lf 33538930286629)) (node (lf 876645) (lf 1098989372571549770) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 9002839868166017318962) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 963853888912949272) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 8043744299713359953998) (lf 103916399648923) (lf 103916399648923)) (node (lf 16175145191) (lf 7305757404690416893960) (lf 16175145191) (lf 16175145191)) (node (lf 3227941) (lf 1044950569250947154) (lf 3227941) (lf 3227941))) (node (node (lf 221199) (lf 138550143057966) (lf 221199) (lf 221199)) (node (lf 12027736546106405347334) (lf 860277698713649172) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 132507192107241) (lf 1044912086343974924) (lf 132507192107241) (lf 132507192107241)) (lf 3342675)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 131953610063926) (lf 303139) (lf 303139)) (node (lf 12175328513094859710474) (lf 1044916484390510612) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16846332147) (lf 7453250299084138692628) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403029131) (lf 10939433032) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 837769590141796404) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16577650899) (lf 1098976173398679602) (lf 16577650899) (lf 16577650899)) (node (lf 16712016057) (lf 8707709969688055742500) (lf 16712016057) (lf 16712016057))) (node (node (lf 10403094675) (lf 8855139800492854706200) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 105558754033728) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876069) (lf 1099008064269221996) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 8560136028093227171896) (lf 3162371) (lf 3162371))) (node (node (lf 12416393353) (lf 6715398554930970476572) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 828737102455177224) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250187) (lf 6789068428839538032652) (lf 16846250187) (lf 16846250187)) (lf 3424565))) (node (node (node (lf 106501) (lf 3506545) (lf 106501) (lf 106501)) (node (lf 30239724199943) (lf 119859653066816) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241755149) (lf 90166329573412) (lf 6241755149) (lf 6241755149)) (node (lf 68727329169461) (lf 8560117993903508357140) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887797105876965343236) (lf 9297861653864642740240) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1974465) (lf 1080969471201902644) (lf 1974465) (lf 1974465)) (node (lf 104576584825608357357895706) (lf 891816086688284732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 9002812839971183280166) (lf 16846250203) (lf 16846250203))) (node (node (lf 83417800140907063963435012) (lf 783709901536215064) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 131948912148552) (lf 66524279136309) (lf 66524279136309)) (node (lf 16443547813) (lf 666607517815701512) (lf 16443547813) (lf 16443547813)) (node (lf 3293453) (lf 9003056044246666379320) (lf 3293453) (lf 3293453))) (node (node (lf 14698111115) (lf 864776895999770652) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 1062924286098661384) (lf 532543) (lf 532543)) (node (lf 139104396091621) (lf 6789149493632830849036) (lf 139104396091621) (lf 139104396091621)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 1368201) (lf 16107044940) (lf 1368201) (lf 1368201)) (node (lf 1695889) (lf 1044940128051331110) (lf 1695889) (lf 1695889)) (node (lf 8121147447) (lf 945837291782946836) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 79169937899536) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376418857106) (lf 138546787287092) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718556749) (lf 1044943972181205062) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067245757) (lf 8560136020396645777450) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691192343) (lf 819738700702728216) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297241) (lf 131948912214092) (lf 136901614297241) (lf 136901614297241)) (node (lf 15503777959) (lf 6936777487219280986120) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 909835982554611782) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186389) (lf 9298239962830412316700) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 909832137485139980) (lf 1630403) (lf 1630403)) (node (lf 16040943823) (lf 846753701934104588) (lf 16040943823) (lf 16040943823)) (lf 3260747))) (node (node (node (lf 9740205143286557491204) (lf 1335348) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 138554572243056) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 1098983323848310826) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621024313) (lf 6789203550022498926628) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1224996691971768328) (lf 963849490866470928) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325255864357) (lf 1080963973643927606) (lf 64325255864357) (lf 64325255864357)) (node (lf 942187) (lf 1044950575089516626) (lf 942187) (lf 942187)) (node (lf 974943) (lf 8560136024794692288562) (lf 974943) (lf 974943))) (node (node (lf 31337759301641) (lf 981868287690899480) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393243) (lf 105012756471820) (lf 138001394393243) (lf 138001394393243)) (node (lf 16712016101) (lf 8560136001704948105224) (lf 16712016101) (lf 16712016101)) (node (lf 3162407) (lf 9003074072938827055186) (lf 3162407) (lf 3162407))) (node (node (lf 778255) (lf 589876) (lf 778255) (lf 778255)) (node (lf 118211393151111) (lf 860280997248581652) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194345) (lf 9003056020057410568204) (lf 16175194345) (lf 16175194345)) (lf 3473751)))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 12482838586) (lf 1351843) (lf 1351843)) (node (lf 1053962173398212802) (lf 860278799299035172) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880243) (lf 7305712375291212873748) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 6715299469142098378768) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 1080963973643681844) (lf 11745419407) (lf 11745419407)) (node (lf 16577650839) (lf 909832140437930040) (lf 16577650839) (lf 16577650839)) (node (lf 8389615723) (lf 909817290856939556) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161207443) (lf 100065759117336) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 963875879145603136) (lf 135802102669463) (lf 135802102669463)) (node (lf 7047258149) (lf 6789032397843495747592) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 8560181064089500958776) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 85766739230748) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810909) (lf 846751503112175624) (lf 68723570810909) (lf 68723570810909)) (node (lf 1941613) (lf 8559955859918876213260) (lf 1941613) (lf 1941613)) (lf 3211577))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 622664) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339946054) (lf 1062939679261450276) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 112434676543674628493180980) (lf 7453331363877431509012) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 86321394720907) (lf 105562780467216) (lf 86321394720907) (lf 86321394720907)) (node (lf 32439284441139) (lf 113254932742196) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407790235) (lf 1044938474622804028) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 8707709970787567370278) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840616371454885892) (lf 83567715975192) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953542169) (lf 963883575726948424) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986815079) (lf 6789140484234552836104) (lf 7986815079) (lf 7986815079)) (node (lf 3440913) (lf 909830484996472892) (lf 3440913) (lf 3440913))) (node (node (lf 33537051025421) (lf 85767544700956) (lf 33537051025421) (lf 33537051025421)) (node (lf 1581247) (lf 666609717040283660) (lf 1581247) (lf 1581247)) (node (lf 138554573168874) (lf 6936777489418304241676) (lf 138554573168874) (lf 138554573168874)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 15637733513) (lf 117661569302606) (lf 15637733513) (lf 15637733513)) (node (lf 50033618231379) (lf 1098983323579875366) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 1044916484390486036) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 819734302656217104) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 837769591349788726) (lf 31339638579221) (lf 31339638579221)) (node (lf 12839492372788973043788) (lf 1098987168514957382) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1139548161054703804) (lf 909820589391822890) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268893331) (lf 864774696171208728) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 1080981565829988428) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642341) (lf 6936804508817045258248) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359007) (lf 1098987168514932806) (lf 3359007) (lf 3359007))) (node (node (lf 86321998758028) (lf 105564793733166) (lf 86321998758028) (lf 86321998758028)) (node (lf 1459221260487196744) (lf 105012756447244) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 16040714415) (lf 8560181039900245147660) (lf 16040714415) (lf 16040714415)) (lf 3440975))) (node (node (node (lf 10268778631) (lf 1335372) (lf 10268778631) (lf 10268778631)) (node (lf 10994736874783047434250) (lf 864786790262145070) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995624981) (lf 846774592856358962) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872496543863466164280) (lf 8560090981101837107236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956873) (lf 1116971880478834704) (lf 9731956873) (lf 9731956873)) (node (lf 64325524299797) (lf 864793387868880954) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925349) (lf 1098993770618060882) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 7748542335944778924082) (lf 2056431) (lf 2056431))) (node (node (lf 10330320810210796666888) (lf 1116976278525345816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260044443) (lf 134153237332063) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315742795) (lf 8707754990291166740488) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 9003074085033454960744) (lf 3162411) (lf 3162411))) (node (node (lf 1564827) (lf 14362001460) (lf 1564827) (lf 1564827)) (node (lf 1035941177349128326) (lf 860288693830090772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974509) (lf 6936714443421567451156) (lf 1974509) (lf 1974509)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p32573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6480a4fe58a4a3f927f4c05b1fd140461dc9010a0430f6481042a9878a0aa2141c22305050a1e1118286850b088c142442787b2109a210c3d90841107e1ec841e8c9f0894327432987860ca2196c3c306590cbe1e1832e88e30f6c238438987820e221c1c3c107050e061e08380849b0884126428984460a22168c22505a10b5611282d488f30f6c23c447387b611ca200c3d708010c9e1e1832686570f0c19542d9844a0b62169c22505a50b5e11282d68517088c14543ff87ae0ffa1fdc3d707f50ff61eb83fc88470f64211442587b2109223bc3db08ed3e461ec8f90a0b3088c82c500f844a403a7e8c3c31fa11d36426874c8ec31d840fc509583ae081a849c03b07c5424628486468ff320443fc479b909a1e6a847c10d1451423614d809d050d15562aa854d0d31422e0db8150a113089435886ab05b1421e07180df004d421635786e088eb0f6c23a5083841a0e3c840c19f03a11d763dc875ca0ff069c354845f096941f63588382a0f717442e78514a0f30f0c0b18326909721344254d37a0f234dc0e581cd1a3534de69b81c71a4941e66988d21039235d26f3c42b0872379a7b8ce6309063dc2822c6fd0db928a601d813d208a0f8a23ac62508e9264e5148992a0ef39242418f4a88eb049423a4a2994760e3c5145075808a3ed21c2c3c1070941ce0fd8198a0e30664837c1fb03c141b608d84768aa315542a8870885930874164506b87b6046c23a506989063d1a833c6b1070941968328e0308f63812832c48909063a8a831c3db08e9418603b8fad903e1cb6407872c8f0b3eb43c2505f81a20a5a1c3c3c1070d41761e086b1070d416e0d681e2a0b3166c0528288a0af1c2c31886cc8467087c29b823292b7256c6f250558a3a159a2ecc5dd0bb214526f2c21b01160a02550caa11bca10ac6f84de588522a826f0c4090a3a0f8a55cc447084d2a866f284351bc1256e7d487309297256c4a58ab915320d145504ab986720cf455c494b92b6252c49c833b1279414e38686cca0a300dc825504f8782185c30d8382a09b086c0498280a093087c824504b8a460f923bfc4390a46160410d808b006e0a043bf83e48f87203c3e14749901e1d222fbc5f70e1141260238232a08f14cc36d8646a08b1f143a5c7ab0e95360e6c184811b1934a621a84371a51410e28385090d79410627f85010d7940fe09a81d087ab0efc1ea503d8b920ef40688294905f215c42c882ea0771c3c1e650398a4200bc80050378a421b142d85035a0461c22819c09304fd1e36429878ca063049423c431387760c4a817c7290f7940b601883e0a057026c2105029835e06ac210502790c21e123abc8590ead40967d687daa0471ab43558514819b164c2f040c98192004406650218136108a80fc5970846107c01086b30a2940760f780f2a0371abc3715019834212da80bc5c90bd9405604d8424a02714b42c785bca0231aa40d38368a01f189409282d4a01b185428a865f0c95402e176848d021a04fa117c51f045d40262a2805307e1401e7c4900580ea400e3b6872990aa1ca2800c21705fa08c27ffc03f1ffb04140624ffb82323fe602281db029d3fde08380c69feb085c3b587bb103608bc1f186330acd3fce35887089fe3208c3b74fef81d601d27f6c6c3087616c27f5c7190f753fa628184fd07fd3f9e361848b0c7d3f9610b803504613f8e2bf85ac9fab00fc7ea4fe18b0216b27efc0c31fbb07541034fdb86e6081a7ecc3e10b623f5e3df8823908a208a7eac103018d3f3e362863e8eff3f3c3bf47238f861c8c7e9c7731f111c7e38f883f0c7d3f46336816f06553f2604b8fc88fa31f447e7c8530f753f36083845a9f971f44429876a845b00dc10d852b04593f2600c8011012a04140438189040d3f1e293803b091a0f927e2c485021e04fa7e1c529060208c27e0c6cd01ea215c42c873c9f7f1dc43a3c82b0e8d3ef63e888530e611a1634287089f77056432a81851f731a047dbc7511022213a0a8c6af0989052e0a8801302953ed604c80c29f6715ec7d8c68b0e1116ce1ec8fb08b5f16cc27785ae885f15fc21785b09f63166c05284229f57045c08a82068eef3eac3bb4f978bbe114a3bec2251f2d1c96392877c8f9b203c3e64faf8df617b442f8fad90c220b23e3c8530fa11c6638c87c69f57214c40d4fa990a61dfa7d3c165040d1fae38f87ea903b15041f7471d8e3a20723e4c71d0f913e9638685ec8ef321543bc4fa38232053a3c0c77910aa1e027d0c8530eed3e7e10f82328e83046c0a745c3906a1d020b4c16902da009a2dfc5c309fe16fa7cec16b02ce009a7cdc16102be009a7ccc6af15d306bc262496781a203d21e7c3b7079d193e08c82d48c93193c280864892b7256c4b38343066e25424b3c95b15d20cd44b3495b86820ccc19f895a9f2f046430d82d49f2b07ec0f14f93886e10b47924f91835606bc2124f8f885a10e47934f8d83fa078a7c5c48708f63cb26ebcdd71bb610dc7a74dd7887210d46eb4f89842e08b27c2cf871f123e126dfcdbf1b520bac6ee4f899f123a6416e8ef89f0f3e1c17982db05de3a0a7c4c2e105ee39e27c2cf851f0f3e1c17382fd1ced3e1e74782e31ddd3e167428ee505d63c6a7c1c05d00c2081a7c0c045029d00ce0198f81005600bc6c94f81806634ac01a8d1a806700b401980391a39) (ReplayFast.packedGroup 6 0x186c31e8c5ea3430f041e1810b021a0b44623519f8c3241b28cec5c90bd5466e1cd884487730ee4351881495ff2bfc5568391154d2bfe1ca839b15fd46663cc87aca32f1c5485cc213217143e631190f883a702bc10581d2a32b195433c50fb81ae43ea8c9c02f0a520bdc8c8c077231f400c118518d83721aec262408181b2036c013407d835606a4040807d004d462e84f83d0a313067c8c3c6a306d14616335832e862b196c0ae8314a307056432a8490a3031e6c3d2517f8eea1da28bec52b07c51d664198758a2f705bc25051798caa19f250ac15702b228527b4caa1085a10e47b4411f8246047c10351778b4e29e28bac041029145ce108839b0e1e0cfc1e65171878206b4103516f835a0e1a889c071222545b612082a8a27f057489f516b8af609d28b4d1431f09459e2c88286a20b0e9c8825165835a419a8b1c33311c1458630d864aa2bf06540c98274a2bb0684267903ea2172054885501d84161d0c3ad901ca2b71d940795159807e030a883c20b025e01c48838186a29b45340d982d0a2af14cc3235155809e08fa8a9c07103094536807914d05a545462cc8288a29f04bc10481d0a27744ec0e8514d8c4613128a5c041010d45260b38326a28f0afc8085145857e0da28a1c11905a145060d681e0a27f196c18950dd8036051a3efd0dd0fbd1d8e3b187e2a27b06cc103513b8eb61e9a89cc74d0ebd44de0ca814aa26b013c2a18ff4a2670ee43d1872106d2054c15e832aa2631c7427d512f816e431e39c87c48f070a04027800d0f0504ae09590c6a25b1c743de512b8e021b8a894c041200e009a893c74d0f620f42892c1930295448e27f850d0c95448615c85be8087010c29a8f9ea1d343a4220511f8a5e192a88ec3cf03a6446e3ad87b4a233034c0795117a1aa0f8a1b5c19f06d544560d481ab004d0dae1cb836aa227055c0c25111835e078a887c61920d51d962e18764a21b409422047dd8ffe1f72885c82d0bd544261ac83d4a20f436407a5105835a4172881c6fd0dc544062d890ff8e7220a2332c6650e1143f620690fb8b9a110287cc61f0e1143de2e68294a1eb01247cf50f38ace43c638e876ca1df00dc05d50ed8d621b8a7f3c0d10b923f9a875c19f071e074a858c39d216143a682880f2a1cf0344079436b8d460daa872c59105091b3e38783cf0d9e438e41d87aea1c31abc85750df828a050c01350dd8fea124a86dc07101e942de2e48715216d43663a6873e83df07bc85c50d7846243563ba87c4a1a7409c39d50d184020662867c6a9081a12da866cf9d0659432e06b8442a1933f7c07944c98d761322863c19d03a1431632d815d0925430e0b1832aa13b171c84e50c181a6110c20385eca17f140416a50bd81a242e285dc045018942e61e7909f01e542de851885da12e17aa42dc5a70e1a13740d086a1081a1b3c42d84b68eab1ff43aa47618eae1d823aec75d10b940ce0e9903301e542d60b1832ca03b40740e950b382b20612858c70f079d42be0d784c6a15b171c22050ab8aae100242dc7ab10b542a62928fe5214f3fc42d850a5a04e0a52401c1b90d76131a3a9c7531005428e10690a18e2a0f3a84fc7430f6942760698440a13720cc2f650998d5e131a84bc7b7107141fe3a887b4a0bf3f7c07a50518fb61cea81dc5cd052d40ce2e18758a03f1fac3e050198d4212d2805c7c30ecd401e02a8057040d3fd600687669fdb07e440b4fe781e617ac7efc74510713f0e35088349bc3034c07a4ab9824a189416b4967801e006c0a748678a4e3fd2432c0451fbd218e1ec8ab890c300bc803485f8a423f9a42cc5211fd9215e273907e90ab10e4828485380623782426c3bd20bd21161db903a907f1624819483589ce4062408c0391f8508be10b822e901f0f6480f48018076402a114c21704510f461db83d0852b0ef414a428184360a0213fc21b04fd1ee61098966862b0eec18a423f843208fa11ec219047908ee10c823a852f0ef414b4293877a0a4a18bc3bb062d08ae10b822a84fb086c13e4231842e08c2165c21d05950f361db83cc87970edc1e543c9876e0f2225bc4e7096d110627584408ec71ee43b147b78f721eda3cec7b90f391e2e3dc878a8ea71ee43a947458f721d120fcc81103f11d6e408875a8fc320443f047ab902220023a1c8110e851d4640887508eeb1eac3ba47398f561ce2397c7ab0e5d1e463d58790801b203c0064737901e1cda3f6c80f0fd920ce41a88328f0f20d43c34797909a1e5a3fac84d0fe920ee42c88568fff21643ff479590b21e5240ac86110291c8643087208ffb21843fe47f190c21fc23edc8610fb51e8e43087a28f3321843cc482b905620fa405c82b10151ea641587a88f4320ac3d04809908a20223eac8450fa91cd642287348f3f21543cf481390a6204a38bc8530e2d1f9642987e48df7218c37d481990ce1bea40bc8650df5205642f86fa8c2720ec30944fb902a13ea409c81309f51da640c84fa8ecf205c27d41f98ece07e23b2c76503f11d8e3b481f88ebf1d8c0fc47218ebe07e2006c72100191c6e38d800c8e2f1c5c006436987720da21b5c3b906d512d627384b4892313a4248449389d2124a21fc4eb087d110e2758442a11b088c846507d878241f2833c3c120cd41b61ed906ca09b1624826502987b240a2815c3d9205540c63129030a02b)) (q (ReplayFast.packedGroup 6 0x2de461e85e507e230ba2f2c0310a82101c028821d085615fc1f087bb0f8a1ef438c88130e5e47ea1f8c03116f215042038051043a0ed48fe8c230b02481c40f87670aca159c308860f0c161c442f288170ff248141f087bb0f8a1c6439783f1230601da903c4070f8640b4902c4351869207601884070ee61f0c816843908562072874d203080e43a48165203805e15042038051078a0efc3e287bd0e5e1c7403a856501d6178c15d50e9805e43a43918852a4031dd47c450e9805e480421c842b1f1220762a0840700a21dac3b9876d0e321cb438e881d00ee01d42b2820f01a6179487452018a82101c02892010e320fc42478d07091211ec60c910f19f548060178541080e01441e183bf0e4e1dac40d8077045e159c0b983430ce20d8465651fd87820f14629c59b014a0a2a5bfc3c1076a0f1466e8b7f1882345c01e840900a215048fe8c7723fe40b421c842b17d633bc04d8c52a3ff0f0c1df87c50f7a1cbc3ba871d00ee08bc2b38173068619c41b08cb0a3fb1504028821d0b023e243b587730eda1c64409872d23f71c7440e83f10c22183c30580770aca159c2e391830e221fe440b51f9805e0bac11751f58a8247d28fbd1a710bd47d638c8813103a16242c0843d084633aa898d1310acd47ce2c08812a3e31d2409f51ef8b12105a8f6c97923cf479c57a51eb8e2e1dac11851e98a0e108a8f3c339067a2c6a879c51f21e608ba801d0031f111c6e3e4871aa35b043417491aca3cb10f407585e308b5478e1e183c523c3155c032824ca3bf00e417a817b235947762c79014a3b7021c00c80c4a3b30f141df85ff23af041c15d51d58eea08c288dd11b03a1474e04691d18ee61cdc05d51cf888a16ca1f5c54107d5473624a91cb80b610028e4c0930b1210628e3c08d017547162fe85bea3870e5c50e463b8ee220ac31d51c18c3219128dac3c10786312e092862505b1312641185aa988f315c05b4c458c020aea60fc3c1078a46c25f9ca3b067228625e2c3c1078a43925c6c1db075501b66228bf3178a312c623806d183e080c1318261171a0664624817b12392f166228bc500da307c1e081ff077e46cc8da870118bf412429b86dc988f0f041e18c46978b2fcc0368c1f07820f0c8df8c4b178a311e17f82e518be311c8dcc61b05a52f160368c1f23762f145f991bf1896071c0ff81dd077e46e44ce51bfa37646f61e081ff077e46d28dcc06d183e46ec0ff8c4b237207744c251bb8a6a41228dcc3c1236f0e3c4f94c5b87820efc1d54c45a36e0f0c1e09143188e01b460f80490e020f141df8f9f09fe14d41428c5b188a46e436e83aca373167c62f87010782312c36f82e70d8a0d9455551b780da307c8d1c049046543ae04580ba98af1cd43b74c538b360a2a036d1a3188e01b41748bf305ba31241758c5f189f0f0c1df819506cf1a541b0406d80da09bc03691a3188e0f0c1df8c570a3e00f411787730ee21d2439687c31056314c2048b8d032e0d84338869518be181c31e848d09022fcc1b38c4e98a70f041e183bf07c60f845568a9b154e0b148758c5f090e314a875c33107860efc3138695140a0d84389865702e6065c0ca867d171a2fcc427807b026e12243ad8213015e43aa8dac1df075546ce1e083bf075946c604c8282a35f158450251ad827a3efc11751ab8ce20d828d0c4070a8201441f85193807204f48afcfbf046124de201854120a901b649b8bf3007a14ac11887730e9201b40b991a1027a12246294c4d878a0efc15d4937807a14ac118876b0f1a01b462491a3188e089c1df915f126e317c348852f140a192c3018619189e044c164833b156211ec6294937844e01b48d18c470a5600f4118876b0ee61f0c0c98b8d22be1e340b98c49126e101462686010952152c502857b0a02181c1df8b7b189e044c24082c906762ac25bdc49520d524de01e852b07c6464c240804d00a2313c6268765892a05d62a5840080db31241e183bf129601b4348817486cf0104185c11b029905d6624803d2346311c1138c5704ea147c117876b0ee61db43c687490e3a0ee45f991a100d20f0c1df894b0ce22dec1e083b5078a04240ba893d127224ec49b889d026e0c2c068821301ea067c3b2417587820ed41e183c502ea05e41b38339152e29ec16488cf09ea1a9c30580d101ea158c39d85c90e2a20521b3c3c1076a0f141df8a7f154a234c06880f50e76409c3908367052546a61e183bf153624fc19c8aac877301040a6830d80360356084808680db00f46248c5f07860efc4a587050d320ee48d48bf30af2468c62386070a5219c4118876b0ee220ac31e863b00da01040a684810236313a036c6bf1892468c623821716f60f041e183bf171a01b454b8a9907220eb4625406d87820ed41e283bf061a0ce453f8aa5155a2adc16286a300da172438686fb0e2e1e1c06a829687730f0c1df894b0af2468c62386070a5219c45bd83c1076a0f1449e8939127624dc4a4830d0b921c541388b8d005e08c43b8882b0c761a8c1c883b90df61eb43c383cf03d20a5a8d4c3c3077e252c8d18c470c0e14a4338803904621dc4415848d0c79468e1e083c3077e0b4c168900f2286186c0858c4f17e6317c2428301007214a411887730ee21d24415813d234605cc3388361129631228d3c82b0ee1469636d83aca3470f041e182d30c06) (ReplayFast.packedGroup 6 0xf0c1e2830105a20b4c085801f0c06143430d828b17d631dc67f84831f1248de03682190ed61f94409846b0b0216242568d1723ba33ba91ac3c1078a16449065233820e313242cc58110b148c67f885aca40316b49008828a45f03ac626522d80ea3eb42b24ce78b0215fc63891fd19cd48ae0188037170148a65e491fd17ad489e2a08564a44b016465a52238c32418a910c2f706022ffa86ac33911790fc611890d507c101b6036825907e1487e01e803117114876570833d1621486e286828aa4331a442bd5215821e0f041e191b505b2186c67f5213821a043c61291b51861484617b8230a41f00c41f1902f00e9482e2fd857a87e301b412783f0a41300c43e287bd0e5e1c7403b833d20a9481e338894aa4070cf41a28a0aa3ff100c2048ba0a3f7141c2e043f187e247d628e852b18710fc61f8806c8ebf1e6c3af51e3881241528d4c71d0ac543a608987168c7314cc31c508f89fa141c2de4fb787820f0c08c82d899bb041465ac0410326021a40ecfb703011d9e8ce8785109916962c79020881f14342e043f187e216942078767103a12a41f8840f0b4a1d9c40e869507e2103c2d291e3185630e420191a9184d20762d2853323c630ac61c8403242630941e083c3078a192c32485090a1a1b6c1268c29003220741458c228ecf478c6158c390806484c61283c3077e31048478a050cea309c1b08173032a32d45f7440f87e216948f183c30e0a0f14207876719aa337401e90e90ce21a6412d8ba1081208c43b9876d0f861c7442990550902123429d8ccd180a093408d8195001e0532874d1e3242632041e183bf140a19d464d825b06c206545d08173180a102465a4767a4261d9c6898c8d211e43a40b9803d04621dcc3a4872d0f8647d42028bb103263054246810d027947d60b983e3091a30540c98cd1176143a61e183bf12960d84654508f8e0a095434c4cb5891a423a3b3ccb504b643a4338803d0ece08c2874c403007a0f0c1df836102e608c43b9872d0f860f8c6688bb9091a06545c24cd180a201da65ac403007a0f0c38283bf0d32281412b8cb500a208c43b9872d0f8601dc4298173129632c42438ca4996b2ee433a8b98990f1a645bfc67514092a9e0b983668b4700e40bd9190881f189c1f885a50b46103c553840516fe321c5e28c70990f20743148cc096ff1014028803d0a660f0c1df823124061dcc3b688530e5a1c7403b893702e619c41b0864b12961864652847b19452a9e31385a30b4a478c66a8409178a319c8f1881d0c5232d240ec3c106ca2a9a207d1e3103a103c5bf481d84ae2ec2207c40321d200f429982170e0207fc1e183c504621dac3b9876d0e321f0c38e83e1126e19c432585090c06143430c824d10261314026801900b20fbc212840f174918e62dc860f8a1a191a2d2d21323c60f0c1df85a5187230ac61284030c1e309c12d8b890062014440e8c410c0e0b9c61491b30d7e30d424383e30f8a1f04397882b00ee18e456fc173235520762d29213184a183c6138c4f17de0b9461486298db646ca307c3c1077e0b8416d8c41234a30a22d2c5a50b460b8c17482dd0c1e20748d9862890cf003c00d814c903b1b6c314cc99189e300a307c03d23c633746898cc7183a32c42a0840304b62ee402891ff07c244dc0ed8d0b086e2faa2f2c6db0c99168e90991e3192a4844646803d1f12100c29987730eda1f0c38e83e3126e19c43258619190e11ec64443f187e2168c90985e518720bac64645e5a426478c2d28c2b187a309430385e48b4b484c17582f704aa31ea2d1c3f123c61694303920b0b4630ac66c860f23c6336456f8cd1241216048fe8c668b47482c2d18c3d007a18a45da825b195a08c433a87678eda1c7449b4629807a100c90183e3090e341a2d1d20b0c0e168c2f2c25717122de42a0821d076a179461791fd1846160490387668b4b0fc42d28c391a1e323401e91b519ee120411887730f8647ec82545a5a3c618a46158c8119b2085c01e91b5199a181424082310ed61dcc3b887c31056214c825863f21d216944094629880620748da8629187a33ec01e8481222e08c2314d1b5080615041e083c3078a168c6188605090218a412685070a120b6400f811905162fbc611803b0436160480583e28c53100c1e083c3078a013400c801b00b20b645c4850d10a60a2c3dd8c23043647d22d1c03d042e100c2a0823110ce1dcc3b687c30e3a0f8c1f089370aca18a42d1881287e30fc490a920ea42f01440bd8076903b478c6408c25192200f440e822ea42b478c9089213184a324401e8f89103b207412b8b92a4270f041e183c505a60b44284801b049948461e083c3190246e466e520f87820f0c68991b919190fc61f8920b9872343c12b920b1761483604c828aa417478c66a8405007a3e243b987c3205a47ee21a8d02902f022c05b43f187e2205c8fd82571769482612b8ba4a40b1c742b251fb807a478c12b8ba108063e243b987c307c210d45d64cd1807a43a410e91fa95bf00f4874821d085615fc6688adf23f748043b450e9a3c60f0c1e2853b0a82093402c8ba099a310ac01e91e304621dcc3e183e108062dfe12b8ba095bf0f041e182c305822b7a40bc3f104ae2e221f8d1e316fe0fc4615860f19b11fe639183e08c1f102401e91e31f121dcc3e1902d086a33421f8c3b521d2))) (q (q (ReplayFast.packedGroup 6 0x48d46364a299a2e32b467d8c730c321a54514920c952f31b48fe920d19de327c27f850d14fb1a543254a2989fe192a468c6950c91214660f8bf68f230b8c1e0830f86ca27ca0e1c17306be04dc50281c3171904e63db88508223023c6128bc11556309c09c811117de488461482e5021a01b41e083c3078a0efc60f8c2306ca29f454b823904de09b48fa8c39171210244298a290f7a05cc38e8361059719c42b34111811e2aac09c8c29184e309408882e71f9d04460478aab184e309408886071f9d044609c8c29011e30945e08aab184e307c611836504de47d403683c5078229f41e18a97061e08e414783bf154a2f045bc8219076a47640838c3d11a21604109915b02220b2c3c88768971b1c4c33e8851154f1edc1e848418e260f421d7c39d145504e60478c251556309c1d78c31178247c41e083bf075a0eac0ed8f9917de30d409c8c3d0db647746208c2f05da1d1e2578ad282731c042cf81390db90ebe5e08b8d178247c40868747108204e4620860705da0eba09cc03b021a47c41e083c3077e0eb41d5923b037a1f143a58aa702711d1e01d83c1077e1d243e1874718820eb491dc6db186a30f442fc43520951d1e1e083bf100206f41d543af8a4e00ec1e083bf0c7e1afc1d781bd027e30d43a3885f0f8230f41f183e5085216fc61785fb0136163c61c84230806111461551f1a3e2120c2408bef1f9f313c6204aab97823f3c5555221891230d27e7cc251f9e30a416d806d061248561e189f09f9f3f3c8f8cc31186a12245c6cbef008a2e327e7c47b1869183e27f860e93370f041e183bf152e2a641c7899a971b076c3a04aab984a2f045558bef1f9e0f041df82db171a30a27e7c06d06120f0c54e4aab984a01b418483c305be2a72392c7250f89104608291da811f023c2088fcf15562f027e2c44508b52aae8da83c107860efc168914305a6004c085801f0c362aac1d68c3117de120c38083c1077e0eac7cc8c350dba47746178a69895e29a2555cc4118622fbc241803b0c0630a417f8fc51556103c61e4fc58d7e18fc42080cb0e9206f47e24fcf87820f0c67fc2d105a633de00985011f3d2aae246803b07820efc17f86c51f9e2aac55d8841071e47c2651cfa104792dde33a89928823149c04783c1078614748dc8c4104ca344a047c52b082248fc91d8ca3248a48fc208923b19462ef48da8bdb0906043c5bb803d06021814118808f0ee61dc43a4882b2499328e8da9221194633dc67f83010906043c5be803d0462023c3b98749027a04fc0b9817b037a476c5d84cff9f76344a651d1b51946120c2468fbb19fd328e01e91b504de485418082310ee61d2406481bd1f8a0504651817302f62ea401f8087249f00640635215807a485492782310ee61d2409f9255837a03228edc03f23b5494e0099251803e0312927c3c107860bd4169861b196149261f28fd70b59488660a922104de2ffa920c01f0026031a910d1b507820f0c8dc8331181a00f460e9221090208c43b987c307ca490460c9247886a304291dd23f2476041c5de523b80da491c075803d082246d417a82310ee61dc43a4872d1056490c924924f2476120c0818ba8a47701b401e80eb05ea08c43b9872d24861d2491d52158216485291dc2f5007a040c8da83c107862ea45dc810f0c3604fc16c81bd2475493e8da848d02062ea40878605249b04f431e83c3077e492e19e834515c94926036803d01d60bd411887730e5a490c5f182711701491e01e923f082246d40838b7717b62ef404792459f762faa047c301011d482e296920a9f770f041e191b8811f08c43028485021e01b410c83b50ed61dcc3b887e50e9220ac234846b1f8a04f431e863f0caa056435084d50342082438586811f76213c02787ab03f21c5c04784b6a487013c0bd8072a4830f141df85fd05753f3e24286051f9d48fe1e083c32285475611c827b102516ae2c085aa90874754421440f8a02103a906c3c1078a483291ec06d247308d413a52378c0215ea208c3c10786450c208483580b633723a9c6750c7910468da83c1078610446068bbd0ea6120441a4ffd80da156c635c23500d209d23a9c03d00da150c1e183bf0ea62e14027840910a61eec3e287bd1f421cbc3ba871d047e01dc1179055066e05cc338836117fd1d4e1e083c30ea620d68dc8c1c8ea746d460683c10786181441a922105a2006c01f81050ea520d601f803d045e1dcc3b887c310560f8c31e84030cea30145ff810500b61d4e0cb8086882300f40368543236a08641e083c3247208bc3b587730ee21d243e1882b18d612347e3885307c6100c7fe84111752333401f810500b6021c0b98197027a328c085867505b2180c31e44118fca043c3028fc5027a204c234846b0c7a18fc104815908221a8426988350cea1d4c0c24ffd8fca01b410c8bdb17022f4c087860500b6204c234846b091e10441fe844517ad31ae01e822f0ee61f0c3a491b507820f0c6358bdb17d6043c241861b10a604f416c8b8102e60c36009830c98d700f411787730f861d2491b8c1f236a0f041e18c6b18ee043c241861b027e214c16c81bd1722004c00f8ffca46f00f411791b507820f0c91b91b919fd48de3b9874900da150c1e083c3021e120c09f81bd246e0b6491dc013003e041c06252378c06186c91b5239807a01b42a191b50782) (ReplayFast.packedGroup 6 0x1ecc3a187e11066430407a45d78bae1452956c0d30b8e110a7e7c03d1f9d4aae04c8288a5531bfc36e52a78c0e0b22952c40321254a8e0879192a2bf00e48af52a183b641d231ec5330b2218f294fc2f50461411e29990470db614342dd4a7d8a6e29f290bc02d242d477e28f82f523be00242d1463d8db616ea242c4850c794a760ed814aa5371efc41185a8a5333e84393529782324a56022814ca527026414345e58a661792948c72f0f9d29a623d8a68a32300bc0279190a51f14cc325528da25a0f7a8f9c21b0a3247ca85fc119217e43d2945c33f030241fc1e652898bfe16fa05dc1cd017544b6896905490b3121c42c8fd710a94a1e00f814690c3013c4305285857609541545283881240b25bfc2f316fd48262049208a503150c2b247638b220a220e2c763088102d621b8037038a03bc05a527f896612c47f6527d8b2216ea93dc0351f1149e6257846aa4ef046416b50c7a1d6431c82543ef80a615141f75275837a052a38fc71f0f8147ee27e91faa4e710b41f24fcf9f9e0f9209ec13d0f8949c608c926f8c360b5a936c537209149ae1b683aa933700f44cd5269a4be468c36e5267886e0f92932c1190299498e30d864ca1ef035c87b4ff5821e18147fa526187a2426e84d87b2a1c7438c3665031823611ca1edc3db2061497e29a90f4a4bb163c20f511d80b60ff20f7c4dd015e082c386839d03de447292dc65502b21c4c1a283d10f621d343fa884b030a124c2038680a4b31aec0dc8386a4af15fc924c523249142ae03290aaa49b44b42b25247823e418a922c053047934f669e82eb05da34aa69ecd2d060234f291dc54b07fd3f4e28682888fdb1cdc7e9478f8fda1e3a91ac3d30759488635784c0a41b16442de51fd8a3e3e228f8c5ff0b7947ae2c78422a3cb166c21251a58afe10cc20b91a523a9475e21e8416a3ab023421980b6a35b064410351a5a3ca16b28bdc543009e08f286bc36d05ad3ff61d382d6882f02342bf84169fb31504203805107dd342e2c08de499e7150c8aa4c5b8a82101c2b3474b88ae0ffa20bc433082d04f63a5813c982310e41f04c0d8cda45ea5e9c4ff09fa11141ff8bbd8032108a3bcc3a720b509e65e5827905ba2ef23a3d01f07c909e65ef852b007a01b43a3922904f22f6c30c8c4f16f62f3c5e983090a8a014c118823f0ef21db213cc47b022609e23a3cbdf0e0207fc20584c7233e2f6c23d8746977b313c5e74a298a5608aa3c8c713079a1da609c867c838714a4303823105921e343b5413f83860444047813f177a1e440478bcb14522f2408682e90a5600f41e083c3078a2a745548a83058e08c43b587750ed128a608682e90f2209e603683c107860f1454e8aa904f22a0a3c8c48917bd04fe09f8a29027e1e4462d8c110912121c23d8c15183a32246064c11827e1e4462d8c11090612346858d0319e6322629786190d22192a62dcc5b182201b41e1848708f63074606861919122ffc1848a0d07ba283a644c52b007a0f0c1df869506c2192482381970d7e30645c28581086a10247ec4c5b8a5600f41e183bf05d20434244848d04621dac3b98fa10e92316c0de81371a1605cc1b3806d0a8632947fe8309175a08fc01f804d0206021a643c20d223929fe08380c88f23307c5fb82c5891231b209fcc1f0a5600f41628c6117ee0ba40868791235a08c40b987730e921f0c09f8853037a10445c84791983e3184638879118c6307c1378c708f230434174852b007a08c43b9874904e204f40bd8b90858b0b143c88a7f191a2fe61e283bf0c02475a53fcbf9192a0c04295803d0e0a156c11887730f860f8c42984031726320401f810500b6021c0cb8c8718f50b163c88a7f058932162fe9012858b321403683c1078a28944f382c504f309e46444fcf807a435a53fc2eb05d230723c8c52b007a1e4453f8c110852266a604c7751a2d29fe049806d078a29fc60482e9021a32145418c898a5600f410c823723d532161e18a1298130f041df91a5192129fe295803d08560f943e2877504620ba453f4791991214ac01e8c850f223022644cc891f9e3064648852b007a1e428afd15f027d3f3e36d8850991314ac01e8c891a2e1dcc3e1924707c911ae089846a9a2f14ac01e8f88991314ac01e8a7f0f230ba411887910ed529fe295803d191210d44cdc72307c911ae308846a8387044404781c318fa300c5e8803d0a560ba4118876b0ee61f0c53f8cc31336412c2158cb923fa1e44632499b9336300a53fc03d0a5631f460182e904621dac91a8c650f22266e2448cba927714cc326479180da08641e083c3078a2a745548a83058e47520e1c111011e07fc3c88bcb177a077401e852b05c608c43b587730eea1d240e14801885615fc2d8476980da08641e083c50ed1070e086806d13360c241888bcf1002070c1b28a7f1791070e1e083bf154a2aa42468131038624ea53fc06d04320f041e283bf058e0e3c53f8769847208dc3b487170afa02241454801821a0f0c1df8137100205cc1b38bea8f230444047879095570c241a448518a66163c2e0479187821e445558bf905c62aa41b2885095570bec4fe47918f2228a65fc848919111e4603683c305c61e444288483091a12245148a97861227c2514caab0a5600f41e083bf152e28a42bf842b04621dbc41185b113e633be1c889f49557)) (q (ReplayFast.packedGroup 6 0x25fa577c15902ae2bba9c5c34115e12d26389871516914e2627f85e0a70f148c97949d987320e6c4ec49d787320e6c4eb53858e0e1bfc9bd53838b26108a7adc4051eb54e0604b8095040d4d06007801101d1124e32a83e92682124a9bfc595050d4df60508206a6f7154412640cb83aa032a9bcc00f0032032a9bbc045250e032a9bac01907fd4dce976867ea6e31654142535786864d5a9b7c12f026626b27dac0471f694db61cc915ca6d70cd450553698fc21ed29b3c01d07fd466e06889e4a0af142428685e08ddf0844389919b09ae0e6c3b487af0dde20ec82b5365946228bc2068a36a6c7055c32b881ca36f0cfc5024989931246dc4c2498987320e344c453618c8e3e128b9c1b5050d1da61a291730c621da23aec4db0eb940fe0cf8393207d4d7e110822506514d762ca9292a313136c8c48397033e44ea9adc58b0b79175e2ed85d6a5d34ba47a15359873e262a9abc1330c662072901c04502913a6e516833914192fce9018bf290db21ac4368514911b222c44685149093101474d4187826618cc0c346e9a56a2474495813512091a0e30c864a8cff1a0c374867e8f2b06bc0ef479381d2081a181c2bf0cae0c0c3ca879303da4d5a3cac3030f261e543d1884906d21b9c33d53578f324b229aac6ef20ad2da604e8286968f2d2c5a3863315892b2e5b4863315951f763ee90fc8fbf035c0ae87dea6a71a840d0875d8d9a1d740e853518c6e2812365c84b107618c436547df87d2196c3ef534fa69e0d141a0891ca69f248c1a189f4903b207433e534d815e26329a5c01f003603a298dd0fd148d4bde0b7832ea56f39fc70084071a7912460ae849093474bdc95b89a2a5ef04bc0988ad4a56f04cc4e652b5a56a4bdc4c252b5825e04c44fe4e7fa56a4adc73f8eaca52301448d0929100e934f669e931a8d971b2c377867c9cff0bb41808e7ea6930e9416b534782e604bc4b147df8fbe110a56cc15915b14aee00f81ab25754d160ab92c8a687131c26081b320c54ade95a8e069c034adc700534183e6110a8c7d18f00e54cfe2a090f2a67b00f41f2533b9f5605c289cd13903014ce60908206a66f0cfc19c89f09f1f3e3c6e7842b1b914cd652d93338d921b14799533193be0d1448d532f8a8a0fca996c42b20954cae0dc81b108ed4ca601792db080e0144802532782de0cb2992c5df08b5328e651876aa61f006c0434f619b1e10147b05245874e1b8a3fcc03d0ff13126624876e9f971514922436f82420dba3f6c0350fda205a05cc0350fda02e274ec697261d34f61138d3d1a760ba46ae48e19f9610620f3c0391f11061e341884f0ea2060e0c381e703052376180848d254922a646e833711a5227e45488e1113a0cdc44f48e1867a0d0c46748a991c2281419a88a8930326045028a9f067a25224c0c98106860cdc4ac498195f60cd44c04e7b9e6a10246b54e019d3a38041768e7aa61b025c9865323835606d41d84ea19b6610b4750532183720e2205ec0bd1d4210a47534fb98cae3ee4889531f809e4bca98ec54322f61dde3bb8564a63734f46a35319879a04e43404d819b02100c6c85317837206bc1d8531580c61274200436f86de0b5a989d15f1ccd4c4638586310cf93fb632b81571fd94c3e34a8538a6074c0c50c833314754c1e9838d3ea61b07640615251885640b23e6c04524a108f63c0823c8ef71dec3e69008a61712941fd52e380224b8a907c051241d4c26525834514594c1e2028e86a60b0dcc1445303866e0d045055301940e169c4fc52ff87d2124a97ecfad00e94bee4fe8a6f0c6229b2928c1db24a2051a97cc24106594bde0998990a5eb0e3451040bd885610d474f40b9817a000c05c52f3806201d4978d02f20594bbe04480b6a5db212c4184a2ba5da0e6c1c68a2aa5db28741ca8a3c9ba710ac6e952eb887210ac6d652e9885a376a973c099018d4b9652d8a21072228ba971c019010d4b8631b863314f13db67b6842d1bf14a660188409009e45ec94c8074a5bf111c81052dd80b60ffa926d24d07c14ace01792b290c7164c43147538a361d4a13cc08f04f112be23d84ae8177022c05d41c385d6070a92bc42b24ad1d9e2e487668b470bd42d15113841e444a85ec21321794b062a392c0a563048495852a58a563f3a94fc039253d49ce01b92729fe71474952481187823fca10bc2171021499e01b92669003148c40050fd81ae43f2867c1a7219d439e10990e6a5b314ac96c52bd82d64af296dc02f23f946261cb9188a1630834858483f843620fa96cc03d07c14b5e1d683b3035a0e22941c51d25054b5629584891f9d4b4e045858104fd4b467d5814ea59f01040c9814ca59b147411552cb8a8e15243844aab85ba2aaa964c65706254b1e17a82f91a8d4b1603183fca58707ec0ef52c18b1614b428a52bf8a9e0ffa02fc05f040d4af6123832ca57705340ef515f890e123472f410d821a457a95cc54304794ade95b82eb05d2393a95bce1f06023bf295ad2b51e160c0471352b585d60ba473352b3a00601ca958c1ff255f43e416b4f3f81ba081a4e7c21103010f5e11083d70aae408a271c20d0426084444c44af885212bc93c84e30fd320243f4499d886a10ac79f4963923204cc4e7493d933a24f4558812f12c524f609a813112792676485899d026626da182c2bf060943062e380d30f6a) (q (ReplayFast.packedGroup 6 0x6e426454718d661adc28a4b6d89d6139c5b64149802a00940a4528780224a1aa37c2b90191000e27584e7000551b640584e0a8d7163c28a5469806e514c3e883e08be717cc384545f97ba517c5ea8b830a1247322c4c4eb09ce024c2c4841aa8cf1dd49f354658b02429aa31c09b008a031aa30c09b018d000e3e587190faa1eec20a800307c1514e27584e728a5517e5ee8bbf16f62f52a2cc4e728b1517627384e90c0a11923f4c4e709d2181423e945d0fd21192a2ec4e70d8611f426f545b8036418a80fc4e709d21204302901f2095516636184dea03f407c232545789d6139c2bf841287d713ac27483eaa8ab09946215453811a1052a28d01f2899513e0e484e0a89b139c274810f08cd512e20a87c71009512608d8026a88f01441f641a384e23452048cfa901220a040d18716a88b184416454438afe1062a20c02b00e950fe3e7943d8eea4b6a904c543009e1eec9048fa122a915d606b8574a877190432185d6a8730f0c3318708a3cb02948f2543380ca50caa1bc6610d3150d600a8021018d350e7c1824c9093350c2048848a867155c1ff4d439a8a100c6a151518c62292a89dc37522a12d1e87c82d2968b2d1c9a88ac10c622d121b5c19f22760daa729ce610852394a9a8c62f26a11876310861d0e113a8e2408ea2a8632d6c563863116b150be21b9282a85b185c30a87088273084c389813907a150ae29b864ca8531ac41c4503b81ae40eaa13c52d0af550963ab87af0791508e32f865d0a29508638a87b91fbe405aa0fc3d103e61ec43a69152a227084c19c91272225462e109918a86af0d5c85a4fbda3aa3ef420b518ba31603d28a9c20f22a541fe83f93b4a83b1bd42f6407b9b260bb46d2407983be02a409f400180f6000403c50c78872431aa0dc3fb271e50662a98708a82f4b2c2bd539789fe14349cb4b0595fe2c12474c8e91e4550567cc86af221e1b727bac47b090e3dd2a09c14502860f1484382070356437a9cbc6ad272d425e84b848d2625504611082a8a81f4164154540d83be06b41d6457384aa15ca9b9c56126e620c2a05c5c9106150261ca839b16014bb610983cea32b15842e492ed23292c16589838d1609501e109871521820f3aa02c5c9052e1e1441853b98b9217ac3c2829690631c449dc45758b9a43ec2ba82968927171c38885610bda20c441b87f50925500e8c580f2a7d715849f54fbf82c6066209bc03904623efc09b540184e209bc0cc516b8442142c282821f22d54ffe297857b0a12447a249c7e109254ff630c8470a7f714242bd53f9946627f41c68a24a6cf142c9b353f793ee28b41cd8a4ca7eb171c9ed485d8b8e21729f9c0d3232d4fae9f585eca5db4bb42f64cef93e633bc50343138b2e107a0f6c7b10f5a1e6c3d181ed062515ce12b81988adb15cc2b69022a54743dc87d85758fc21e222b7c56f0aea408a42ec71510ba0f2a0a0c52b09064a8a09dc141000a04ea9f8c489090637a29f7c54724314fb62469116a7d74bb433c5243805a490a9e6c52b27994ea610793a8a68b0cf49a250cb8b9a432a9f4c02f045d4f9e292927aa64f19b499352df8b264b7a8b2c3a722c949fe273927e838b13ac0e253e59b9a100c6e352bf88964afa9dfca2f277e263a9f1c18520fe0f229f0c3e52797137c404c8090f7d0fc6295803d07e1425e7ba84831ccd3a467488da89c07380c9e58e0a9c0712042468e02954f425c9da48398e2a08445538838a7bf15fc2c08ed0a7bb153c22585e0a7b7425c85053d98812347a9c4d38926b54f5e24383e49a47348c2018d269ec710242028f62a4b7084492d5097a12e24628f7c09323dd4f565198991071e2892748c42d1d21422e84591ea9b0f121c23d8d86a7a73e6c0cc5117945214ac01e9116a7a3149c75653cf9c76120471953cd8a4614747554f2d891a120c7964d35a79a34d42408d3aa79b12342418d86a797120c75253c98c0e18fa9e3c6050c7d4f1628f8860a567013c9595005805e4014118445188a203328b1c62522c54f0e2928230a78314ac3f651018b02022c88080b6943f287c516509b8e2a426c8514a1f931a0e3c50f539f826225da9b1c33d26c51e5e9cf8796a77f0e3c51053bd8e0e4eee08f8472a73f0d149cf53b98ac217b2984d3091249395e2408e56a76f14ac98f53b58e2a0f423fcc52b0ff1255619d834512a94ece108817e9bbf10146ef53b18442087c13a50f38a8643ca9d7d097214145ce83e917320cd246638a85ea8f2f26c419c8918860b1e5c18253ad889e03a2964c593088e107a7b4d2c903db07b41b44aa1954210dc7b448eb91d60e7c469405380a608fa9d5c071030545e678c842b1e212dc626e84d309b22dc209cc13922f14d569aa9310a753084410488b0a74f2aec19b8aeaa74b38b477282e91d09458e092847691d310146b648a9a2c622a44745163a2c60d0419d88cea2c7458c50253198cae0cec98c532f80a64cba9d1c03f010d22de45b839b073a22b245bc8b70732236a801d00300ed4e862019226a73f242c19d8908a73b100c7004de3885210dc6f1539b82de12aa9ccc11b02914e5e32586dca72b38241768e80a68f186c16a4963a68e258a9c9c2eb1c514c66389931881b7036c03347698caa1da29c8c39f16594e3e2a783faa71313f49c4538d803a006400782471f3a019a9a3d347026a) (ReplayFast.packedGroup 6 0x1e6443d486f844a009410f8015028e3be43188e1d10e621bc0978dfe86a30d44a77552590ee21ec1c98870872b21dc447839510f53a0670482df1d01548ea1483aaaa43034c8c5551f872221ea860c2130e2a4302a8ec871071e21eaa08c0d30da54ed610993b49fdb4bdc255487590ea21fc1578feca7eb084c9fa4fed855a3fb428885050b7a50d4010842315413fb607385df2821215e35481a7041e1c447f647f38fe6215aa8dcf511d260bac77a46cd89aa1b32a8cc5130a0a12a4325551789361002a80c225043e386c1758dfc9df3089410f8ef91d314bfe0dc95008dcf1414289864c86bb0d7432446d38e26462a368c6d30dce1b423f8c3e90fb61fc422186f525fd545624a90aaaa270e141c095118b324a4aa87c1ad29ea0e1c31182d52a1b0d341ea550b8d0e1c22a84c09b21754a6e279929a90cb33740828fc900ae015443255078be250b2a82c48909063ca2a81c65f0ab1438e38790e30795540611282230d760e22930c71524c153fe20284031aed430686093b4a9fb01c48c554fb842241fc4e74839907253c2a7cc52707c54e769ce8e7ea1a735842018d689e3f10142048f1e8923196c24850258bc610f422d49198b92409448c47b98f72434c426479f8f3e1db2a6bc6ff0dc13b6e2048eda9fef198c1964fb987460f5209cc633068204e2440c031229d1a7e1d282ba802f005c440469d8d3e1a7427d4f5989023d6233ec657067619f27b6cf931b953d1e2408f469e871bf43704de79bce3db24cec20f26c5143e1c783ce8a0726747a184291e9d0f6638885611f71008e2528086802f535c28180230a1e005c1ec85bd1fed37a610893b48923117c2484d899bd212046f94d7d9afa100c6c454f79f3e09d27fbcff7154146563889194a9eb0e8ca755081810a066280cc397210106960d29018a9e71c3c8c554f18e2a17b27a2c42d1e89446e88d92ec9f8710347e146cd8d421c3c36652799e0210b46e14747807a14ac214874724f153be3318328a9db3e8402954eb835a0e02a74c2ef145111b627484e708d9266e295899a89df00d42775201805e149490054e78afe10ac2d654e5a4124a0a978c1db018549462919250a29f4bc403b40538a8a014a2bcc5790d311d8670e8ef88777055c1dd8761229d538e1d483d4a9c304d431b875ca9bf3d2423d8f4ca9bb3dbc2418e5ea9b73cbc2048d66a9af11640118017018e535aa6cc691223d535e1ec888129ab17fc5504f9781ce3e5aa69d26f157204840a852eb8c4211c2750d2eb1d41534629985bca99f533c17e8ef8a99f533c70582e71bf5533e17282ff1d05533638484b929613cae71b84831e55532e22291eaa9934c5c1bb9042a3f71b648fd54c79a1e10e45f14ce3886e10b467154c18b1616343844793a7021e4a391c52b0e4525264d18917026a2522a5fd4bf29820ce419a8ab6a98b186423b54c38c82190c28a4723807a1c8a902c76d09e64812391c72307c553064a4833312c9037e1e280df0146081aa5fca9f12b20cfc573512f90aa00dc89754bd811a02da06ec03b07c1036606e80d9084552ee28e8543249952e67f592d8a96f164495545e9905e17a2651c60705c2328a97bc66d25ed44b6204912d250546061ca82bf228e460489f446380a21c6438b8463234152d62ab82551fa209329a6d34d118152ce00c801101a93eb67d685668b371114a1940a5814a166c14354b18c3a11daa57c09f08921082a56c4ff246d52ae28485010af552a62979236a94f11141ff54a5815e04eaa1fd43f1fb1387617582fd0602387277cd4a505d20bec77c54a59c920b8c7155345891a3d421abc66306ad1d7e0ab875f2689528e19c8aa6a94313fc286864ca93f026c7fb549d890e499aa4dc2bf1dc9526687c82d8a07f136481f54978a0216e2a24c16f0cda0904197541d9f5605340a79095831a4252800c529200107a623d852b24cd03de020944881e303c40f480f68d031c443d887b3109620cca0e8680a1fb13f4284864c8f330e543cc5025a04a43f2a18c1af21c20784a3181e2a79f0a0c9bec09d26f93cb679693ce959750c49a88acaa92b095c99354939fa212aa4bcd493236e25e2a49c341068a25020c1c183224f084489354918d3212aaa22c1132889523e2c78424a91b25845718335155d522e2b885770a2909e613c8bc0a6774cec10354898a2214142e053d18a3a4f4262bc0350462315c0595177a2ee29d2a43c50709fe15eaa08c223282152161e181672672520e331832aa90344540ee547f8e1e1c2c1a352318a4a48c49f3547d867224c2988ca0f145e0cec52c50f182064e8a3efc5cd0fbd3da62c085b09947150c184856710363e843c6823f00120b2262dc21b01161c5a422c52d0b2217f42de48438a52210c9e347a58a5a17f42dd46cb8e1e0d0442287b10d961eba277c08b047b1e9427784ed047a09fa3d2cf890f4a1dac2798fa904fd211e28f92db21e2316a3d2cca31f111e6619b82bf0cae1a8c3cc884726211e663cc87a31ed10c1618287a4a52f06bc0f0515ba2ca06b482d929703c11d56267915d0eaa215a833c0d122b51ffe1d290668fe71ffc3f9547b878a177438454798a960fea0d9c1b7036551de29985b8883b51c428a841d098d271627489c4a8eb152c8e554738a661702a35c3d90a6651aa0d9c1b3004d3ee619e8fb88993))))) (q (q (q (ReplayFast.packedGroup 6 0x85628285110b76007440e8e6f004a21d4112821f042a088443c887b111e0afc13d862d0c6a39dc6de8eb31dda08e48bf93e6896f02c41e98025103a007435083a5096e21ea438c2251dde21e415f887a8d4302c41d883630d4112de112821f10f20afc25b8eef1cee21a61808e1a8a171c342d3919c804b009428985050a22142c70e888c903b009428982250a0a1444110850b06622074a77888c903b207419a8878903b009440e84a910d5207628985050a22142c44646a190ea21a4058838b051a0aec444887b110e0e8c1d28871111e082c0d0870d0d4100960128331066e0d0c112822110f241e4435402590ea0a34058876900491e5e96d802f0ed61dcc3b68fa10e5a1c2e38e8cf3060e4bfa323c159251500560588021002a4bc2012c0250c66220a1a8c43928ca4f9a012c01d10d221d41468225043e3bbc74782e91c760aec1128025044200541a8814720f202c41c5888910f221c438882bf041621ec4438797074a223a1a8c6710162089411083a90c8e223c97b9079064e21ac44283510e16054c107881c9cdf089410f82231d8a39bc1758ed490ff3ee415d464781620ea41d18646803b1414289801d0c951da61e982ba8dcf0344a7e401d803a087c11080150d2a12a4348808704e91a7e34f80210a22108ca1a86e68d3f1a7c0588769075221c23b4c8752986178c3b4469f90d21a7c105887501a23b1c079873d0eae21dc43f887b207e220a97fc56715be01da7e1c15702b215aa34fc87529863f0c2f180b1051a1a7c4474fc390ee530c386836301620e2c434820b110e0684350c6a129c2220a443c87b25fe221a1a8c5130a0a144428586550cb622341a888788c8f223c32388788fbb1f747e146e78dce522443f888f296a21daa61c5110042108ca1a888929aa21faa5acde70c6e220a03cc1ff00f1017e031805ea03b02bc80e438583721aec8c68475070944a689481dea93b44540ef549ba3ba10942cb86e2a9173c5423d8f12860b0c148a354819d320bb473c40e581ca009a0c2c1f3030951c605f80c11f3551a6285854d0a96019c01340cb812e032a82fc7030d311dee107807120be20c22b5c77b00a515a62b584ed0ad150662a79418a877096415447f38fe6124200bc017298503de00b80f6a847005ca45441d802e1072a09c01728e106ce00b81b2a7df005ca405115802e44522b7c0170add15b600b856ca7c7005ca1153d3802e504a866c01721994f4600b943aa71b005c9e9536d802e4e322ebc0170bad4b0600b92c080fb005c03e4081802e020286fc01721bd176600b85d8a253005c894507b802e41ea81ac0172069403600b900ca047005c8114f9d802e3e727cdc0171f3505a600b8168804f005c0134515802e145203dc07b1b694d86012801502994d4e10893e2a52307fc384515d84260f423a3c47b0e8d3f0e2688fc2a19f1724a7850878716533a800c06529693be621694689def14bc9f74eb5806a4002643c527293931fe29593d091170d3c7df486d8a3e4a7a42bc09922751e9e00b828d10ea421a3cbc4d526a50c0e19b8302830f0d0c0c34789878e1e5a377c3430ddd1d7e20392908b5318649234459841a4db211bc5230b5102c60588511046e21fc22c85ff286a1d7a11bc2370162141428885bd10fe041c3afc1e31f222a82390c5050a2247c211bc225044608dc83e887b046e02c443994e3286221d41de85130a0a1444285835b06b20d344348889110e2234436887901a217242738856816302c443844b7804a00540a740b18e4221a43af8721044a088c11b907d10fa54741068225044608dc83e887b033e21fc43a85050a220ae42de888920361c5485088870f6a1aa426987ab096e321c86780b11f7a42da3afc2b510d21c8643a83bd0a26089428285110a1603441058eb50e420f543c4819f2a1a0d6c1ac887910ee223443682bf18fe1d7a3c4c225044608dc83e887a8e430894111823720fa21ec77b887d1d6a06842738875041603441de8ef90e4207e444587ad0f121e9c43c92ed07924044375830910993be6112822102a63be443c832706620f243da875b11064db443b4ef982ae057443584a511093bde77b8237110e17fc80d488b90ea03441de822504421c843d692ed07921c4c19894ef11153bde43a80eb0ed13b1e057887e9d6b0894111823720fa5492439c8750ed30a3415d46cd8f6a0f221cac38d293508de43b839510fa223c439876910e208dc85887af1076089410f82211f0a3be431394ef0d9a21e4443949b25fe21ea11bd0b10f5a1e8c3da875b041a09b41378877046e21ec97f888722ba220a3b4c395111e21cc43e870f26c221eca7a833104da09bc1e587ad0f4621dc11bc6a30e1e0894110823710f24bdc70e8353110a222c3b4886a846f21d4112821f042a088411182bf1d8e39e475a8ef706d2355c13d823725b600bc048876aa9eb4d8443d8395111e21cc43e8225044221dc77c949b29de21e2a4dc33329354d86112822329d521ce43e8225044621cc1ce8381035a21c277cc513044a087c28293609c3b0894110835529dd21cea8f887c90df00dc8754351844a08841a8464790e621da1cac3952a1a21e21cac3d510ee0d641ad85050a26191c1128025043e088c00a886f299e051ca7a839490df223c1ac835b0a0a144c3238225044621bca7a88739116) (ReplayFast.packedGroup 6 0x56ee1ce8984ab731bfc3714921926a0e4449055b78e261c3c53c557d83fe4a440d6957c932b0e6c1cc899487971c4c1e5487b811621eaadad33d06de41e2a91d523076556ce8c684750d7515460368550ab635064ab955afa0522a82ad6d39b040d56ae50a9352ab5302c40f181e5008244527cec1b30985029e0fd80a71f3909e613c813eab4f0f0c7ce8027040e048419755a583664e4aad1c01f23d5568616a92d6ab3f06bc8205529a00e54a2aced42d0c89364e01d8d928cd319a42ac559b8782081a09dc3dd0275463e017918e8eef150c3bb8cf2ab33147c916509189fa4242acbd327095554362cc87089ba710e46e9537580be5434103521daa5650dca0d51ed9e3210e46e2416582ca19ba2a4c5490cdd479e033911492e30a14141850726e9257e578897112a60cec4af4af58cc205c2578d21d06720d145784955a3da2bd44aa896095eb2bd48f3530581424c12acac17b09123632ac9c66b065d56468398fbf2b0504f6246813c8b3b167428a558f84060662ac6c52d0b79562e1b78206ab13149c29585231d5d555629786d7282d0e261c486b52aa9561e29890f4a41f380469e920f2b0b38042028d3cab0715346a140cb808a032aabfc17b02811ae635a86b92845553e37e957e9e4335ac2028f2080fb03e401f807d017e553a7edcfdb279d5606a7a92e28aab155434c8663049955de2cc9576aaff16743355321823a519235dc6bb264155f6a6086bcaaf7377ca1c55438032550aabcc1d927021e4c00780c6aaef0dd414255758c3a418a8fdcd3923f60ffa4d1c283050a004427f8f9e92fb3df421b8df89293268c4a4897caae7017c2005571803e03a2ab7d42d0c9613f4337556d89fa43d2ab5d433065d55a635783131541559e2a88d42aacb24ec5505563a68611c2ab0c5b50b6e1b6433587089bbf1bf41b8832a85db3a3c73b82ed1bf9348e69184091bbd557e02f83fcaabb0c047994eed9d1a3bb471c475f891e1d7a7b8c16100cd395e2ea828d10ea0f149f1870891bf122472b48d39cae12347b848cf91ce229c19c88de8ccb19943348514913b234c44e8339119d36ae6d584031b61556e02392e6aab3240446c88ff11be1e64471449f8956127c1035557802e417aaaac6b90a29554e283954a9a37367c2048d1a9bdb120c2468dec9b3718749234b239b4612046cd4af595ea0cf45714af7964625f419c8af6aaa312242468f329c97121c71a4d39a8320ffa699cd331a7210147254d338812100c699466b8cd6199c28a554f9f36081aaa6c5970e113bb61748eecaa97143433746898d121c22aa4ce8b08063a1aaa3cd3d081239faaa2c5910a29550e00f8170aa833a242448dfc8ec73eac0eb952886e70dcc0508762aa7f1b64384553da35a0d84a9dc68f0e11547e24d87089623509c7d9858d2a3d2b86570833716213c3e6af84051e1d54e668f84051b8d3d8604e80e89db72e742048cc09aa73d8420484031afd353e6a98edb1a9d354e20184051aa554de2e086ab0a29549e0c68206a9ff53fca9353d9a7b23732651c6750a36328aa9ac0992a260a0a061c097018554ce3318698aa6314d493e552f890e3d52a8fd51f0b7554b60fe81e0aa571bf434c519385ea464aa94c171040d549e79d84091add549678d83011c59547e9f19034aa3b50b428a550d893a0ff2926c51d2499540674a84091a8153f61808ddca45b013c2a1922ca9eb063c10354f185f23a62a70d381018d535688a8206915b046401340fb81f6081a44cd4d5115a227409a8898915b04c409988aca9ab229c46c812f1165256e4ad8816824f07f41008126a99f408c36e54c3a66e27d2a5ec91f1236249449487df12594c0e98189f113ea52d619d8a0482d305a425051d183fe077a114d1d10451522601a94bca90315fc91848e18afe2382a32d0f905a93c1617e82e31e0950d625f8597084d12f625e9290a84b0dfc14453fba826131a9f6c08d10f54f2655c880307b54e560da8026a49f06d40d88026831301140c49381249e03140ea9006a727028c2124af586720d1457a533d8786058c10352ff8ec252046ff52f186da2ae2927c0152702011486f80c4a3571c2402f92bea33b14ac99e51178f4e0aa286ec2990149401628d82eb2009435e2049116a1270144203817b005a01da81fd32708e93f3e29390929dab007c0a64ec79fba4b42762ccc705d631f272bce5708f6121c72e4e579cae398a759c6b1074a1b82737ca49147e38762d38a4c9b7b0c049f6493b884610842cb84c48c2b1dd494f45f38a6624eca5086150c2e17cc2dd4c478c8a2c6c30a86170bed2c6e9fd864492f314941154459841a0e64a128458911f017c1ff488d8016001405b4889814a200a443c61b21ad22160e38c5690f73f9443bc035188d15162a2881290e714243254871860e46aa40ec4390ff11c7e00f82888d43003c86e469f880a1fe2323c52b05ea3f3a31ac52905d64f22316c51d00760f9209ecfc7007604f215fc2110c8d07b632d8333057e07b41e644b792f22c6c4b08343155d11a628685010b7909ee007924e84730f043589418842b4e541809392821f043c2418468804b149c24384350d861c7c825401590ee1a7c22a8014803b369c6e882eb1b790056012881d003a02c443983d3096e3ee41d48871103a089410f8215002a540417683011ced)) (q (ReplayFast.packedGroup 6 0x28ca54dcae1140a2a6c19d8aacab4327e452c8341145d3e069298f8092f316bc7f889789fb72da47ed54db831a434e9c090ba930f046495740c78bfe031a2acd34d147d060e4c3898a818f031c30082b9002a536c8698275094611542fc855903062b8e5508bbd2c2115661e194ef0cc657dc87c86990ab214dc81a942a8307536c0c184a308aa0abc15b8ae326674ccc49350d3a9b6031c0c18601056e09d422a85f90946434c5508bbd2a063a6c33194390d3214dc40754db818e060c30082b729b61154ad0894b2bee58466a984391a45583e1e0918d2bc92ef61fd83fd0a0e2ef2ad0d59712a9536e15b93090305031e30082b9056e09d4023955b01924904063809729b64124936814d0a021a64a9581e10cc64114ad054f789460ff2a6dc2b703064f7eacb894aa1a725ac586833f1579257e255932712bd060e2ff81830c02434c373845509460ff41fd800f09fa53da869ca3f1b9e180415c8275008e3c7e063809b1e4908de93682748307180415c82b704ea0abcb0781831b9e08da373cf1f21a508de52c8a2f124e278c46187130dcd060e73d82b90bc60324023955b018e025c04d93df1e4a08dc0f08a59145e249c46181290e2601c40c1423783b649b4a6d903f046e35b42048f36ac1f583c6e78a3eac1f18041578275056e0ae40548047018e427e04d8f2505722c3454588ed16721c4c84f4237890e1b0c11b4b2584264c6257ccaf906722c92a66c497299957f67c691e6abeb197cafa55c7a0c63cb2aabc6d72a15554661382e318f5174615c80150b9e1744aab4987920a0ce44c350d5a1aa226a999c339141d3cc69998f390d8e3cc235ec37b0d79466e6f0919b01e9435686a88be9d373a6c49251798cbe57f275cc2b90bc645e478b8d5f08123ae2a86d54d20294fb65ce8bb90d8a2ed2924c445154123ae21c9248916f247c4998337123908de11b904a916322dc47588b09387270cae34e4baaa2392c71d49bb983e543495549a9a7da347a3c4c7891352242c19e89baa49b49346e65249806e4922b06c60104e93f5e7eb83e0a13f457484f90e6814f0804053524d9a3e00c49268db6ac17027c103524d8a8649346e64dcf9b9e10dc21c8f309b9f373c21a8dcaa5371b7435883aa9e4f262c05788be9e4b3c9c21a8f249e4f3cc42148f269d733c5c6af8eb9006252ea8f6c3e12536493211bcfd7046d45e68bc946123d958260fe8066a0c341842b25607a7020312b02cd6d060234bab01c61d08e131266248f888eab230c529898f14aa29444fc8a2104161d523cfd4af2b82108400c933a86970d2c3cf82308d7b166435e55f7a86657dab00c11d05a957fe36b956faade1c22a38c1db016251c2afec6fd0cba1672afdc581246155deabb8708a81f177c7cb80e7281d5716ae28206abf34b2c28a55f7a64e0fec9628553065957ce2ef95f2abeb198420055f381ce0aa2943c709283219ba335c66b065140fe018803b1a5d312e81f8c4aa407480c9438117022a03ec85d55f18a6611a4325537f853a4dfaaf7c61b06dd57b66b386c31ad55496a928e849627047416b49c393862c4c1cf89b4abd31e1c3a749c387360e644e14b05abd2100257fcaff160a2b12af5c1b32b814bfe23a88d286eb0dd41d6490f826a04cc4875087a10e4bfaaf4d0432831052605881db0291579e0ec8206aa9f1c0caa7533985ae415c957411d823a4ce27c9c6c91d51237e7d5814c91a7237c4694f6d8e0a1a626e4cf931eda10a46e44eeb9c6e3a2c1748eea8b7714cca6086d50b755796aa6841eabc71b5c32655c5897a5712af0d3470c36566e090811d2b360b4aaefd54d08494bbe07592ee92db25b4560812f137d577682b942caa9b164caa649ada70626b24adc58112b551dea509476877706841dd54a38786198ca605313979e10e4656515fa626457c2448f7a8d9f1bc436751e9888a47a496e49ad901e1c224ccc9ad136e24444e694a31331486e90d82d89b2700dc6c955db95222d5c58b8af3294625caaecc5332baf53042de5497a086154274fc50d292d36b66d68429085a36ba6d6cdad086e3a7a442c2fb1109528e10894a2a7df02c49f7532184064c82aeac5251ed119f6389867ca877177ca1d50c7806e431a8bec03d22f946fe92f91bea23716dc2da82b9002a14522a8c2350aa113e6105911a877708241dd446389f2118aa51c5c92945024610d8090a5170844945515b874e456aa87c3a32a1d1d561c9875486d70e5c1b555d385f60bf471d4e7da22a45622cec2b9002a1672173c2fd05ce39f2ae8c5f525214e469c889baa71718949958ab8a19b4d7c8664ae195c20ccc9c54d8d9e3a10146b34aeb9ebe10146c6496992d22bac19a8aba9e4b10ac79255cfab4a081aae6d5cd086a10dc5f355cd9a0e10e45ef55cb8a060bbc05e55c9816202029f6c4391ad52c6655e8b3916062cec3cc8aec8b3b41ec2ce4b1588664fb2571cae3150e2c6458687df1629571e4cf8aad073a2b12ae2c11f2961570e671813ea69f28b4525834113ed46de9a78933236e28eaaddc4031e5d03fe07f82068ccb199438452f5945e4bd44fc5359940e56ec4fa4cef945633ba490c921124526564ca935914791b2e108839b0d9557060518420ab7f02fc0608026aafb06bcabe55bd876645c41d6539d93fa4e74521511fa85a447a1d7c38f075d) (q (ReplayFast.packedGroup 6 0x954af982baac6f4dfc38456359c5a3c540e48dc48c470464327862305a158ce05788c6ac633e5c15d51738b2245cc87241ed83da1c22aa1c0e70575523e7cd9543291d41762c890e516d258048b9412185aa0b4c090905cac5f090415d562d931227d2b05c25525ed0a9e1538b6885470a8c15d4f9b9f36582ca4755d3808a49040a64eff86a63efa500c8d313f927ce93b864f02c645c23f9c9f313fe27e44fe8a010fe627c26dfcdbf1dfe36b2a92c241264d53c63fc8e8e9b0f5494179cd8705e653c46ff42f385e60bc47055525aa4a574c74782ff1bf958ae3918e849c930bcc1778ea9086e36d26c3c2f505de0bdc7244d839b0e360ab14c259264d276602492d093070474168496593b2281248bc983122e0e744b2562786de077a5b3c4cf16cd568e81881af2b4558967f68360ac47075c803530f80264c3aae2c8d32abf126424b95c4a51b147494653c7863a0dc43844f3f87820b42781c05b257d3bfe17e82e324f118d679f955e845714a4115877110564f1c31a8f0308523bfa7a2cf4529fd588602f94f6a617115c9854f579ece100c7ab561d860234cab0dc487254935662018d589e7b3cf42028d7a93831b54a0b45eb8e2217aa4dfc4cb137a2cc42678b348997132c5a184d3137d132e26584d9138155c64b392d12ae2053ab0bc30706c109f61b2827cac2700c401d8d2aac1b046ca6655cfabba192a712c2e305f63892ae3cab116020e4c4db55a3a0d640c428493faab37125423a551b891239229c8c09f23d53bce068807129e50df618d831d06fa4a441034e91877e0f0467749d993b24e426dfce911b7e10b46ee82eb1de50396a8d870881c30384072525da9824f7438451a7807a14a411891a70c69422e845925c87eb0fd4334555b88e2418cad193429e8b08dc17e88489d8b3b146144ddd9e8a377276ac0111da9546e2a885e08c7718ec11850e38722438aa4cc08b01d622125edcbdb09022faaa04d0230dc1188e311916e86fb081c1be8b12939b27344db88b327ea27229d3c9a1158e134c56953938d5e4baa7b7cd371ede102472f934f838e37ba9a2c6811bd13a9638791128fe7132c3f94ea39d4a3a8a62bcd23109208dc6a7808b0a52315a995c2d1168e0b4c08e844f20ad346e0e581cd1a353dee30e906a9edf35d42048f4c93ab135c26c84cb13a93a8e7518ea89e8f3dec2408f6e96173d1c7a84621a8122c9c1c68b0a870749648b1838307021884995524da68a390a8f3cdef085a3d9a8a7c1af0985441620487f885cf0b9ca8d4f0588f63c12752c48708f63a92833c3bd20cd03c605780f09c0f381c17f8eaca13f36642168e3e9faf11c482b960285cf0b9c75482e31e0d3e6e2c793929ec7566c16a4f1fa15657ca75cc58f0892573a6f6ce931bfe07246d44a2394ca28c41c88a229433165c81045ad9fae16b245bc8b7066a0d0c50c4d8193f229641a1892695c7468c13a471f85b60bbc61242379ec636020f6c59906f61c7ca4c40c783da12a406341ed83da08dc300924c846f031c571907303be37b40f6cf1f018e18040f6823704ea468c82290b52c2508de063860115c63c7c0f682370572538c6e78479894a04e211bc1db046e1b920f6cae3018e41cc0ef80c715c606640af958f20e643447d38fbf1e3e538c30082b9002a07b413a8047209249b47cd85010136438423c934e83db0ae400a80c715c606640af958f20e643447d38fbf1e3e538cb068047209249b4aad8f9b0a02441404d95c71d720e2c36e8f250d362c5c5838af316a62d6447a8ac704261c4c0f64eb995c63c7ca71860127f23ae278fc601213e49340638ae3213e050c30082b71e3e453c0ed83ad04ea43d428091e720c64634b0995b5295e2a84ad051e79e3e4c9cb09514f818e2b8c84f81450c020ae400a914f04ea43d427e818d274e11540f18f8d07f6479a9d3c4a5018d453e78f8ae3018e427c0a282b9031a584c1e194e09e3f0adc0638ae3213e3c7c30086e7031a453c0eb83ad078245c402f844d094a0ff28a7c6011e3e031c84f818d0dce0adc571814502860ae400a82751d7243d427e8cef078206b4b0b509fa29e427a9a7c8d315c1453e0638fbf2c25427e0638f1f0c020664ac7907321a23e9c373845525893c7e2ff933515c6031c84f81450c0205cc15c914f1e3e373a8a7c64915963ce479b8ebb1ada1464018804f229d427e0638fbf2c360ae400a80c715c6066483981df0152180415b8275008e3e6c157909ea49b497c13a4b2da74e2cb26f6c601237609d2591cded164536de3d3952695c717fc15b8ae30c02031c6db924d1f7d36deb098db6a49b493413a4db78c022b8c15b8db7018e1b9c13a924d2c3936de2ff860104ea031c6db8ae3056e49347df4db7856e2a6ca378601018e05cc15c85e30ab2373468f8db70a3a00c4830c04f0a864182926d1a325352b8e2ff946f0c02031c926934f094a115415b8ae32b41587e21c8d52a69f493499ac2b7269d4936a378601018e0ae42f182b71b9e4934252855908aa1b9c73d83fb07fa424400783b3266a3ae2926d3d9249958762528455258a066294dd29b0dc9586e15b8a9aac33081caba809f127557f6afe81e2ac2f017c103888f01c2009a09cc9f914b2230c5298a2f02722942b0acb0d166223b459c8b3302722af2b09c2b726052b865098a6d0676) (ReplayFast.packedGroup 6 0x4c2c0ca952703560ac4571498580022b440a2818d032a4c2c9d88101056a468ca93941d04ea06bc88a8247233e12a4324898528e2440c25054718572261422b93031b9e5952985c4a515a206340ca8001028605149d880812a4e50740d7911508ae51c4a19930b2ada09d2a38c00122e24ec4afe936d049e3fe638f87f295a32b4462b800095a30d7c0008ad118af41cc0ef4ad1800207940808eff000206448b883592b7a081c1308255055a00040d7810113060ae407584a508ae4eec568941b0dae55a462b4ad1894a58243909519279a2b42763d4711d8e3fe4ae450a78a4a429c9f35671931a29244f090b71459483ea0c8400a30b14241b791849127483c44951e7998e12346014de39bc6479ab37c447097d59b622984bf814612fc948558f811a510a778cd57080a3bc2568c8d3241e2b045688a9d15061f7c566467f8ac219fa000c08500014f56469908713f94e56aee8a7ca5c355a436e5293a6a24b845034001820e00028c7d2932a6a14347b1437fa5220dfc4dd4f479e8e360a880caf316b20cec58b4f47a31e3a8a10ac2151e1a3abc1748e68969b3c4c2408f1a85630884032802683631644ac64001800204040d882b9094a115c25485b31e8e2f1490685bf08d214cc9a182b1169a3eaca9380a106e606ec1bf86e0969b4d0c2388fbf11a62d345708dc885630ac475990e49e8f000422b85b30952129455082b92ca9315e4698b4d96622d345ab8b5309262d620dbc535241903960c682231f56549c9ca93ce800304040d882b909520004a4382b52b1a12a422b84a5057259545508dcf083e108c0db933d2605000600084a903620ae415695f1057212a422b80e5234614dcac795ce81cb12a413a80e50c91264e051842290f708d40368fbf20e6350a072c4a5046a42ac2548457057203ac35f80e52caa08ae52089e11542102c2ba40e59aa6348c21c9100800312a40d884a505720ab443d908f261659b492f82b90b7e115c23484a5055a59b4835908b0d7e423c15a817301d609d463f823500da59546d68dc9007a3e243b9872d000208dc11594c12cde0394a7f86b113264f5433a8f74845719bc191822a8003290c0008d82845736b411b92e918ae08ac26c8f46acdf08d403694c12cdd59b684784691f7e41ccac7866f1a86530413a85350b7921ee15c84a9036245ac15682b508ae1294080966d031a21ec12780492ce2036cb2a8aa12bd65734a935671aada4c2a43dc2b901d609d4855967110f629244c68a2d13c2270c73790b6ace30ae436e86e52ad25952b36c4a51f7e0664ac7815f258a59b44698a4315c21b9a880d3cd220112fe25f8424acdf1b64a9f82a101c921eeb08887aacdb491c82b957490e713f443954778db651da880c849007a4402a04d3d12aad4d0e3579342a5d70cec518528f81625022890d08f284d3f4e2b08f749e8f360c2048f469633421cb2f4985857257c21bcc0a106f23f4c58941b1836209840ca819128020ab4080835f06b20d4c15c84a5130a44842348f63251e4214370908725d628024c2c457032a0ae4b36864926b22614b0083c11db6375c58c566d894a440c895901b2bca2a84b2a49858572421c4c2566b8c3604820d8c359075604041e091ad036206d41d986b104c206540c8804b04aa115c252941b01b6009c39095190db9580608e9600ab6b579cade87010db9187e1a79079216a187cada83d4a6b326549ac5669931a0e6451654b5886a266a57dc33306822bea817d4b5153d01ce01883e5205e01cab33d17324f926169818984ac03580482b8f3e898f111c26356659092348c3f68d4e90f721246a78d231aa621ec974c6e710920bdc11b4a1d943a0e4c4c551a785d6469a6f3cdd31bce0bf47504df5a1560aa4af9938e9ba7374c9744defacca37d421a8deeaccb10e421b8f7892b7353c691895b1aa544066a98d232202353ab31c1ff03fa598a2ddc6fd0b75598e08e9346acc31f7c51a565f93ee27ec4ff89f10fbe276ab2ed0ab04e9596e28f851b0a323aba35bd18d20b20a2435b84c08d03158434056598b7e423ca044985940626144fb89f513b628142e48561041a4982b2bc1c909c959565298a59147e295c2498a4e948f28fc52384d11499594e0d58f912aa6577a833c20f20cd594625d84209ca310d42158e50ac9f17fcaf854658eea08b279fcf3f28c9593602294e0927724ec261564b88f63d2a0a3c1d7028d1e665098a6d14de27f43cc8a24918b034406b88c4ac930254074560980964b0c0ef9609293955f6337957c89c7138c485547b9daa108a9f1c01727c651ea7b0c55104990a961528f609eeb3dd47a356478296234a093c2a9024e445a77ace931dea0b7478a56458e3e59047c283c121f156467218e9305d23bd23cbc51f0f2d2c264a58dc8872f0e5c5844f5f814e3fda7accea31b063d1c4238f591ebd55466c392771f0945a612f95908e3f45a46c345db8e3e55421fac5db07e950ee073943a854f16541535435814650d2456c225115955161119544a067082c81943518a4a0d4290ecf6d243956be0ec95aeab23563cac855698db255a2acac48d2b293b1e0228ec6988f14bc623549b8136526ab21c3bf25a107b69bf81ecab47568c280906aac83361c3278f84ac7f58d40e681cb1b2d08a601a8228ac7b44540f1563b8576091612282a8ac73)))) (q (q (ReplayFast.packedGroup 6 0x4436b198a50a19f281448e8a0313ee276c76388baa12b472cb2e5081a2da19ba6d7cdcb1be60bdc6d75003839a26327fcc109059d3f5e38086e09fa7503c15d4f5584de3d527d6c52f0daa16d42f7942d2bf115be29787090ade56727d3d00f231a45327bac275059e1da27b1cf111e2629a478a4af58bf656324c8d43915e9263e2ef82ba931b26344c883dd131d3d6634093b49eab09640634f47842219541a28b8c9e0b57fc3244ec781a217243bd4e7f868a4d12700c20f00e21c4c1a2941f23151fc60698de10fe21cea6c9c58f29a1203e4078aa09a7b172480b80d7221932c689d963698ff16041404c57807a364a623c33f26a52c6e9d790ce942f285c51c4b19979e309c9e08c62942f000415c947d142d05a63308168962b0f0c4a5931295a32f3c21b8ca4955728c451689df2cc2282a53ac52f1635299e0ba965c94c3152ca534a1d88f64672298c5312091286e0368cb115563252509c25304d6031a072c02f200502760c681450286088c5098019013a4f4c0724a1385120a1c3d3917093d7093c063498b8d22311a031c49d00c526262ff8c4c930b015407447df9426297452189e70fbe299a334c4950cd125be13d853308b6423caec935b2a2e114a497c487234d24161ec8a1a90b71a841ff479f9b0610247ba468d80e2360a1becd7b08123d52167c26100660b3c3cf82b90d1a216c1be82ad0b3e0d5415a83310b7e11a4847864f22ca421433882b908ae128c1fd8fd7120a4fe47ac8ea31e0a597a482c2b929fe01ea346c5770d1a575a3cfc26f00660b3c15a835506fa041c42d86e50946115c000886707fa44443cf8aa120b64b94a7f8a3e90bb18d459b485b80660b3c1aa837d0002128c43381010ec50afe38a82be89a30004901437d89a200ca167c2cf057211a40008457055a4e2415a825502020d841be8fec89a300040a542cf8066041c22b82cf056a00040a583310dca1342167c45700020ab415a825502020d841678fec907317249b945998b320a1a35aca6b0ac229b2289ca3f14a229647e98a5689a3078c82d902915424b9406044a79b3253f46d4403384de00ca060c0c114b111462688b7113950e1e4c18f63035a1ad48c7838686ef1584501431d8a9e1142031c06302e100ce019826106620ae422b837708d20ab49c482b502020c741aa837d210e20e218ec2b908d200047b18361210e0c721bbc0330572115c2df86d90716167c1308331055a0ad412a810100f60ddc9c4953a86ef0cc4000836110720b3c42d92b680f729242898a4080670ddc156810104c20ae422b803306aa128cb008b1880670ddc37283770066041c1568101056a098422b83e70662000415c81e510720d849ac9087094e04740da933924b201ea31ac71525150dde22b8033055a040412a82b504c2000415c885b06c2128cb00941b258a18d4b2f8377075656bcaa38a3e90b70b3c97b83fb258a461431a44a79476296453a8a6322ee2172060c001057228bc51f80c1124d01ee15c885b00f628bc51f80c194ae084434083c880f7129c10883c90f6a1f84060807b0d02169cb38407b93d6432c5304033855a0404130803300f60d5415c84572c02421c22b831d8946597a03dc033020e0ab40808255056a0984000836126da01ea0dac31b06f2081a03dc00106c20cc441c908706360c741038839210e047422b80b105724ce40da804b2b4d00ce13082ad056a00cc1aa810702020cc403d8838859f0ae4167407b88ae0e2c19882b901d60b3c7008d3d1cfe4adc9948a49148228b451f807b08722172167c31b023a4ce4167958a9073000415c8a0513b627d44fb8a03123a15842e488388067098408382ad02020ad40194889ac3a08da019c00106c219c40198331057203ac22b96011112380469e8e7f256e150402880752cb63eb2444c45718fe0e2c15c80eb111228fc5208a49145a21749708e6e9113348c6a988492c3e1fb458a8a4f2546278a35dc8890d75216e00082b9124e241449789351262216c4944953931e29442678a549127294452a84cd14b51af600084aa8a27217451644a7947a28e4518898b10b628da1abc989143a58b2158c499248d03e687c86bd0e11030653290cb13dd02fe8e18a3c810b2bbc4b7815d12a501f6aa680d8809b4bf42b34001820e01f4000804d03fe078a03ec04d0e0201f41028203077e56f4934808500da08d415c819504ea036c026807d032a1c041028203077e56f4934808500da08d413a82b90dba12a4890407d800201340ff807d03ba02a4101908104c204fa03ec04d000201f402691d1000101f605480c1017e01341018205077e000403e95b4817f08cc09f407d815246ec09f404d80020134060898506ae000402680bf018203e4058807d271903e6026800103b20ac407c94f48563000402681d906ae0ac405f80c1057203ac8688199271a3e9c0b08511043e0894289916b02ea5634923869111a65624449435784de0ac2026c2b10572013406dc69127fd0136158804d04b20d5c2538c57000209bc13281e320b606bc7fc404d98ae2b44158810104de099412c808500020ae4a5589f31f0a02c40a1814502e603acb1e8f95009a006406d946916f6482cac48f4713f9315e0008101212a2b461588085000209bc62b42b1810a0ac24c2c1431d8d0ac6083800115a205140a189850202) (ReplayFast.packedGroup 6 0x77a021c973158e0cfc58b403380f6167c18990e1094216d41d383a90db617fc08a91bb008614d48df8f9f2586003c009859d00020ab4019846923f64ce4132824f064e11dc46995db1b9252fc74d8d33046e0be45588ad3159a2464541459d8bfe167208ac07b00f217fc2da86d9022a14b4965935b1f651a3698281de822b16d403d80790bfe1b6425081152836126c92e82ad08b5045603d85ff0b6a1b6c36c83a9074e128418990e1022919fe2ec82ba822b11a422d81150946556c469810708d2077c1b7939c822b116c00086bd020e077c0d4847711a630345708361022a290a2dbc2b92ace1e4c0c880c68b6b17fc03d81e5020e167622d84a180f612840f081a9035a06ac0ff81fd03ca41bc22b801508aa0c4c87086bf08d2423c8e1827b12de53847ea84532962596401480470802234c29684a3094a2c4c84388d915aa2b044a28a0500e215846a28d9110863612250c45708aa0c4c03d83a707521b6425081ff06e6165615d85939f2e57cc2ef951f2155128622b81df296e46ec03c82bb1f2e46ac24d8f1e862701ec2c78f9103be47748108f9908aa112423491bb00f2107a144c309190101ee03d82890b1e3e442ff831328c61de40f183a90db241644c482bb08d2128422484472be6549c7d582070e123e0c4c8849e89434e44845841f8562081a189c07b0512163c000845728f50a2603d82890002115c76a842108461abca0a84ff0a1a1b74251864a851301ec14481d709420c4c1d485f9088e164c151841f040e3e6424c9414862701ec1898f992c1a5052250c70100da313436e8235189e031c23cd2cf03264c3a189c1d700f60c4c82295572246107c2249527093d0c4e384831308924594aef4289a86244ac37191032a1a1ab47c881e281f7467c83686ab0db9032e40483e4810b43fc437407b810a065407d807b01960ea40eb836107860404ad640cb8572470c08381950ef20ad40f18361256209547f6407b81f602140ca869510ce01ec3708701019656a4167407b81f6115c2518085032a219c1fe93610d2e1a548c283a903b60a242cf807a857f338c5ed407b87160ff415c8129057e378c13682b906620b3c8ff807a85131a5c34a8e9d2552533c12a950281f702140ca828901f607ec10084790946219c1aa933a88f303ec0fd8085032a11e42508289032a0ea41b0831f0bfe0aec992953e88f303ec0fd8085032a12841d4847906c11286ae981e288f303ec042816f0942076c55084788a2725ac42e8b0c894303ec042819527360dde15b836081f7021414483770d2a21cc07d95f12a0e446a07dc085032a03ec1bb869510e649c4870919f0c4e219cae9833102522a8425584a10752582c1b044a1a206128451f8927118629641ff93ab08aa1d4452b884f0cfd11e60ca812907160ea415f4377810a06544338cb52ba603ec8c2828921c211e437f86ab130e41b41bb8aa1147e249c461868d14a10dde35686ff0db22bd47c685ff211e116c22984010946144c6df8de3140a0ddc4fb4479832a219c76a82890dc21b741d481d7040e11e422a954288f3005422d80e90be216d42db95611cae0d82144c701189e262436e40fb878259343bc40858512064c07d808501fe4614a71818d000200542ff82bb27a6090c13a4289851217fc07d4395940a2abc4a08abd1c02235a144c0fb010a57c41ca828903b61b8438080ca872b03ec04295f129c646141c591c30dc21c0435889871f0e0e5425580cb1fa22c221caca05155e25045648abd0ac239fa144c0fb08d21de493b808529261de404294e321c204a44a58dc9034d0456373825702123f4c22d40ff8bf64482042c0fb29c604a425484a310ce04541c581db010a17ec2968af50d1605d49ad94a329820f141028453057e52f46e493371555021607d9185022a1b6436d81d703b60e2c254915b10ce128ca7190e102521a647b686630cbe197499d920f2236080407f808525d21fca042ce9b1b92021208ac4a926c20a2408a81ff03c60c1608395d2822b530457a86990a660452144c6871e85045634c94c12bb217c48b540fba9c60c1425493611daa456c23c865124e21a1c32182890b3a44ac0658aa11f2a520c4fc8a2f14420e5450740cb81964a54ae9811501f50a2614482830a0e16541e290348b3b0c1423c86510dae076c550838b0c82190c25488670946538c35484550ba216741fe85512a051aa609482be8ca354ac36e4479860a12a49b086910dba0f3635686ab28450afe529892713f228bc15f8a56860b438486181db15420e9ca718305000211e2182c38b0252069e25b8a59124e27e45178a551442294438986330422139c0d386a9060a0f349458791141e1eb40f986512265430ea7190e10dca1b8c88195b92256467c3588987218612947e8894b1ec63c9497a50c3895600040c690c32c9a2a843f99311145e28841c68f62a3a72a8409c51c38e061c1ca6b95d92b7118d6afb8c0c810b2af459b808512d618d45865185809246141d492690e0250748e1845523a3115caa151c3a4d21c04024941d04c2463c8e140ffa59e064c07f930ea387040422d518f84c627aa8c2d1852346078c8dd86e4a30b468c0eb925f0dc944ee01a91d324f50a9e89d82a70e1145de15d835b29c545ae36a86652a1612aa31dc52905ee18ea8b2c0112839453681595c103bd)) (q (ReplayFast.packedGroup 6 0x26ee4b78045044232540ea8f83004e263e04a952692df00040a1925290db21b448cc1db14fd21b612a8eef04ae357412c8f0b0a623a0c715886d0ee61cb4849888f909e3bf2441c00129b5213e2ab8065200210023efc2571ab913460ed80c903b6325426845d1851a0a643ef45b7811a022c78090dd1d9914c62db884f1b8646ec786885d0a623c2c13085d11ddd217621a8f06909f099478582631aba093c1308eef1d6e5394412c4371e0d1746a7285d08fe701d4393872f1f4220846799055060e481a3efd2d31d991e4613089ea8ca309848c745d1849e3ada2dbc2631ab91656715854f821232d2272d3e724621db427991a88753028cac0432f8f9a076c0c590d28353454452641a7abbe007ca5841158e12542c891900c80f7186c4f9926480f3013c072404384d2284a019c115034e1a54021918f0086115403d81a7022a128c15c877924463e648a685950c820b5c01986910d2a174434384a900f2555c0f2906f03c202a4195819b055e153c79295cb0fe5069e02182af0066010c36e86e50752045415c80150ada194419884550716128c25483552cbe52f45558211142a0f243d8874d030204cc3ef41158066010c0d386dd0dca0ea408a82b903521154380832f094a0644abc956902710cbe08a8033034e1b7402182b904aa1b941d4807b0b2a1aac16b904506c20ddc197411580f6010c15c85950066069c37286dd0d560b5c0d484550e02411435784e507520e2c2db81df25860cac3c88069022a252c412884f0cfd2096a5e95ab15551e4603d80430572165401981a70dca1b7435582d7208a16dc22a87010d5e13941d486010d1a4b0c195819912961b9c5508e4b16611a36a1980c68b6f01ec02182b90066069c37286dd0ef2115438090450d5e13941d492a9035209ec0ec82a70f2608049ba80c72962234c1bb9583072b2b8479286e716610dde0b781630955069e03d81a7022a3bfc1bb411580860ae400a807b010601fc88a949d022a0a9a1bbc1a7094a010c15b82b90272010c22a807b05721de425292231f3245340d48033154209ec08a83770dae07642db4377808600cc22a807b05721de425292231f32453455081150b2a16d400a86e32b72140c3568791017a0bec3f941a7834e010c15c827b274612ac03d87790352005422a803310e61a341ff902121c253146068377049a031a0d3c04309560adc03d82b90ef2165422a803303ca077c96181af2b5e49bca628395034e0d84336956b1819069e1c5892714a204cc0d348098a4a31223bcc0150026006c920949c85af0dfc92082d68b2b00cc358924486ff589c0f241a9855e010e03d837f03be06a40d781ab03fe07940218457002a00cc2ca84a3281211cc82288d32bbe19fe5508a508b2b01ec1bf81df035e06ac0218457002a00cc2ca8aa10d1a10922cac07b06fe077c0ff81e507521de40218457002a00cc40484a50d1a19fc7c888250b2a213e0ff81fd25525712412c97316622d6447a8e01162d165636b8594901301ec1bf81df03fa07941d487790086115c00a80330d1a19fc7c8845305751e4643985372a39114e6fa8f9686ff045401987912b72010c03d9297293607840fe845308ae1b8c355910306fe06b4920875108ee2024af98df507ae128c252852f25620aac12a944912963d8c79293f9147e295c52c85611e5520260218457248201ec3c8929700661b8c3558477293641bca70804700f607840d680332b724a5c021845725620aeca71917706b22094495884f0b6a140c40480bc909f2d5c5988a9116b23b1c47a4825904a433cac8848908f63902412d065104a38948674825a0ca202486782e31c4229a4711480985f6433a3c8c04308ae0ea44c787510dae1c243c8804303b2115c00a9409054e01ec7828eff09551e4602181d90ea21b5c3c88457002a5024aaa82a724da0ea42528497181a127c1b081268f23126cad847518086115c01986e52552411436e83a7075204544dd86af2a1a58c422695e72c764c52354c6e50dc621cc29b90228cff01ec33f468d8a0e13fc89194ce8cff4aac34645b59ca2394a2cec4e909ce2d722a7c8c3149e283c49389e309d6153a021c04308b5153e0ab9066808701ec021810703c9010e021825508b6000402183a9074e00cc03d854f0d2a0d8408381df035256bc93792f72ca9153e22d804300661b743808ff889cb50d4a8681de808700cc03d80431f9a077cad78a3e824f0aec060c29f04e9010e1d3803300f61afc0de80430182077c08a859d024e0a9c3738d8d1e4214c4aaa9487260e411436e8e4b11d24aac357950d1e4a1394406880b0eea209410b95d51c250a9e01f8105200e4e8c0c794e0824f50ccafb888f26ea017c27e85090a9e154c2a5820101fa025415383fd0f2641241698275092a00fc093459d80f603040ef8115075200cc083859c8183010c019807b03fa07fc0d780c109464eec2da947928361b5c90e45b58b6a1b9c084845a8b6b1a442bb85710d164aa446988832069030601995af00860ea41c580c108b5010e021845a8b3b00542ce83cd8dba0f34328459d802a555c32186410cfd0456019807b0e02317c03c404380020ea41d3803300f6010c08a81fb035e06a4ad784b7094611cc469926f0d0e0cac189d3332919045603d8114808701ec01983a90002010cad78115820e) (q (ReplayFast.packedGroup 6 0x38e7c081db01c609841ea40e384c2098c7c081d5029a011412780c70576038c4b78db681c7468c8dd958721ea14047c08263049e031c15d8aab2be6076c37281d5037a13fc0a680450616227400d805f01c6445c9b686ff20be193c1c08ae9129633bc2138a17095d2276022830b234646ecac38f8104c6093c0638aab03b61b9400a814d0152009c45688df229253ac0678cef1202252ca5f952b15d2227486a919711562ac455a84cd161522ae4558ae5066a24aa455cb0b0c6e592a44ec969232e227419f88aa92031b9450b8b4d16e624048cb8b26895f3c547898ee5095e3c42555c1d5029a011404a952711bd1f3607990d903011c2e3dd87c50f7a3e84397870a839f067c0e745ab8dfa1c0c08a4579953a2ac419c8944861f331c2438cba829b48cc0368235029a09bc13880c6829b0ae40a685ab0af201b411a830f04c6031a187c06d046a02a413a808f03260c3a2d5cc1f0572178c0a687010152098491f826d23b206543e686df15562b3490f8111145216ac5488d0f155e20222d5d65b00da150c3b7876d10461c742b28409176a2e449f685aa959b01b410c8cc71852330463e8cc318ca2e748fc851f0a86181c2c0917e955f344c3628d0e95570f041df8a2b1d8905368d18107029a176e1388f5518990c3e60f83c107860efc555894b18f6326463185db061d05360368235008a313c13a819302064c3c0a64aab983e07fc1df81db2a452a466738d0e95071a4453a4a179e623c6c78a86c31e31284e15c8a1687431c3438a83a093e72814551833b157527062998fad138127ae36a946b0a6655142c949bb96b62d545838af323022d4a447c6bf19dd21c659d8b0d07362af21c0c1ad0c460e02436c29904e915e638285791899051e1e283c1189a115c4b84117822e051a42ec1bf227106ce0d98476904b082410689228c730bcc31c8e468fe71a3c25544858c0a12123a5d4232a551ace44192028b2b14cca85858d2a6d14c635985311ce609942ca874b1d62013c00080eb1dc2150c4128ed1056a00c43f948258a62098473945958a6239cc13285948fbf12347e7475188724e1a3a5c531049e39ca298c5311db21d2c20284031aa209c4770474b8d6614c476c8051020e36ec29580eb25e610dc76f45318a623ac42ab80650e951ace0848d508b070bd4abf4531821208d46348d51005e14c476885831dc614ac359872f0e521f143b68a29253e0b7470b810702023b246dd8fab268e3b7c99381e9221e3b72359c04f057203ac03a840508123b6477086938a9619ce29792188a6335443398693005e013c07580750e4e3e8400082b904de0ab415a8ee10a6221c4679469385721024770852f0d2615ec2a584051db119ce63482ce8c77071c4c645d185f204f22dbc03505ee18ec27b90a88b2b102477045839da214a43b987c3020e36ec6438ede8a5314a401792108a63150c28f802f009e159c40f82bb0e5a3fba268c2bb07a609d2110c54b02362dec24a84730a021acca3c844b1f65030e2988e8301863c3429284d10ee61cdc396858301d604240838d5d1b8609fc21c8efd04421fb48e78ecc8b0714c4741803d01863c3429284d10ede208c3b987370ed61f1c2c18dc3103a469478085951aba16dc77e840304e23c2a2dbc4d10ed61f1c2c18dc30a623a0c01e87730e6e1dbc41180c31e1a14948d28f010872473c2228ecd08b6178c7f04595881210147858efd0c023f122c1c583001e00fc6ae85b70b2a3c022dbc5311d0600f40618f0d0a4a13443b987c30b6e21741f045b7881210147858a611df9165626887730f8614c474180c31e1a160c0228e2b007a4cb42448f068b0714c474180c31e1a1494268876f10461dac3e392e71d9a5184780842b29ce40948f740c38bfe030c6e18a7f0ea216fa061c58301d6030a2c1c5831e1609c46ae80a909a21dcc39b872d04fe088477e84efa996006453040c3802a030c75b85951d9a14c474185831e1609c46ae804f09de0a3429685ff192a16dc77e854b284e1a2c92e94c120461e922dbc5311d06101441287f88b0713443b987c30b05165626887730f86211478585839e0e14c4741852b086e499ca1792d909123574201859500b63bf2268c5311a2e3a0a020c04103264e6213fc051080a5102110cdc30a623a0c78092792911030e06182591e15030e06182991d9a0a342988e83192e324c28f82571aba095477782211b8616dc93d876b0eda3ea438e85d104fe13cc2c38583081215942b387110ce6442a110c0c30532095c6ae82551dde0ab43ef8e2b0482090c1558ecd051a08842988e83192a4b6c268876b1f0a3ea44fa883f266e3c0448e809b21be220a3efc5311d0605ec17a9255137519de28f840700a20392061c2571aba030c2988e8304b23c2c994888e8187030c6e182571aba14c474182591e164b6c12a8eef0eda1c743ef8235111e03b42988e8325b61dcc3968035080e211c66886770686276c40e93b88fbf096478585311d06147c4278efd080e489a061c53110da030c12a8f848187096478585311d06030c12b8d5d10da095477787df23c227c477e8847067a24723efc3d52a6646da061c86d04b23c2c2988173018638ac843898f037a1f7c4ddc5311d0600e428f93e9026e1dcc004872d081201da4c7c0010191030e0008c95008a26ec061898f2175) (ReplayFast.packedGroup 6 0x31043498c2a8bdb01b413882651712013c1378c2717de484c09f8bf92456080c1e2863d0bb6308c0758c5b0e4e490a2d1c265027e080c1e2852b24f61dcc39b85a30a5a18f42ed80eb18c6570c3f6948918d1168e2958265027e49ec3b987370e5a1d245fc82712456080ca00826f0716156c1e083c50b4617b4162828325de176a2f6c99b0a5649ec3b788230ee61cdc3b58fa9077e1fb44378bf72bf64b4c68595d50b921c3426d882f0bda237441b875b01d606dc80c4bf797ee01b22d1c52b00da4c4c21c8bb51832013c0bd85a324860bd41ee94a4905f14ac93d876f10461dcc39b876b1f5201b44cd886f105e2fde5da8c19009e04b462d482fabf64b4c68595d50b921a8c38684db0bda20bc82942c58a5649ec3b987c318e62fdc162885498ef2fdc46e8c7696334c4c58c4cbb800232d40ee80a904c604fa4dec4952445144e289812f137932667218e4108f6266a640cc811c8e36840e68e60992f11148104c9588663f8a649c4092975320664081cb038e37c2640cddb03923d3a63ecc7d039607246ec4c7da69e3d3263dc48d20ed318e2c791f095a710241378e448c7f148424386c30c7d08fe9b88ad28387070c004823e98bf145481194c10dc5313e04f80e10845307e2158c1e9893041c04e4c1f886a3d9a555c4891555207e292881e91070534441432f829a0cba60ec51d2741114e073845280fb081403e4bdb829a59320c4c14d031121960a6886496e705347e44b6984e23d525a6c3a521d90a96051965080bb01741524b4b8b22423200bc2b9002d2c460a68fdc8e0b14648f6449f8e0a127a583d4cd2ae916b629185ac95a70efcabb4acd829a434a534c6af0db922866a98d331a9e21247f08ff103cd0dde388870d169506de104820b041a228200bc2ad0b7e042400b41b1ac7e58d46e581c71c69005e0d8801721ca1ac42c8828700322f14370937b14d206dc7ba41b18b220a1c0508b69178a005c0d88acd2a660ddc1034acd802e2f14167463d8b222f147ed40178c7a14cc2c88223002e1e945e286d52596145430d82ad22e5005e156863d0a6649f400b91612ccd005e11185330b221b549f180170aa20424b3382870022007c7cf934706aa09d22c5c58b0bc12aae214862c915700fc08194608f2322ac7348aab0f212abe023949e8f231e447058b07115639a45578d3b114a399c3c882651c15229602780310a464a0c20485430f7652ec9798881225a3e842f3820f26c633ca392c4051f961c9481640918b0202423c8c791114a041c6d148a58f2203ac5578d3b115639a4291881d0fda101470c8e4f114a2d323c8c7f90f2239545578d3b006222ac7348409080a399c727854b1cc615fc2918f8913361dac3b787c71046200446984cd092a104c21e83fa914b22ac7348523103e398a3c8caaf1a761e4445284051f8a393a452d2d90f761c645578d3b220a399c3c8845b087a111472783ef11492abe5578da3020a00fc5698aaf1b46041401f80151cc6098c7058c1d1622393c02d93a3031e4e040138b73159a113408f811d1cba1d1c0614b7384c61fe47054b1184c6382c1388e6708061fe2557c2631c1622ac73485231cc6207c72a82631c1609c473387f91336100c4698e4f092a111488e499da0463eca4b4c44525b922ae4b488ab2376368a455c969115626744b482631a764a0c5578b07849e38424cec9690a6a1e4421685bd0b1e39524b4c99d020e368c0848d3b160e399c2048969147d2c1e3c88c1d14d314b4390908f26b62c424cec791133a24046d1499d94d234ec705852b007a1e44583852d241a38647c4876b0e321f1c3c8845b04b210f44ce8e111c9e10141f74b0794d234ec73384090f2212862df845b09421562534c7911202368c5838e4f0f2216fc22d908f088a39548e68e631cba48845344b5d806616fa583c2711cce100c7058e63086e4b643dd87c50f7a3e843ba871d04da38ec96682711cce24dc19b8053160d267621e84451caa10b48f748e18b7e11a49208ffd0191207e219808d27ce23842bf84332276135485347918bfe39a440f8d3b1eaa399c20487911c16267440e8da2933b207c7aa8e671a761e44705899d04aa38ec20482af0bfe39a45ae8e19014a46c472a842b07e2361c16e836d01852d7640f8d3b0f22382c2ff8e690bc61604555920091570994733481f9156016c40f4b09857209ea455c8ab103f207c72748ab91560ae460e8b091b4600fc9d1818f05725382584c5e31612098c70592310b0215fc70c8b4da39e3952455c81f1c9e25a46d188ab1cc5207e1318e0b007a09c4733851f0bc6100c9d0881b103e20847d087c30eea45f4117825704da384471d805305ba0c1c061900f11a52c262ff8e68960f095c7084ad3a8c23952566c2711cce129488e84031c9d2ad601f9460955f48241308e3a933b38442a1804f005e47f43b58fa1047e1db438e87730e5a147c20491e300ea4a0403c871113392aae21a8e6292df17fc4804969886e398a480c5bf11f700cc53f48ab886a10a47348e550b4b11142d248a584b2384238dc0510e36468244ec8fb114a239492d88f6895f07944c64427832a052c01988d085631864158421d843a43a20b5c16b064d038e0718f8b1e65038e7c584811e51027687a84ff01c6053404e908d1f5502760718fb521ea13fc94a814d0139)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc442c38a270742442a0ffc12d17122e7403c8bc5172200348fa813f170a52644c441cd976209b4654419d833a03ac4c48078833b04b400683c3077e06740e684a91151078e006923c839b0f0c1df90d4833b0cc40368235021209d2096c079001a098c1308651189a03ac000812c809b013c018851d0a861024026412d978a14d403683c107860efc096819d198231c4654894b1eda468c7dd8c15191a05ec1848365129d0676036804f00620f0c1df851d0a86102497980750e5e16f4410858f0ace19c44a58c9f08523292096c06d07820f0c1df8b9d17322e444a58f6d1f762e4c1848365141101e600681ff07860efc03c812d04c609843288c4d000206745ce8b99129607347b680a92346077431d8b84839b06740838b80833b0004075806d0a8614741df8031009e102497980750e5e20842b38671020e2c52096c06d00f2150c096808f0112044409f803d23fa05343b5876f17d62f445e58be710461b14303880123e648a2096c0790a3a00341e083c5006e04b46618c29087247f440e876f1db6208c0848c4d0bc63f847f18c6518a632e2096c037015201e40ce8c3d23fa1db438e812d081207345da412d80f214740368543006e47f4054876d0e3a15942f181cd189a04b407593c4839b01e403683bf04da32b42a1851d03fe0f0c0848c4d0bc6158c60e867119b2252c02d8193197632044c6419d815201e41e083c5033a15f42c082851846207420484031722319c02d95a9200631b20cec439006e02a403c851d03fe067441388290f861dd494183e123fa2e2408480b703ba18ec5f7419d80f2147421c83c1077e223c2d84079801a33046878a910a46067461c803d1f121dbc4118079206e073468940799a1e531c21c8078839b00340ce8cc118720f041df80890872223c853419d801a33040ff83c3077e09843288ca9189a00040838be312963db48d181dd0c76305205bc4031856016c65a408984f201e60a6813e801b09940448b69001a09bc6138079016e2fe4a558c2900da080c1e081ff07860f141df81e3186a07343c4800128023edc6128309135626bc4d388af132e26c41b2903d0f0a502a044c00d016e30a43488fd71d2101e60068265022100365fc806d0786089c006827917d6023c5e582eb04de2a5c5e7400d84de01e4297800d016e01b411a8271173a031c5cc94e90ed61dcc7d087c301121a44a55857b0a962e840298309172646d47db8ba909062e12096c7f9017310dc5d640898a56499c5d6407984e202dc137800d0ab601b411a80c700f210e42168bb5190a2e9203cc22707860f0438f8a290ee61cdc3b5878d17322ee403683c5077e4a942408ba9236a2e4c1848a7b254e2a6454f942111190036137806d00d214ac11a83c3077e031c00680b90a5e022465686910af6152c66c840515e201e2044c0b900da08d403480c717f21a44295803d1f121dac7d0920b2956152c0968405193602248da8fb7199a160c602412d80da14ac1e183bf0ff201e45788ad0817302dc11383c307821c7c4fe80b70e020f041df86e119de0c3a044c06d0a76152c1449154801b01b411a8069018e02dc10e87010b3e01b440e84050872266c9f3876f10460f141e08c5304fe1b7c3b887a10ee61cdc027852b007a0864044812d025202e403880ef045243bc006810b033a08ea096ce9123cd022639b806d04320044044801f21de00340de812d1d22053c601427f8a5e1a442bd8a750a961afc4008cc8847709dc9f3876f10461dc43d0822707820f0c1e283bf0516486c2be9487246216c433886910e1a136c50d871f06d640dc27c8aa484530f141e08c53011202341458cb90afa1434a4390371f6e19c43488a1a817301b495980b902e649d210ed3e70ee61cdc21c881d080a167c295803d0bb603ac00091d50fda02e41628c6918ce06f43508a60816f2fe42ad83c1078a0e2c2d1812904ca48fc10e803d0a5609bc138827f1f12167c3b587730ee23e843c687371056176c07580010a6210e440e87ed016e02241418b19047608a45c842bf841612b211dc4390a5600f47c487730e6e318415f886f0416205a114c06d009e0f0c1df82dd0612455411d84f309ea172c91882c900162234114807121362542298d23f04f22fac5e582eb0c0e18fc5ef44ad88723f849698d0b10de3da426d870d20321d6480b42bf8a5600f47c487730f86215421c87370ed63ea463083511a164624437427f97f2168c10e8b6904fe14ac01e8f890ed61f1c3c68fa11f5248fc1c5855b00da080c1e183c5077e0afc296863d0bb603ac63184ad17022f2c5e48bcf17ae4acc1848a13107e05f458d8a0a895b03ac295803d1f121dcc39b8ce30fda522429842bf80da32445da8cad080a0c2416e8cd922aa511427984f519f60b2408d849508e6002ca3c84ad087a111420d8cea84ff1fe439195cd03fe404c2df84690db6426483682be843b09c42d1826517f22f0413f821d01d6176a13fc4371869087603682651712013c01b83c1078a08745e28c53187a30bc9c38fbd080a10f44b88c2a843b099401b8c23043a205c39c87c5190e30d210ec03700da0f045c48c231882013c045881724e21cc43998c250e52087413f8c31185617b630c8b7a8b47168c132813f04e22da4137806d17de2e249098c27009e05ec2f68c3d0a4610e444085d1080a) (ReplayFast.packedGroup 6 0x473205cc1ff1a62100c71e8f030ab609b47168e43040a4b74afb911d0cd20f5425184a51c8211ec05c4205801a016c10281f91c8e02c4222844d1c7e207c6cc803f01324e8c73e94f4840707e47238e43086a32620ffc1ff1bfe08a413e81f91c8e08746cc843903fe080c6ff421d83fe37fc0fc8e4704fe07fc6ff82651c8a093c7079209043909fe928827e84fb09f4722427f955e38fa13ec1ff04ca37fa0ffc1ff1c8a102411d87f884f3003488f41ff8476089c0fc8e470a4618041378e2d1c8607fc297869104b215ec707854b009e38f420292d907e222043dd833529d908f62438790847707e4723822f886a390a10ec2611c5908160848d31040a08a40838d9903f2391c075821c845310241328e44840b00340838d99021234c408082b5000207e47238dff045210242028ad31c8a38f4716854b040a4c54297804d040e361c70a837913ea24748db9483266d08a60fc8e47020e366440e8dfe843b093c707804f0ea1081615c826f1c5a096470780eb03f2391c2a582650af64c546ff82b50d223fdc29292b31b0e530a0ffcdff0f22361cb0d41f9801a07fc69882631bfe25bc6cc803503f2391405882050bfe042422d8469211e16fc25083d50d7e100c15d8e3d13d647343c88d871c82234c421420583fe09b469841ff83fe25bc6cc41ff83f239140ff8dff0a6a02a4631909f040709841278e2d29ca383a0ffc1f91c8a102472184370ff107e62fe852d18c609c41328901213e34c46ff81f9080a17f471e854b284e1a4434b87911b0e4a942438e4283f300346ff859f01620fc42fe826f1c5a361c34889c10c71078e01980c8839b003416741c38ab206fe0008924836f59a44fb419d85de0b6c1788dfa82b701fc0cc4155929a0e74483414d876e0ef4544413f841e41fc8a9412da582417a08ed10d13190446006811c821f01fc041924e817302e4925892a81732be44bf40b78ee220ac24240b3811a15fc89a408fa24e273a044c51f24f502160db93a909c501e603f8083004d01b629180851fc1013629580371f121dcc3e1885508721dbc41187370ed63ea43f682bf10dd0036006804d00f22ec4131806d027e05345f1406d801a013403c8bb104c630e40368089182a48fc1368c8d19520c2416e9214811301e4006804d176207fc0548079001a01345d882631872531c46e8d131f76323417492d51a0501e6044826d016e023c059804d00f22e245c280b9176a10e44cd8489175902e63148bb90172237205bc0890166013403c923f04da2e245c980b7176a46cc31486bf177224bc5d640b7809a02cc044826d1712023c9f38773084e1f0c5d68c871771023e04480b3009a04fc0a6826d170102260598089040602cc0448c27009a2e64054808f262632b440e899b0806326c084805b196a2ffc2448ca4811f0224026821c811302cc0f181ff01660224096800103c6023c6264089827e0534044408f800205cc054808f2b9a178c0c980b718320bd495284891a0d02de03680372976100c28e83c1078a4f9c91884e52bf61dbc2be857f0ce2208c1428c690b5e319c63b89690d7e4242047c0370bc601b461e84392976100c05b8c2b17de484c2e88c411f76309418482df021e115488e40898112044404782f717d5043e247849518625114308878f021d023e0368543011e0224088813f007a08bc0a6876b17d62f2c7d08309038504b600680b300da08d40968274828f219c65a412d801a0f0c1df894b1eda02240548079077246f2059c04d00f200341e183bf04c609843288b99189a00040ad894b237a49b47b6404d80f2003403683c3077e013c09682610ca231340758001028e02a4059851d081201349798671129646fc98940b3989a0004075826100da32a4059815b182a490c0aa872f191a1f147dd8fc71a25056e1e183bf23463db44a5415580da0c241e1817b05be24e20a3c12d0ca231340068147020e2f8a0a3c00101d6098403683c3077e0134338894b020e2f3a096c031001a01b41e183bf23ea04b40478089022204fc0a68be317d62f2c20482eb194646448798adf179d04b600691f500da01a411a83c3077e04b40a380eb00020134338836104e9051e00691f500f204b40a3806900da08d41e284d0828f01b420485430062178c6498565087220843ba92db0bfe30f2096cc39025a03ac0a3412d825a051e0548c4d1312178ca638d0f152248c2096c06d057202cc9db87ed080a31c40a38cd4816710dc6814079801a01b411a812d033a01a413a800d00f204b45e2819d00da013c01891f50e0e08141da83bf066207340ad8b7d198231c461c808b24f617fc11e876b0ee60a3c62d8737250a03ac44292b3016608240aa885c82b701e42cf812d178a0734006819d00da013c01891f50e0e08141da83bf081208a45bc8c291846022c2ff928501d6000403a9299009a48b4393872b051e0a447d08c5b0e6a17ac679815b016620dc41281bf03f108a603684090a86013c1df8796839b003403c812d033a01b4027808f0112044409f814d17c62fac5e58409200a17fc917419d80f206740e6821d83fe2e62101c13f029a2f3a0ffc109131107360068079178a06740e6812d0b3e01b41e083b5078609b490f8b9d17122dd45c891fd0ed61dc47d487a903fe053491f8b811726022c171836504fa282414082910bfe)) (q (ReplayFast.packedGroup 6 0x234c52189fd2b0a0fe649c8f3e835f16a4415844f08b617541fc419180ce129400081af0f2a145422981910b9614c426187790f51130e26184491275114e03387950a2a06bc252803300020a9c92087a9231a3efc22945158dfe4b7c857445389521924469879887f34ef49a5847282d721ec063414594f60fec27181ad2085050e252814303fa113453d4143894a081403380330002050c10381df0e3e017c0f085cb0e52057c22a844b10ae1ea422984c310fe20820a1c4a5006606b40d7814307f6410c271414380ce07ec2528033035a06bc410805b03320cc42d48205095211540a2860f11a605ac0a1888b137505ae01985bf15420d4c0b54145894a00cc0d681af10420fe4225845500ce07ec02d8199066216a410290ab0952000400a81450a2a16e439683c111a6564c0b58aa1137505ae25285a900ce234c19884a9006600043c695591376140c1ac8a7515fe18845028f5915a90516225806703f6129401981ad035e208402d8199095214048208353102d050e254800111e9019e25284a9000200540c98195028a050c0fe81af222a16a403390ab018e42ac0eb83d5035e06b40ea80330c92081422d844b07f2210c0b5863d15422b2c9728f631ea23d2c23d91008c7b3a7cabe4067832a050c0eb83d5028a000400a9115035e06b40ea81fd0326063425284a90066019c2e786df292e18f236fc143035e000425484a50326051400a911503fa4db4498463d8c922a846e4863d241608dc6f18b7f29fd18f63248b4515fe37722e7c649159658549728f3c8287289c2528a970a0e1c1c0a281430dbe1e9c000801501c206540c9818d095200cc22d80c70b9e18f44138a90952f000400a84a50286051436f8c4f144e1e9c070819503260634254803308b6031c346863d152317f432485ff0c022a8456582372c29289e0a181450002005436f80e1144d2a269da9369255929f610994028477000400a808300fe08ea47acb31162e2d645ab8f5911e929d653a8ab094f7017c1fe4a75964e2c7c5908b0123022b92530c0330c91289e15b845a9437017c91d4a138816200a505c2ad13cd2826504895706662512504c33f06722a724ddc9bb158d27ae1d786af0ec526ae36d80b11355276615082ba836306c44c649cf85ba0bdc06148699b6a072475442ed85da21a43c889c185d2030a434c2eb10d126c6019814a8bbb23545568ac327e62afa122c5dd04890da68088369033e272a1ecca3b124628e41ec8a0a935f2634106820b117d00360068c5e8563003415845ab801a16aa46fc00d11bd26b60069580933b00344ce49ab801a2702110c00d0441269e00696228d67003435943a9801a0ea24cbc00d26f9262e0069578931300347824115801a04524c3c00d2c41165600685948adf00342b742a7801a0a9a0d3c00d034d164e006859293070034658497f801a262a4b9c00d241d06d600681b4870f00341c34971801a573a4b0c00d27292546006956e86f300341bc494f801a276207cc00d01f125060068982927300349e34931801a594a0f6c00d03d924be0068f9a921f0034a474907801a4172472c00d2abd23760069606915300347bd488f801a55c2446c00d1d712216006932a90bb00345834843801a261a417c00d2aad20ae006960290530034a864827801a5862412c00d29c120860068b04902f003494347a9801a55d23cbc00d16251e4e00695de8b7700342dd478f801a491a3c6c00d2bcd1e2600689ac8f0b0034aa64763801a579239ac00d2bb91cce00695d88e630034a9f4665801a1992396c00d2b391cae00695288e530034ad8471f801a4dd2384c00d2aa91c1e00695728e0300343b146df801a549a350c00d29e91a4e006953c8d13003469c4685801a1a2231fc00d2a7518f60068f828c7700348d545f3801a17ca02fc00d00bd18e600694188c5700348944629801a542a30ec00d168d17f600687928bef0034a6045eb801a52c22edc00d267517460068fb08b9700348d645af801a4f3a2d4c00d2775168e00692ae8b0f0034a0b4531801a4e0227cc00d0c391396006942c89c70034a0d44ad801a350a242c00d2279107e00692d087e3003496543c5801a17da1e1c00d0b510f0600690f8823f003408f43bf801a401a1dec00d20690eee0068684877300347d943b5801a3eaa1d7c00d0e11081e0068206874300346cd439d801a107a1b5ca410aea278211ec48904790d96831800d20ae1872188c9330ac224c2187c2dd05ea389c2018e1e85c734cc17a86e685b70b7417a8e26859f28144fb8a0313f6124c4ff42c994960d0c49242c585ee1e4215fc6b514850a467f59282851f083c86d428b824241f205fd259203644444c683af017d0a26006886701d2237a140c2b506b60d641a68a57141e249c52c89f91186055c32b8711041e4d5c528427f89ce0eea13ec20b041a258400088e484770034a6a422f837a08bc4b9890f128108be0978131158d03ee36e86af01f508a621a92a4843b003496f8445040a28649ba849b252108162228bbc8407003424a85a883ff186453e41f9832a0c2a05cc1ff1a62095c0ff8d3104c607e47238dff017208bc3fc40b983fe34c405c82711c8902e66ff8e0f043207fc69881f91c8e148c2a184031c7a08ec05c8e150b02345c4cd876b0ede204c41185b10d7e18ac3c8820321fa) (ReplayFast.packedGroup 6 0x88406c8be917c2032e21a80cb28b114865d78435176d13ce38c835c87db0acc3e8932c8443068c1f68521044200dc21c901f07ca1f0440584f319ea08840d183ed006e148421c83e50f82202c27987c50eea1eec38c8fa90b9e33942f88fe51d6a0bac65e8c8b15724bc41b18d0b18dd17c62d78cd3186e0d742db8baf04a231522dbc4eb09d24cba110c60f0be2068c1f68521070e00dc21c901f19ea08845d7827104c609b46828c37194e19d42db42218872088401b8ef907c233943dd85af0e320d74669460f8be2068c1f684e90d8a18bc1c38cbd006e10e480f8cf50c1e2ebc1108b3309462ce2307c1090c1d0886202840919a6341430082208c1f0054020819325c6269c07b45f1890e068a207c08d09d6139c218944b0cfd0fb60d1852701b2103c66d85f119fa16bc67683ed0b9d17c606c81a3090251743f587c1190e3422207c0d9081e34440d18d09190e1eec38c835d04e22eda207c0370346036420744f388765162207c5a907db121c68440d981b2068c29383ed0b9e3be42408487070e33d439085ff0b1a11a46828b7b0806334a1f6c0d907da25bc0d18bbf081e121c5f0440f881e2f8220ac1091705103e27584e709d210a42f887bb0f821c643e387e510161054209945d09be001c2798bdd0d7e0fcc2078bd48be310a48ce925f1785146e2f8935a81b303640d1896f17b20fb4605851b19c9163629685fb238a423c9ad899c8a37139c6438437090e1eec3e087190fca202ca2e84e119c206f428d8ccb06ba01045d3451b8c1e121c64387bb0fca517467086bf081f103c5bd43ed81b225bc0d184e707da146c2468ce5190e10dc2c6451b834625bc06c83ed0c7a146c31046f18a6a1b7e2ff920c8cff139c218944e87db18f45ec83ed0f822aac5f043ed8bfe202c24685bf0d7e0fb45f0463d8c7a0ee45f2463d891a19fc1dc8ce88b1b18f43e043b98bf614b457a908f26b616341dc467f8a4e173a31ec1c928d9188624685ce81b3163c4b781a315ea17fc2df86bf01b22f94682860f89ce321c21b8487279503660d1896f18c614d45e9850101b112ee22484bb0739036606c860f090e120467a460f8c422f543078bc28c4300dc2d48c2d199e51743f587c103d2334a06cc0d917aa2f845e184870c1f00f42d440d98bfe16fc35f84e7006e03642d48cd3190e10dc9e540d98bfe163c243838719a641b420184bb094203641ce45cf885a514c3e892728b73517430287e5107a1d4a2d7c495040916a620194f909873fac1f544b584e234121f6c4e70852137a1c3c487091a304a0f0c40307d5068e0f08d19034625bc5f641a389d6078468c81a3070e33c41f682a719be17fc5dd8405165e115c25044538a6a318a1f6c4371a190f16a3287ce870f068c5dd81e11a3210b4a2987d90f8e17fc3ba87bb250634542968265241a310c1168c788347068c1c38bec8347068c1cac05b07290e1e0d1838719e2098c621852b00b613ac273808d085a10543ec810904da1dd465a8cb3253e1e421cac1052746019c06443878346078468c82a7a996027e222809f01461c7a0d1c3870346337c20183eb0e321eec96c917d1a1a10dc11e886517d9078615383c519e207846218aaf17da10e4222839509d62cba1e2c39503c2310c2918ef908560acc5f687d50f7e0374083809d0f210e560f08c4304ca34541ca840917750a9e66f82a7078a100c68a43c583c251521d4c037047d0a9e1538bbb072b07841c3c26318850a9e0f08c4309d613a402883ed0f961f541538bed05662abc67842a789d613a402883ed0e321eec015823f8a4630420f0c1e1054e2fb421c823f19be1014a5c835c847f0a9c5f6881d054e2fb42758387047e33c21c3c1e1081234542a5844507f6343424a94b508f63402153c1e1054e1dac38c87c7056633c4083835d19be325c2228597070e1024102845b1a2a126c1e24387854e1dcc3e192d9086a34321aec4eb09d2014420283ec856710aca2b42a783c200bc2928f8883c32eec0848bbb03462eec0f08bed08724f9c3b587730f8e1f0ca2992d919e2100c66f91e9048b027c1d4423f882e519c3ec41e183c222ac67841e189d6139c2bf842b082630243ec41ab8fb61ff422186f109690646038828f21b205fa0b2c285047e16bc283850d02c605920b5d3011405050e8b8879680cf00042528191035e019c254803302861924469816b035607843cc423ba02a141c12241e1835a0e8c0f041ab82c6222c2988fd482d7019c00084a5032206bc01984a902861924469816b08aa077c96181fd035624c411d888a835716fc33f41438066019c0a1940d03c9050e033814302c614c47ea8efe828705ac22a8001095212940a1819103560aea122d0152a9620a20d5c0e71f2e479480a8829048a552a0b5c00108b60abc033803302d6077c0f281ad246a019c0b592c303be0a9c11d907282d705ac0ec81ab035a07ec153819100ce453400084a5035e050c2548033104a3f5402390710566222c1ae826f070e234c9ce42b38002116c2ff85cf19de140a0b5c2a70322019c8a6800108b612940d78143095200cc35085cb267a031c0b5916909fa141c84882b70b82234c1ca42a780ce00040fe82012a5a077c4c580672a5a07f40ef82010002116c2528191035e050c2548033056617541539241104a06640238649075a))) (q (q (ReplayFast.packedGroup 6 0x514c3eb880b04420fb41358387072f1a442fd89ab15050e1e04f85cf0a3a07ac682867f182d088604f81f728a61f1c3dd81eb00460f94609847b181e088460b851d25063be45c384030406301a110c1f7004625fc348839713564ff411084a5070d0f960fb802309ce12242418cf507ca34144bf839700664ff4252939f138d0f960fb80230a3a4a0c06e8baf0806334c101c495223a113410143978c3214bc4bf869121321abc9a18587092e5742139c483289908860f5809f1816306c2918ef883eb100c68841f1894a41aa0f5c22103ea019c139802307ca129488792210252008c31386f303e207ac37684e9221e2d4c4e28b6309920e5c3ae43e584e607da110c1f500ce000404f84a5044107de0fb809e83eb09cc04f81f503ef10b421b8ce483eb07d42758b2f08ae139c59a84e9166609cc04f802307ca15620fac2730252008c27584e9070e07d422b83eb169d07d6094838704e6008c27481f507d625d20fac129070e07ac0fa81f7032213a447b827300460fae0a583e5a1c2128c324438789d6139c0f581f503ee2d444bb8457032223e2139c273054a0e1c22a83e508ae04a401181eb03ea07dc27483eb006619242518b3312ea064447b43eb84e60a941c3845502960f9601186270df21bdc37684e9094a12a45998b5f27d62d821c3c273054a13ac2748387029612945a74387804600cc03394a128f50cbe4b3806710cd09ce011858f0a660cbc30c906b233e09cc25c80b10cca41ec9ad432f80460cbc2c7853321161702197c02308aa364a152c09f087210dc6844291804614cc2978d1108122eda03dc07b1f4509ce30c85e484d7306c684840f19d909a623f944c8443139c27489d30b3a02bc481421d8bfe51da02bc3eb00ae2eca04fc21d17d2027c21a8be082271844089846c813f027c1348b82813f008c04f822112fe2f9410e8be90c4e4a0c45287bb178e1c643e3835d05662f542cd8bd884d3027c5df8267821211e2110c023013e2efc1108be108f62f7430c811b16f653649678bd517ca348c5c1829107d508862748b53094a26c210ec09f177e008c299821d04421b545f0847b17ba443c24b851b075d08862f98022843b008c299809f177e08748878619092e099c36a86db04422f841d780b10852175c5ec9391054a0e72133c09f177e008c88784a32381088610e809f177e008c887849517aa139c35f803317c2010426f8b8309e6201210ec0230a66027c5df84eb09ce13a45ee8221043a1eec38c87c70fca1194235846709ee13d43018bcd0012104c112927107e62f64a35864d0d6218e45ea4221804614cc1108bd904ce1b5436d908b0162111c08a426790a2008a110c42917c10876011809f177e46748d18bc28347008c2998c62827b163c4d587a4813f008c5f0809f17ca25fc34886bf13562fa407ec4e7091200ec291843527c1027e5f0809f17aa122406c409f97c2122404f8b8317c2102407e409f97c213a4244809f0c5a1eec3f2944d17ba12545a9409f88522f6404f91e881fb13ac5988b3d085211145ec40d98806032e2618ff280af13ac27494468047015c01180fd044203640d1848709020e1c6848be119ea027461b80cb0ed61c643e3835d056609a466940cb8a5240e46538cbd032a4a7202bc02301fa03640d18527006217c402b809d027a099c065946319da10a41f2821d0f8a1dd42944267804600c42f880fd00ae011406c8d0907da5184672421d8346149c1f287c11016036427380cb09be32bc363832f1989015e01180310346015c133860f0f8e1f9410e945d0be203640d184eb09ce09ac0658cfd0b5e125467684290b12104c2ce8c750afa200c955426b81b2342467a83ed04d316bc6724267804600c40d1852700d203f406c876b0f76214c1f283e3080a085c09e821d04d6342468283ed04b209a41338ce484d7008c018806901fa03640d180cb085234441348ced04b2099e0638fc4843b03640d18cd30196336a09ec0d9034630dc0658c3e80af03640d18c130196306a011c0fd03460874011848709020e1c5d78cf5196a010402ac05700aa2c42011c21d01fa03640d180231a122ebc09e8c13013a30dc01e83ed19ca54240ed86e5197a1b1417e8ad6827b036468480fd00760fb455a8ce48047087406c81a304ce00ec0658bb701b2068c01d80cb01fa04f4688825f18ba00fc2938273195e008c66d85b70f9e1dd494f826b187d008e07e805b004651d209ec03f034600ec065801501b216a466d805b010e05cc0c781970a6232bc01382f90b72042c67e813d0b5e1882133c21d01fa03640d1863d082a1d4c01e8721013a306c5c38267086a18bc60087e9100a201c33a8c0f0f8e1c7449b82b3180e16bc605475381b2068c06585a918362edc41a8cda882b03640d18d11082a00f4065463d81fa087431e82650e4303640d18c3f17e22e2c3178cb5244a201402d8c210e3216dc616463d81b2068c01e80cb183621945db4621885233b220acc17013a30ea10ec1a3044203645f48be1170610d424387e928b217c4402803b007a1c645e18251178e16dca2f40fd81fa041c110841481fb08840d1862101fa121c0838be081fb00c40d185f107da03f40658ce5043a334c202835d1fd653e2065c527019518be21a94588c43088406c810717d1183e202835d1fd61f7a2f8c1a30a4e) (ReplayFast.packedGroup 6 0x336a005c0030012334c0018009193a335c043840901ee30b40058c070912477a005c0230016001c887849901022f6a005c0030012335c043840901ee30b4002cccf08f60012004c0d90086021c03480f701ba00246828cf90016032c0828ce88197001c0438cab0b06305c022847b006201a4011874707da323c148926509524582005c00901b233e404380431a0a11ec07b8069020a2cc42148ce88013037406c8043010e01a407b8007081204140048ce5019625bc6844009881200c427584e709d2038423d885321ae1eec3e287bd0f8e1f94397871d08ce1194005800909ee13d403b841b20aa0d0c65041058b3609d2070cce10196038206ec0d9010e03dc00384eb09ce13a461d8c33186e102406e847b17e2011459e889716822d0c1fb84451f390366021808700d203dca8a82748087008c27584e90d2a109c0218d05182e122406c8cf9092a26f45b584ab024611342e540d9891203dc61d80870062001c13987eb0f82287442f84291a22169467440438046109c34a80870812036408280dd182611ec0214105810e102407b8c0f186633d4244872281b3001c01184eb09d212544de8b3f0956004c00f845700ce0312043c0f70046139c043826d171604642138baf170e12248ce87c11016137c35f88d0810f000c003808717360e5464e4087810e147407b8003004603645d18b8b175e04143b987c30232467450e8489175617b45c3411980062e8c5d780070a4210a42d28ba6820b001c514929f05ba0bbc5c38b951ff62e7a043c0f70006001c66b8bb31876016c082803f0a56341466e8087002a01ec60b8173032e009c2448cab0216464a07bc02324da001a04dc07b01350376241945110a5026e082809b00ce4562040c11b008a00049cc814903aa56fc040816d040d032e92887d10565026e02d93a28087008c27384e910a61eec7d087e508ce044c0858bfb268e0c1c18c804280af01548a540058a3a00c41f1943d0f89000e01180050c325364001800700ae25bc0fa40578006026c02b84030a46307c67494570fb21f4c3ba87c9019616dc62c825b04a232ac94f8c3a80af00140018057081e026e20184051765015e4558006800b000c00280070806101467c8bab013e097c01f810519fa31442db87cb0faa0acca308ce08007001402b809b19c20384291842b01ba000c619835d04c62eaa070c00712de33f206ec42b05661f4496c409b800a015c003809b01ba3f545d540dd800a015c0038aaf186600f4295810706ba1f3c38c872f0eea1eec8be8cd1046205cc0999241252a303a06cc097000d015e0038057012f041404acfd500f7025404b89ac80af036403d80230c32001c32586950d2232ac02b8bb30f9e00c43978cd1242e05cc60b80450615036603d80230c3214742a081e10e32206c165864a80f7008c28b85050a5e14dc03d80dd0b6e078402b8c591876036496c825b0f8a185465540dd800e1c643dd92d9205a03745c58bf116e6010402a80f680f7008c29980e1023201ec676411988523422070c42b086a339403dc02309fe1864003901509764082021ccf317e90016002847b0906117402181130fde1f9c3ba87c90195010e1f38c13000e008c27584e709d2011464582250efa0464938807b181a46340708b6e800b00143dd87c50e321f943ba944d0195001601184e709d2010ca26846708ca001408584f10c060f8c2018405027a53645d9413da59e305c04f8c1b10be304a021c7ef0fce1dd43e48043019707842db80cb04e203660038c1718b2041491240cb8b6e0d745c78b8701962ecc20180568197008c2978691013e094c2139161176e2e2c5cd8b95007a0b749e140438fce1f242db835d0fde1dd401180d901962ecc5c7852f0d22027c2a6825d176e15ec0218b9b0a464a7c5c540cb807603643f387c90b6e1fbc3ba80cb18b2094412d8c3b195614ac94f40cb8b6e097c04f8c5d10be0faa04fc3970045001e0d181f7013e008c27380cb086e001c0f581c909c2201440587e50f8209a442a862d03fe0a9c66b8691027907fe0fb8cdb0b5e33f20f5c1f703d6008c3138c07088a166c9b382a703fe2fd460d8b87114a305c29786910a9651e42bd849b0bea15ba003c09f086e07dc0f5802304d6001c60b8691027a306c42a83e50f75001e04f843709d6139c27481c909c22014406880b0e321ce43e0926709da0fcc00390ee8197068c0f58c13019607fc66980d9096907fe0fb8023088a016c95f8fe929ee1a242728b6d0d5e1912065c1eb1826068c0fb809f00462ebc1108c37019607fc67a944d0fce1fac3e487c106ba214c42a8cd31a0a13bc68440cb975e07ac60981a303ee329c1528d050812214c065920919a6166c62a42a5975e08841328c36844307ac609852b054a088494f8ca6854b07ac60981a303ee1dac38c87e506ba513466985af19e9088696d826f1a09068e0fb82210912120c67a838719a6104c682826b03460a92209c2210912120c67a840f9912008a1f5c35d0b6e2ebc12f8c54844307ac04f8c13086e11ec6078387180e09ac1108c1687cb1c641ae85b7170e097c5fa43878b5e07da135c51d013e00dc20184c307c1088601181eb182611ec6448c0e83ef07dc0f5809f0046139c1108ce51816072424484e110161f04316885519d20e5c676422183ee07ac04f80370046)) (q (ReplayFast.packedGroup 6 0x342c4098363058e180c16c8e1a80eb25bc09e807501b7180406d40759c6a0a4423d8e33027a01d4152825b040638ba12dc25b1c6d0a9671b8dfd1c6a38e421a8299a20a34ba12dc40304b50a4671c8e35086a01d44cd8dfc827b01d46fe803d1c6a38e421a87910d8604543e287bf0eea208caea8e13027a28a203ace351c7210d403a82651c6e189c12782631c1a2294697407584ca38dc1418e391c6a10d42918e4b07be1eec3e282631f421cbc03a8d2e850710241414075a07e01d2142c24f263e3832141c2631a5d09ce1278e0c84d7099471b422d84c637f412b82711c6e147c1358e13021217fc480845b0b7e365caf9822d05761dcc1ea87c31c6a1b6c11e926684d7098c00b426984e238da12dce391bfa096c3fc425f9e06016c22289691c6a0ff4334847b1c650976300867280eb02a4132824f1c6e3834027917b19e601d403b820f01a2055c3e6425b886a38d209ecd8705da0db495580990a1a04f43cb425382961e42018c037006200f468e417982f207d4b0241799a7e4b1c6954145828a05e4486425194c624a41a28a308463084c107892284470ccc48f41e784da07320edc159041e01c43f841b982121b9a050c475264e403a00bc1b90bfe16fc8b380a1002e17fc15d8591050a076c3ff41b9908a21b414e8b4b0b221b7c27e81b923964c5424d8997040e50941d741b9853217fc00b86df0556116c2808b4b1f2e3f4c8f2918d03720e720edc6b10bfe005c2c8822306da076c15d829d075e1b84299900c83b70db41ea4179826204d449f4145826204cc4cf413b809250ac019814e81bb13140a890fd2825033638185f72b1902f622b82ad020e02f42a382b90b16033455040bd85720ad42e2855b0002249c52b8a2f0422498402bc33f13f100e625482b9012a032458482af0c0217e415b8651013602f4019803927ee0ae42ff80c9055e02a40a284551432140a01cc0570572180404a80392ba634ca01cc2b900ae025430085ff1aa60abc58485f90ca2026ca888d4f0b02212405e94ff279a0adc06485e30252079c01c876b10123ea43648455252e28647ab93650722413205ec2b900ae0254064860103b602f406e8d32817b02a42ff80570c020abc15c80c9012a0adc3288b090bf2026ca88838b03b608c492086710bc611542518a19131605c41838355017903762ff82b900ae180432893cd012a21241578b090bf2026ca8881e70eda1c743b887a10ee61d242f180391aa6353c2c088090152032415b838b03b608c434d81bd248219c422a84a31432262c60f81710ac60c1c1aa853f0a7a1b9c17a813b068e51fc0bc83b7079e1edc06e4231a79a0ae42f188a1028b2c344768a8b217a1c3c0198b3a817b4f342da80bd1e4a0bd494f87710eda1e8438e83490ad205ec60f8d8e813750e431f8f6104e9018e3898a7c80af0ae40318057013607540a280c7004742aca19849d0045051615c81952ba5026e359806380c60ae492040639612026c0a282b901920abc1aa835f03b2018c01185fc828b0ae404d86950bfe1b9406484a30289026e15c809b018e128c855414588aa4a5c0a242258f0a325a0c4c3af28261e4a02bc18900ae476a110c23d296907fe42e87a90bd64fec24b84bc83f311f423f879083ef00fc9d1930d077d07d617a82c483d7504c262846f0839078e9a6923083c30b244fb416d8872266a08ac52727ad03f607e85a3003e04f408840a781324562040c44b271d00a60b680810c360dbc36d86d70716089415a8109022a041c080926f110e081c1d3816f064a488c06582b91dee18ec0a9836300020ae407584572c1e2a84053802912b627dc289896a8347164c22d416d83c200cc0d1926b02da020430d836f03c6032c192832303d657cc22a82ba83d7116c06392e3040e0efc15780e883c717e499282ba83c300cc0d183ab0102186c1b7831b127217e4151820683470f4c30d93490036007c00983a529a605b40f18081044a0444a57813d03460c8c14f93ad0195068e7af959682db1b6c0f180330102186c0b683a526920d3c93894d302223efca57825715424c9c3aa416d810212a436d81e30066186c1b7926b07560b348b0852f0a6e05b40d180cb0cda0c8cad981e1018e1a84a5791d283c30aec88b808304e9068e38185f913b242d20b6c9390b9617e415140818c360b54040811582020442040c61b05aa46e400f83a5074e3e9c807836f0db6078c08a9565131a28bc52a89f914a2020422c41498936205a08ac61b05aa007c8dc83a506da3e9c36b8225022a11542c982ba822b109496484ff022904f614d82828247122405c41198572005483d4113851a21d42ec410580224aea07ec29d26e1000e001910a81ef000c7d740e180061bea06ec00310310366001881481971b5c1d7409f809e150c385408788e633dc2384081945e0ccc5074043a62a008e22682068017121ca8d4009806651ba002ca4d119a01c449a40038046001429780030a961a4491b400789360812001c0230006001c004926d185900260018cd30006001401186910a5e00243418cce8013000c002809f19b610d401186910a5e28743dd87e502264584641400581ee000c0048c2d19ae021c00384090016010c603804519a607e40024043801603dc0018009185a335c043802319a6122486b82fb11a232dc35f86db01fa) (q (ReplayFast.packedGroup 6 0x98c75743fb84da3ce21f8c2711efd0f9e5b8842c87130fec1fe850928b50cde2a5920a85f32a4c4938a8724b62a52176c6a321c5087e52b8a6b07ba29220e1c26f2c5106be17683f105ee0be20b2ca6b14de169c52840dd82ca12a42528067000205cc1ea82b708b6098c839888b033243440af82ab04ca06bc10f88d31312448c9ee83e701ba070a10fc26502ca0adc000845b04c6222c8398067019212a4252811d14860f9c9ec84450e0e423c5508af316b20cdc56341af835e117206ec0c9043e411c1198537224621cc9a382b101ba5844008828707121d521f3c26502ca0adc000845b04c606640af907300ce0324252821f1a46290c1f38537056203744df93f11b390f9e5918481035f06bc37f84c682cb019c000821f056e468c92f80492b0e064c441818d1f46590c3a0832f0556093c19383e70952019c000844915423e740b284bb0f3e1ad225dc559166226fc6c44295909a1e0c14a40998132260a0c5c00103162b32245c3ab09160eca24bcd29092d12e6226845a896b019cae9449980ce0c1224bcd250872362a209c41306590cce4f98b2d06660d0457e448ba08a2042240c7a9164511fe1c5916f145511f60a58899017222fc20c88ba869f295c4618a3f13c63b1c52c434787260d3a0b0c0a9068d01d6219807480db10e4036415b82c2056a23cc2190a8911ce3c284be819b17bc066427d841209f21bcc1fd06f10e5615c839488e31224834446f843e1aa2235c991075d119e0fe966c88cb1e14b37445d91ca0e82158c20105610c8e79f832304050be617082f91bf50c96192820687e31e4406182df05d90c0e1818e5f08f63962181c48929b9007600e89cf07e236d20b2c46508ba0aac15b9109071600040b285bf08ce0b1c237830308d611c44578337095222d2238c8cd119222e426e85a70e1a17242f486d088df3cd446685a7119111ae15b81650b7e0b8417c82f708d63aac73290bf1e1111ae233843908c9119e22e816513f2119c254846b1e6e11b6507833714b111ae25481650c91119e2548a5b0c6229620b2c465000212a408e816508ce27e43198a5888cf0d44319830286a30b1c465416588ca1174884846702ca3cdc36d83511e6a10ec797446788ca00041f2c9f906070b1c45d4165895211940008165058e232c19b88bc82cb44241d282ab095205942328001023a263409a830305ba0d443c88ead24be1294534875486a344241d284a9056e000436b845b094a254422383e509821d52181c6bf0716119c36d80291e123b2c1a88a0f14420c0c52c44678186450c3c8446588ba44244c781731b9a119423583a513f2119c6e080291bee450c8078cff1b3e37ac6d882f9028111ae2548acb0c9237da233c2dd05be0b846d88d9f234637da232c98f22120adc23283a50b7e37ba232c98f22120adc1d884a9000237bc22d84a508d2423c3378de3088e1cc222ec3d322111166068903288a3169c26b86cf27b504fe03894f303e604fa216c9d508a227421fbc98d07ee2d9c5ad422f845e263220dc65301b108be0a5822e85af49dc16b44198732263220ac0d121ce42e439d86eb21490bbe17a82ef0171029e17c82f71c11015601f80a7254201540584413a0f2199c93b440f881e2b9c55b83371651103e57d902e87ef136c26a8b5487e712a40a543f185c236921f6c6fd1bbe210c19543eb919a24d45268a77120a29e21f3d341111d0626223818887cb1864ab143e3a5360eca117c22f01710f7e00880191daa4fba1d3c85d15d10e7633190cc872f0564a7d43958baa174c9a54391957a25ac19a8aec870f17fc22d437194ae0ae446142538dd2094a1aec7130e2228e21a7c19f22890d2694992fa868f04a40e484ae842f02e46f682f52c6902c605890750132075445680272a6a0a6c1da40b7816e085a18dc0b9274a0bd416f8e788633186c014864c816700ac28c80b285b3144428285bc859b1b541d742cb83ca34dc4c642c7815e2632162c14b000605160a2896c8567052c49e8002854b1ba40a580028533198c3999532852319249a88790850b038c4e78ea28507075c10341dda0524a5c81581dc84e700f4b09426b9b9e40ac79242698a0e52b212fcfdf051d09761f8923684b702bc8cb423fa66227b211ed1f7042d08b643b93e684070ebc1b885a283f307e47bb848b1cb506062568274827b0bfc70440f585f60bf43c840b58d72174203bc0d101ea414487d40758a4a44ea001c22d1a5e000c71c80751b2e00dc10180b51c6e0a0c11f87bd0e3a1f1439787bb1f42148c71a84370ca2093c1428e0d01d603bc10c85431926013c679917b0ace01dc0ab828d0ce20aec0c087910466004c324813d169a268c709418190b240f4af48180845b098c10140b584ca080a001c20304d6080c29a8c631c6208b4697859f00ea365c71a8bfd050609cc046942f0f8a1ce405a87bb0f8e3e8428e8037086e150c0278c93263e33cc95c912d11021c4407681570cae1724001927f0b0a1062101c2031c5e096c2a58e3500ea365c21b8dfd1336097411e425b9c6a01d46cb84371bfa38dc14c82031c5e38d403a8d97086e096c1168e391c6a01d46cb8dfd103e38c212dcdfd1336166c12f42039c6a01d46cb84371bfa096c697822d040638e212dc69f1bf9080e03a8d97103a101420182691a5d04f61838fa90b02) (ReplayFast.packedGroup 6 0x42408081cdac220814550410180020404255413b8e6627ac1d78731046e378c3588b7729fd04060848151017a115c15c908f037e16fc01982ad271211a416c859f02020ad400082990b2a1a64a958f432ab60e2c3cf8af71416266485b8a3282031af405e8151037e04243738057017a06fc08384570572487427182050b762a8202bc0bd02a206fc156845702120ae408084a314a2073402b86e7286653dc90e838904ea006c39a813b0985073615a8a2e80af000402b8926820304040a882b50002249c15c8a59043e28bc075c6811bd102f615a80010572156c05e80eb124e296410f8e7f145d03ae05e826908ae03ac50d899315ea041c55040eb857202f41348af50ab606fc1568107056a115c00080eb03722a84205821f047e094469e817d8e2a0d7451d40eb817a09a457a826507ee05440df82ad020e115c08480eb02fa4c1ca9c8f21045a1fb44f18a4f011a4a8a0bec0bd02030ad400084b6817b073452880bd0d16036c1dc8001124e15c42bb855b037e0ab415a81090572040422e80e31b0605f40e780b5043e28bc4f18b1b299e4b920e7d35f069d07362b88577017a041c22b83b9101e17420a8ca3f056a06fc00082b902a2073416c858d26120ae400082991d3507360df81070371070e0e184aa82a3041c0a882b5037e0004984802082a3041c0848497039e0ad41b582c108ae041c0e68ea1020206fc15682b90cc6521425187630f0a264c1b28151087e3a9c21b8db2887f0ae473743f7ab12036c9e6436b855a041c22b8aa1081614ac075886106d5073e0df81071b9d073615a810708ae06fc0e68aa10042093c13282c10cc653bc7fb81cf0ec602840fd801112750b060008e9a839f198c1198698839b093c000895f004106fe13080b7056a0ab416081070212073422b86270d2a073c550840b092e09bc6f78331006206fc00082b901d612ac3af8a2d04222d2452083d10f6a1f8421f90fb0b8e2a3a0e7c33100020ae44938a8b165e2c3459b81cf167208446f4848f171a1ed43d686570fc2409c865856b20750b060838109039a02dc1608aa1055a1a5431383310572087c52c883913c50b0622b82ad057204240e689610d2a09bc05b8107000203ac2d982c1097a2f4c18e89eb0e590b069e696112cc9073e19880010572249c599889515162cbc5868b37042237a47a385c901ae2a9c3d887b51672498428c879b0fc20d5422090cb15da2af42bf8541227e0b0489841a5a1fa1a62081c2b5039d01462bf85410a32204c02887c70e2e118c0d2944280ab040c02a43e787ce0fda246c48d24c913b61e587b1109619f2275d4eb1319128612c832888a70d542ed43c5887244ba153c4e5285506e60108dc91b9e17fc229845b002e10f42229013070e06e421b8da71b8e3734a1f8d1e8373372c78e8f2f1da63a246b383c51fb1008615684571b9e372415381b908a60e1c20591eb0042163491c836a83730ae46e48dcf202606e21c3c1091b9e0e1c6e4844504e212849f2843709d356ec78e44a19b9e13a46e4845309422d744c68da71b96136439144e98bfe373a273c5ff020e2382270ce811d19137e17a82dd1c510bfe17f879105fa34aa17fc2fb05fe351a0f2c1e50361137603388828993082c86444c7a03a1b32261d50500050eee8638d4c84bf0ae400a856d077508269e880ca839f073c53788c7043e12a4528892b14860aac4f380d104be142a0e7c35b0952231c495803307aa0e2c1d2811d131a082415589e701a203cc39e875704124ad40e78a24897f0d6403c8198897b126c3f944bb8296252400144a79896234a05bc5ff016d0a260828288893f2d143c8448d80ce3e8a241c495071111f624c818b83164dda1b9c8c3147e28bc8608a4e83e308dc2468d3283cf00cc89b412187160d5c37040b7890614cc2df8373210a14d428086e129ae1ac405b8353094a0654169882b27a902de24185bf0066079c299812106e61b841ab86b129ae421406485350a02145c0f8867109460d541f9822f08fa20ac48782d301720b1c6ea8dad1bba36fc05b41f1890616fc01981e70a6604841b986e106ae032429a8331045e052c23e80b9058e24f44a484a703e23d64502437386e6079c992876886e7120c29985bf0242079c39887690d1e116cb1c80e706e6172c24f41e7890614cc0f34483897612f49ad848308ae0ab44b844bd83ce12ee2df920d08b658e41ad95f102430ad41ad834d06b2098415b83d3055611a448381210066052c84390ce81f303e4af944838b761a121abc3570d624d620f8c99f157a2b042ff84d908d237cc6c4848d1b3a07c40a542918d7e0a42240c6ad0d561d2a216c14b1132000a202c34904a50ff61fe8d591ab50ff620284091df506ce31281b287f714dc9314137826e18721f8c067124d0e5650892eb14c50d3e43e8879067221aa168d49512a906ce24a945b0ec904de16883951281047e17a816a82170d3c49340c3a61e452c4d39174804f009c1fe407b840e047c0d94027804e030c0848cb50f220fec7be4027818643c4061803f044e56240b980010326065c0c7801500f61e4479c802703ea042c09b81bd11b9030e216879100b23b0c02d8f650a5609b479c929f0ed61dcc7d087c300a60c2406184811fe60fc2240c791090602847bb43fb9bf2122421b864707f510b600d92ce87fb))))) (q (q (q (ReplayFast.packedGroup 6 0x178c0a5814518ae367c6d08705086a367204ac4a9056e025415b803927ee17fc22a8a3f013644441ef84211ba5026e15b83ad035a00e422a82af0572128c04e81df020a026c197835501d2176a04ec695007201a406382350bfe1154157822b147d026e15b82af0c0250dc34c952b20be198c32880690952026c00d8a430f523a6c0714093857223ba048c0db04e901ce504892b15ca0cd4558404d8c12183406c403b849e565a015c2551cd5005e015803b0152005c78b80b704c20132015c0b9007602a4015403b9bb200ec00b8f17016e02447a9403b9e9a00ec0009463017201562448a50807700ec00b8f1704c23a5400092e7008a044405c403b80aa00ec05c4055802e11f478b403b9e9a3b5c00b8f17016e3d4c60f8f41197e00ec244904b0f761efc3e3882323de472425984b11f52024c291857f24ae200463f883f0b8e1b0406b8fa501ee20dc41687e1204e1e8c8658297230e182c23c401780e6005c05c800100aa025c0648d7702f60fc2039c073012310d47a640739ea617fc4808055802e02e4015cc7d095d005e0a38f5300e6307c7a0801700aa093c75e8001013a3764328802b08b610f4226844b082e1f1c3dd885508ba537a015c5230afe02346bb804f043200ac79d94ff07521eec38c87c70e2e11e4804944308c2180c247906b1e9101ce00b8d7700aa051c7a9824f1d7a013c000809d1bb200ac65f840b00e603b40778523087202c41d488810f7605cc0bb871903aa3cec39283ef0b9a4a8c04881c483ab0cc422295f707aa3a6a058c017066253fc05884452bee0f545708987094650d42714073802e35dc02a8331028e3d4c1278ebd009e000404e8dd90a4610e43a894ff01621114afb807302e60f544674147a4be015600b8e95028e37647a6843700aa07543fc414792de005c7a98e951e9a10d4a5a814703ab54bca6f80418bda53fa00bc01704c629fc6ec8e950a5649ec3b987c300823d340f48f48802f005c0ea83bf19b9005e19882631d2a14ac6ec8037037a013400b927b1dae1dcc39b90eb086e3d320d5c0b9026a29420a3c7f91d2901564cd94b5086e3d4c4b78dd8809b376474a8f530002013476b816d103a02c4912826d00a902c6a7f8f4d29be17b4a97404d8252013202ac0551bb23a547a98ebd27ce1dac7d08129016202941468fcb239e3cea058d3e70ede208c3b987370ed61f1c29280351e82307c40f808d0afe47548e38417192a16c4a21820b0342171c0e887591f49015674a804500aa0004a30801720ea02c428181d500be53fc3fc40b1808a02c2088c0b71ea604442448f4c822352d47a640c5891252d204ac14b27ee05141d980b880ff392c91184c280d30254041809508aa01a403f818f00ce0ae400a85ff11ba2a84122807880ff019c15c80150bfe004c00d9253055e2a849a595eb0d4101a604a84a50326115415c8a5100d2234c2fc87a905120e82034c455012a064c2528a51018a12a403382b702220abc91182b5131a09f4528898d057200542f18069010601fc03c82451f3a293c1b88a53233629544a980d307d21cec22f81a10355044622a80950326129452880c509520adc15c82af2696044412b91492621031615c8e4b0986488c14483c2812b115415c930f25c60abc4c28095018a17e40a3845d048f130c52840c58bfe0ae40dc8f2504d600fc06292df14320e9a04ac24705724b8c9878455056e17fc2fc8257012a0b4455084230842217427f87850b2e131434381fb1296458419342d188aa0adc2f1892705a2128c51f8a4f06e2076c52942d185a212aa123c26308aa0c6c12382b9055e180497182b700d202541728387062a249c2fc825728724c9c17c889d01a2083c147873f0e9a42cc529431b848e115415c85ff055e4b8c30082b70bc601a404a82e5070e249c18a86dd141e28bc52d8ea506e10c56a9583150b2e108a123c601056e091c18d952b12950c6e15c8247063617e40a386010bfe14e422a82af25c6261498782b7075e252c33091790e561ea481488d3091659142bc431b88aa16cc12385ff05720adc04a831395420c4a0a3c2b9028d091e2ff82b9055e4b8c22a82b7048e4e8c18d85b3154217e42cc9439096d0c6e15c92e304ae115430082b70636108c3c28663236d0c6e99385ff0572005429c954f2921091e15c92e3001e091c1ce959685cb17fc1728f8f147d0b9615c840b145a230452089e104260b9218ac5ff0bc63e3c5278a2f06e2504452c42e580ee31ac2ba42d9841a143a15ac2d9056a0abc4f042d98572230215ac5ff08aa4c2415c8a2d1482292c3898a2d00ce0ad451f8559223242f439d838b13861f6c80d931a858342ac200855321690ad6105821313690ab66be84091eb50a6606880d315190a26157934a845b0ce418a419d8636067400182fb05ca39da0e7c067051106fe05b801682a354acab1413b98f602e2084d32708ea53ba083d32708ea45248314101828a02e205ec465132501f637183570171015e3838d52804335ac1dd8d1e800306fc05e81010946015c0a882ad020e0ad422b810900020ae403e85bf271200cc01081cf027619b44a5413b827616fa0e7c2b90b7e00cc84780012bee126c24a885b15c21ccc469407d8202015c05e8151055a041c08482b92c222a8424e849b063a01f423982068203015c05e8151020e) (ReplayFast.packedGroup 6 0x2b1456e81471eb22aea02fc05f07fd0b7e54d8ae1081e34cc1fe830305be46ba133c2670dcd002e005924c866f17fc234431fa8760ea2178c5ff00810b5e22e964684f706e40718a50847b0d4452c41ff8bbe4e120dec227012106ae30b95e28317044c0e2411b823607fa0a7c14f03163a241788e9283170bec17a8f14829f38141778002813300cc80d86e30d5a026480a84250022007c4df814f05da26344fb8a43026a367204cd0ed006606ac04c85031542287c0c583d4813343b40198099013600cc8768099157a1b94938901b0952079c23789bf1de906ae8768033037a263455e8099035506f6019810d94fe2a8204cc98d157a0e4c581403d9386026a01ac93d2b8e02e2017ca7f005e0f3402080e70f1a0f4c19b85df03b2215c1e98693063e0262017c26f04fa09ec136826114fe076424c80b700120abc01c85f9279a11541d3802f0e3e21243248d33055a02dc6a981bd046e07c4180810d047a0ff430183f905ad005600a803c8003000401a4209802a08220e7c001039d0fae00a84be80f3005403c437380020dca1f4c00108590f9600a848081870004061407b802a01ea1efc00109710f36000876882170004085435180020d420c4c01503110f2e00083ea877b00049a543bb80020f9205ac01501690ea60008c4483ef00040fb41ff802a07fa1d3c0012c91068e00081a283d700540f54005800200121cec0010bb90e2600089ae870f00044ec4371802a0f3208ec001023902160008084825b0054096410f802a043a006c01500190dae00a85aa86cb0004b17435d800226b21abc00122950d3e00084d0848b000412241278002049a19ec001219d0b5e00082d682d300540b44337800258e219ac015299d0c9e00088c485470004151431d802a19aa02ec00100b90c6e00088dc862b00044e64309802a568a17cc01511190bb6000855885cb000479342d18002585213dc00104f50aee00088b08273000409c42b980021d5215ac0152b490a660008898852f00543154289802a107213ec001248109ae00093a8845700542eb41e98002227a0f1c0150779075600a902281d3000407441c580020aea0bbc001114d058600088d8828f000446d41418002231a08ac0011199044600088ba820b000444d4101800222fa07bc001119503be00088b881db000446040d9800223f206bc0011165032600088fe8163000447340a98002238a052c00111ad025600088c2802b000400a4089a6b20d5c37140559dda137c270403d8a66455c2eb82cc804b009401e82611a81014e024848c804b014c6908025017205846ba4025807a3504024848d00a6348401b803d1a82468c6bd8d5f1aae0b8402a8d790c0e009202ac03d24be3502020c00108b500f6029803d002e02243b987c31a4235d4643843703d235ec16587f9008235ca029c001019212d405c896f1af235d421a8054807b00f41328d4101b635ec0298d210d2e357c17b8a290ee61f0c6438d7480a725bc6bc80db1af600f41328d410d2e357c6ba82f7086a586a01ec601012a09946a0803d01b635ec17b8a290ee61f0c029854b066e48dc6bc8bd31ae210ac08a8d7480a709946a080db1af60bdc514876b1f4202946b7805304b2352a052c0db1af60c1c1328d41007a52ac17b8a05067a02946ab8607004a0c246bc8d4b0a9a482a012c0251ae90296327900f017205046b9409d8062087a04ac26f1abd024e80583a88113147c96d927b1a4101d64f58aa080db18042ff85e31092354c1fe8d3305d225e201ac0c9092d00c6328802f855e0254525806d00ce249404982b9012a02741e382b5005e0e2c01a87b50e861ec4425806d00ce00cc03a821308aa00c43d7883b13ee022451f4093816201b2044d35508761b2a03ac095013a0ae447888d511da228c47986ef012501b604e83c70572156404a82b508aa0362018c29901e500be04e8031005d00d61e583c9042623c2017c02f0152025404e82b91182292c06b89e0805f025404e83c7056a18042ff85e300ea27dc525802f0062005c6e28e851e323b3c01a8089011616043b5923110123ea421d863105da31fa018c3c727ee00cc0db402f813a0f1c018802f00664fda017c031037a027415c80751182084c04a83c7056a292c42087ad204e278406886010bc6005c036851f005e49ec3b6871d0aca4a0429e829680db17fc2f18e711d2e01b46d440318bfe01d404e83c70572178c0db80a51ce23a5c6d4858104da00c49a685ac814b180404e83c7036e005c2f180ee80eb02741e386010bc6029403a81b7002e040407680ef8a3e00bc01a80f727ce4814082402f8c02005c28f809d078e02542f1826d04aa34846dc802f01dd041615c85e303c5040604e83c7036e025415a85ff0572178c6e28e851e323c449a6948081db18042ff80170bc6040203ac1bd014a025404e83c7056a18042ff85e300664fdc00b807501da0406750826d04aa00c4a5d8e6a81db180404e83c727ee005c13b851f01da00d440e80f78c0217fc00b809d078e02542f1826d04aa35e475f80efa0c21ddc0b9961681db180400b851f013a178c13682551a4236e40179599082a4c7203acdc51d0a3c6403a8f1081b32304525829900c5035e38990bc816300cc526409d856e28b204dc14b0201025615c8095006615640648651095200cc35f86010bfe)) (q (ReplayFast.packedGroup 6 0x1adca1d40d787ba02c2066c21f1342279c0b080d1281602bc26440b1816227e2059c467040d02c6528832f031a12a40c984a500ce28fc05880b322860334200808107be21cc454894f050903360338193094a12a41978a3f0162063405980cd0082035c9ff898903fe2b8a06bc06703261294254832f147e02c40c680b3019a450c52883ab01ba4ba414294ab20d503368a183d5277e032ca7f8f0f1de2036c1708f3c8197100404083df10e60332059c98d065e032c059840101020f7c11c9091019b253cb2240cb865e04e41d286491596032c20083df12e6532410340cb88da23a2058ca3f14a2019c4c6832f0952064c25282c1016202cc06583a50c922b2c57584db14b5032e26e8a2f0196348c37383410479032e0c683a701b6097429683e2816729441ea8385145e40c41cc948b29fe0d0406d8b65099e2c2a058c193094a0cbc1608a3f031a019c20980b107aa4efc12c94fe816306342098193094a0cbc1608a3f00ce0ec403383ab01ba096497488490dce00a4036c2dd07f9004e3c99553084900264688033131a09b42f1809d0c02109c03682b7001217fc0448dd700262942036c5f9001a139436b8029056e194412a826d00121afc2f1809d0c0217fc213962506a60524b08806c815334cc691898d03920ab203ac1b9048d01ce89289670296192415b800910e617fc25294a9080200c4b0895a10dcd011e039835f00e602dc0238033006a0034534814b09460e2c493802f00ea24f4485892b015e13646ce4075924e021419883c90f621fd403a8913122224542488355121101d626384d909a625ea039c4a9008e00cc006814b094601cc49588d32726174406686dc80e70034a998047124e00cc53f81b907ba01ca026c00d06e1011e019898d008e00d41c5803304d6128c0268075015204c40e940a980e202a439f85c30e9a1ecc9d990a115b102a6038828f01e207cc9d9874d0f6242845644075815207cc0238071006609ac03a813106a102a602684a3006605cc559893d02b20642026c4a300e200d41c5812f009a02a40c88159146902a6019826b03e601d60bf874f0b8603c4517404d80e2311c19f81f3220d011e01985ff001a0f8c01ac00d006a02dc3724035801a0f94370400d81b6003434a804d105e0f52006c64300ea075436b84a9008e0034054803500661a54251939309860244125824914ce02c474d407580ea1904321818b0c5102c6a7f8d33055a072c0c1404780660fca006c643001a3e7a009cf6f1a36048a006c687001a082406586d7002219049c180130946558a009c033001a082400880cb27061a5400786410c86044c0748029002601d4910824f0952071419483a50376081c2518170801b19043218687001a0b3411582f0801b190c3208011002601240238687001a14ec05480350ce21b8c357847706060b2c3c98aa1225901d632086430232097c00482b70bfe02a401986870d2a18a44178811018e0f5c22a809900ea4efca7f40a9809a20bc34a83d50066449402686290d5a1abc3588687059a1a5401a86430952128c18694b304ae10443c985a300fe0c74189404d8c82190c1158119008100d601a862902061904321822b095201340588b1d12562c3c0ed84a3163d013601984a913fa01340bb833f0d2a0fa2026c6430c8208ac17880350dc60e2c08c821f0226279c068804d04b62942026c6430c8208ac1788035009a1b8c1c58119043e040c01989c9062a4fcc21d8a50809b035c16c81030c82190c0898119043e279c115804d01622c7410580d1015203cc819873b033e06843ed8b011642284c84e40a98206013405880d7015e2942026c0d705b2190432181130232087c4f3822b0066083485187b50f5a1d6c813804d01b243dc13b84a902960a6405c81d1210600a40cd94290151013606b82d90c82190c08c821f0206044c4f3814d045617144fe862714ba428c3d69027207a086c42680d1041a1ed43ad812b0fc21d0c3db871527ea4fcc6f0909d255a426c2c080ad015602cc38d82950cb21a9c161804d0c25035e16c81030c82190c08c821f045600cc06b89b713920c541098715079e4fcc3da87e1213a10cc52842d993fa040c01982d9083226da16cc6410c8604644fe839906a1074e5288ab1043e428c3da8743095225140b080f100e22b0201ac10300661ac43578035134205845548ab107f2087c38a82d90f6a1d6c9d3838f033e074c5284035868e1e8c3d686b10dae040c01984a907f2021401a821f071a42821a3c64303aa1abc36a86b10dae1a6c37e8103006612a40a58035071a02e4205834706d20af420a840f04de1282207c53b0d2a103a20ad36f12ad103e00b84a9029619c40ce826324da00946eb912c82070adc0814035829600d2205c95d025e26ca1fcc0090daa1bfc37e845500ea29421c6c38d073226ca1a3c347228e272a16cc9a105b22aa21ecc0670e010e4e1ec8392802b005417840bd8f0a02f20bec5e302f90fde014966a87e302dc74e412d816e04b202dc05b0a9d0fb62ff908e87b317fc2dd43cd8bfe54c2059c21901650ed61ec81008323083c0c840bf871602fa0c4c1890f1105260a483ae875301a43464137826e22121d3c6ff07d90a0615b828087430e841de87a88517413c14543938bfe18a48234351820628ca192c3b50c9e080c1b78324828f) (q (ReplayFast.packedGroup 6 0x1c44f694f3008e27ba034c33108aa0abc4f280d300ce0d7c163806313d900e622a8601018e50cc3738455055e001c4f2803900d2246c0ed84a313d101a62548039855e001c00482b713da08fc19d80af13b9001e004821308aa0abc15b83270072001c8cd85c30f6601a419880c7046a1ee437583cf00ee0e54057825080ef115415b804714ca0e6c4fd4069a9e61b4c532804714c5001e01c8455064e00240388929000e0cc4033835f00d2298a003c455007201dc0388929000e101c0048213056e031c11a80af142202cc2528a5e816729943878327218a196c0ae87f70ff61e1c3ce87b705260c5c1e790b104ee0af41c584eb144501de01c845500e224a41938009056e011c0338a6300d20d044fd406988aa018c1638a4e8073002410982b7000e00e4203807121961f8c3c587b70e8a40ec8738235018e0cc48ae884100d200cc023823c80d31c3cadb835f126900e62e68455064e002410982af056e17fc8cd80770f721cec2e18235204e1ecc06390f7066209dca79915d0da60f241c5806914b656dc2068039017e29ca034c047203629642068a7080130adc51782b702020abc4ef8455146217fc00482e500ce08c4491807100ee10cc2188d8a8013115415b8101055e277c51880070012019c11891190e761f6c20190ca80130adc0048a3d08aa040415789df1462001c2ff8a7f0712263488c87dd0e7628dc81387db21ee432c13b8407017e0ecc012400988aa0adc08082af13be28c42ff803307120b1c88c873b204e1f6c81d90fb046a4d94063800914d1001e30080bb14fe02cc0034031806a4d62003c60108aa02ec4c682b7145e083453f82af0062098403480070bc6027404a89e3149e02f4038892706be0d4c4fc8a59141e0e6498c40bd9a8a01dca408d2681770abc15b80310bc602741988067017628bc4938033012a296c77989e2817700c40038601183e02ec017849908aa077205dc601016717fc6f7406984da00c2003c03104da001c30085ff0bc602746a986010bfe11547bc8a5108f6120c7b940078c0217fc2f1809d00d2354c00382251bdd01a62ff860101663daa018c6010bfe178c034809d0062354c22a83a8806301a406380310c02307c2cd80ba806301a406380310ca20adc1578a2f13c6115404a82350c0217fc2f19433149e354c42485750b9a15fc90087b88177178c04e80690c0217fc6a98435055902ce2148f7881631bc40df40938006392c2618489137a13a2045c069008101161808002804310ccac74015802a00849448d6a802b00546b68d67090e1afc01988fb1a3e06e464387c11016595c0018037803a052a00ac037004235ac299836b0bee51cc0068d67002a11ec30c8d64806f359c01b802112de35aa01bc0211ad601140df80211ad6036c6b4851d1a3e499c3e28739006e06e46a680bb043a0092022c0db1ad2147468f92670f82202c3e28739037200846b591a30006595c0e486bf079a21bc6a640218126022c02280211a3e359c291859f1a7e02c405995ed090e321c8d382290f7e355417e8823004a10bc1b690591ac501166b38093189234fc02294b4816702446b6408bab0e093c0454093812602cc132808a8167093c049cd3f000603146b340459ace122423d80031aca011426e830a811735246b485430432148c13a8093189240fc5578d63085615fc045904b0f76204c301926d1ada181c3028d551aca04949e4932705a9022e0458002812709d4049808b0006468c6b684871acd024e6b48d491a3e008413b859f1352150c10c8523172e21543dd87bd0e323e843e3871d01663584373900907de307449b8fcb0caa171c2f390f725461e1c046857f2886038435280928167347c42a80c70f761f1c68f8041087a111420b8d62804302f4010808b8912359a010c0bd1a3e35342c080b31ada036c6b4808b0a46167c4d4885511d61dfc01083c50f761efc2f381c7038207247d4882325a63da406886a31f8102f600180b31ada468c69f80b1012102ce68f8d4d10b2359a058cd1f103a4f9c3b587c704b21b9c2cd943323ae358a057c163003a066202bc6e7123229fc4b781d91a66538c08f80568147042c0f081b880e7348c9f28263061e36aa00ec1950326019c252801d0bfe0adc25480a3018e42ac0398a5105a2180411b8acb01f61e7a051c01d00ce51bc00e80a3266a06e2051c193094a007406390ab0bfe1804b08401d894a019c254818d09ba02c405780a3003a4a245a282ed1cde37e200ec04101660bb419b925f20d6007491084cb1b1236bc4fe401d866e0bb40208449125e081c842836f003a27da059d397154241149548205089202ca051c0af09ba02c40c684a900821294033910f0c92448cb278aa1013211241c582070336028c212918d05da0eac1558a43131a03b44f084d908b102be26e80b10952064c05780d7017902be05780b1065e13742548193094a019c0ba82c112e6032c0e686d9251102f605780b109ba063425480410326129403380cd01ba4ba412c94ab01fe2a8422482070c3e152405e40cd8372010406680491c924ba407f83e31bad03368e8841e815f1374058832f0326129406680ae81af4ffcb279610819b10040ba84fd0a0e47c40e640af8952281405884dd031a01040c984a500ce035c4d08161019a02bc2ef8f971a4622a406f8269084a) (ReplayFast.packedGroup 6 0x13622780c48033012c1ad84a309520aac00083d50206003c009801b21fa00dc343830d04ae52cc0fb829729de0cb41d886e90406054c8c688631542249c51f89e300320252025c00106b60f5425181030556003c2548013003643f41c584ad0122004418681f7077e4d1c14b872b01d20ec4374898d019e112435d85b51126295449389f904fe283a01bc3c308ea488c15881fd061a520c0c0401b8d32417c46985390cba197c1d0882b262e0a22009c0db04e209641328e4b11a611d408481af13e2247408889f713b6055caca8018801f0d6c08183d50026003a00cc0d10321004e2bb85710d16099406d8001238a12a4061929d09460cbc76a814b14ce00040c48309229e2a840718ea3112628fc4fc82f715d5003e254835b07aa030c94e82ab02060004007925f0092468c0a581cf11be0c2ca9584490f3e2ba45508a4d01962cd455e8637099a3df2007c4a906b60f54061929d0556040c251800104ea42ac944832f029615547dc9271008210f40058a4d019628fc6f7849709ae3a9ca1f8f5c80170734373806d13f1000600080350066003c05b8a7f07aa0fb4b278019251e04840d8853500160bcc4fe400f801e0004371803305560224009822f14a2129400e939308e201f2009ca7f1bad003e00086e5006a56e413c8033017e0f5453f828104da010404c8aa1088a5842000c00f000200cc53f80b70b3e0aac009801b094600dc4958a51023a279c0dc804b02c20d0c064404b8282083c7f3871114d900de00d84a30026000405b800f0772006436d8eb30066392c469915f15721254039867504a5006e0098001001e0cdc17880190db21b6c01984ab025a040c16b88d30892558a009c001016e003c15583b907da0cdc17880190db63acc25484a501ba056c009824d026e19bc13a81af0e62063c041844f00f62802009c00f0032000405b815b01ba0cdc17886db1d6600cc53f8163015e15cc0419079020e0be4253827b14a227f40fa8dac801f000405f800f09521294020833707da177c07380b121021cc2007c001017e00cc53f86d90db602dc02083b90bbe039c058845d055245b4098827b04ae003c251890f2b660eaa007cae10f3e2a6a000c00104aa003c006803300020f4c1f1400f8002003c0098033253600a4b12401387a60002007c00107a600cc1f18001032e12940f380db008200bc009800f04c2012a009c44b1dfe2622007c197094a4e5c0f3803301520b4455084490b963dc415a4001801e00040099079216a00a482240138066006c000818f02ee010400e84a5095200dc0268449048a004c2428078809b2a84528898902fd00de0c7817700824aa4227844707861a849108aa1021e0ae200dc0010082007425284a9001e02bc83990d10332057c00d86d70052036c1e18729006e177c223804d02ca037407d404d80fe3c945284037894a02bc25489888037000400e819902be02bc25280330dba29a40bf939321122944086801d015e1294254823b00ea2b8406e81af13f9000602684ab006e26c400d800f264e07a46c08041006629fc53492a9208a2a8422481a70f261194469835d1256290c0388000806f26c400d800f00661b5c01493df01b629fc255932700ae0aac02c84e5029201cc01b8def0ac2078202cc04114fe112c2238073154200de0528926803700cc152400f803209640074019806600da007c0b3001e1b7435886ab0316155c169824f006606bc12b8182801f02cc00680cd00361b5c2a88033001e006402c824300ca1b9c43d82c4803302cc006801b001e000c36b85510c4e0e2c019824d0556006404282c5056605741e487150f621ecc425883300c220c42b086f50cf501864b18a04803302cc36b8551049a003400c401b8dae1544006803312ce052c1268019894a0a844c4400f8dae154400680b3001e006c12682ab1296057c2b9400f8dae1544059800f049a0aac00686d70082177c27283af0cde12944a5400f801a0334019800f0032018402c824300ca02fc1f5831b01520782059c0b302de058c02684aa8317062c19a40b381660cac0148249066a09640c5c24f0a7102ce331866d016501b60368848816700cc01b8573095502961a189f701662a0476380a480e729fc502823d00e6292a008c011296608cc0484185924e02540858a3f14b20aac7008a2e830729fc1dd8d2313ed05fe36e939311a505de2988ffe828f051c5024171851a02fa0b5c21107a21ec43a68185231505661a281591e8e460c7fa94fa818f04cc19f839680af031c0ae4007800e015a051c0070145051e003814682cb001c16f415d800e12ea0a6c00702c9042e003810a8283001c10f4139800e0f2a098c007034504be00383b48257001c1ce4127800e0e1a092c00702d5048e0038310823f001c15f4119800e0b3a07fc00706c903ee003834e81e7001c09340f1800e0cf2070c0072955037e00382a281b3001c48b40d7800e275a066c0070e11032e0038e6e818f001c4c040c5800e178205fc007038902f600389b88177001c4ac4041800e0102059c0071591029e0038b2a8117001c225804080ef11241de406983ea029c75740478812005a018c38b006100e600d87a880131e349bc40078bc6027422a800704da022a003c007012a0f740a040078012115415782b7000e279406980390662278c034891b1c02)))) (q (q (ReplayFast.packedGroup 6 0x2c947ac80ba806701b4373401d803a008601080070042052c019886706ae016402e80bf0086468c048868710da03cc1208127075e139432684a307b2176c1c0959e8087008402c805d2a56010c251905f0296219c005953307b2237c0249644808702fc010814b0066219c1ab8ed500b20174005812904020a7c073829b01823fdc23f804921ea014c18584fd25ae0ffc01294ff02d23a6c0214059804209841f8847d016e0cc40a0805d1daa0d6c12a8059017e07f406f80e700d655941b940598296219c76a802104c21a3c23e842704da0174005835500b60a0c02f805880d7046c33488a880bf07b4311405b83f6128c2ed405980660a0c173806b22223d14523404382820014386804300b2041449190c1125101660a08a1500e253ec0804043945a2494577808e80430004944864900ba008423e826d00b201049248184804300840008649251246dc021805b002a001403c8a16808700840008649236e01740948267000205040be91b727ee28b45258925168a023c2768f231f86283407f8eba8043017409480010c92010c130802107a609b40058f4504da00045a28141046e292c076892506ee083c9b1834d1419016694481852c222d14065897c8043010c13083d3000219249448021001601042228de70309010e1ea806f009243d408b84fd00b2010c02f405980de0f5415580c300420004324805d0016014c02c80a280df0f5406180010c92008402e82ab04ea01eca19844d089601bc427407b80164ba40f08b45037201da02ec05d017e008413780bf000e002c03d81c3116d01ee0dc810a80eb00041a4405dab0e09bc00582ab00ba46dc03a8079923206e40c2407791d253c203ac0e104de036c0e1964080bb0aac137958701b6002c039805d1f0a0f042ef804080bb3b54345898300b901ce2bb85710d16002c08981e3016a0eb4aa8406f87820c92035c4a9094601ac000832f02ea1004afa81a480d701ac18280810c7e00040a5832f20b64444821840080d7052c19781d729ee1134229406984ca019c000910926b2011e023802480c3019c000910900c2003c034837d01725404180800a80d3002c4b280650ac2035c05e839f014d0186137826500c1019607a8e0680c74dac491406181b6004a02ec31f00810166373823705c20ff2022c0691d1a011479c4057abe60102028c00109521922026c19d0015012e00083b2806f06bc005402780024a22010c47d09ba4a741ea401b9c0603d409d401980320e8c53f401994fe06b400c834d0556544c13e8f3f26ba543a00ccfb914fd004e6c3800a80231924202400f80021922005c9fd13ee003c4fa80070022004c0008649140a002c00789f506b2007400789f5000e28140a0856126a200049448649094a00647bf80271efa0384868878f03f1006600081248027019c00789f5000e0aac07840118002281a007c013002228140a0871502220f1c0008019095225340078071150a05ac88983311546198c07f92bd00824be4a7795f30bbe059c235837b01f900660009289078e00640009359076604941dd8a7f1bb500664fe8019002228140338013022205040008213078e27e4228838b19de247409f8331266e549433180ff13fe0e14a7781db13f6177c07c4019878e02fa009c1110282000410983c7158a2af456093f708a10046088814104260f1c0008011002600644488abf0b8e034c00d817300ce267c4e190b103de426c9fa812b0f6a02b405587430f561f846f090ad0886334439387c700a21354010401b8222004400c8abf01a605042e38891002619c438a8213076e0f1c984893f276a54849308a89154e018c3d887b50f5a01bc035855f0aba16843fa87e1215a02340ac91a10f921a7420d84fa80330044338811102820f1c0008e010032250c860940709260cc44a5838b02aa24844a3863502de4c9c1c1805d22e100660088671094a0462009c011022205040008a4d159e3804249894d094a2b6a008c111078e00040088a4d1c0225340339359000200440a08111149a38044a68067134a15843388213078e2c6c84d8a850b8a039c0a3833106664cf4120916d06f241e2008c1410e2a044400892ed0f621ecc425883313ee158441886f513fa19c49a88678802327dc08883c70002380448e806726b1003e14680bf000e03c2005c6710d7e1012003c001251200041ad83d5094612a408182ab001e004c0038263049e002c46984c30d0e528487e853724c619340d5926d00220c74272808b03122a84260839111260ab2005c00106b60f5425184a902060aac007801308ea021c98b86bb0762077c28a926d155e13e40a8400986324bfa003c00106b60f5425184a902060aac00780130036001caf7800106b60f5425181030556003c254801300361a1c003931726461e4c87e80370986419484a800903ee2a8451f830f13f1002600381fb06b6520c00083d50946040c155800f0952004c00d8687262e4c8c3c981fd21fa425413a824d00122a840058a3e800f0d6c081800f094612a4155800107aa004c00d90fd006e130c8328303212a4f3433883c7009600641398275009a520c02b8007000229fc05483e7028a0bb46ce405784e64f341e386bb0762001e96180070196015499f834b1afe05ec726404da1fa528418c8321040e013431483232af6410403b914f0761) (ReplayFast.packedGroup 6 0x112004c00b000a019c00089950766005c005800500ce00044ca83b3003a12a405c898d026a047a002c00d000a036c1328171004200248db80750021002601b802b0782003c02040058036002c0098263007646dc00a8001000a00245258a2d141a4fdc0d484ec801346dc00a812f006600241cd80431265006e00580270026098c0108001094600bc01e8059003e009400d8081054d007e49281331485006ea95905f0946000473d80310299004e00991b7003e0084014811e8027002c01386710282008400084a3006a1a1c87e9095007200f400f80130046150400d803f005a024201fc30d00fe009421a928c807b018c99b822280730004005802101fe4af419480910c36035401f837f076626340448216806b00040108053006e417ca9983b31e7e0f04990830d01e6050a019c009024500c60f888d3007225ca016c235005a28b40768925141a01745224025804a098c373402f84ca093ca9983fb29dd00b600f8015080e008a006c0b704de0032015c07300b5000e00188688053000caa0402580065522011c0031d0d007e0018e8a8037000c744401380063a32008c0031d1d003e2ef805a801b09b4000800d06b61924001800b002200341ac83d304c20074a80834d06b6004c007813880230984000800d06b600440018a61168a032c7574011801a001c1ac814b0002051400f400d8016004400d800d04c2000c0009501003a4504515400d84c2002c00d8011001a000c00e8695210e4a5c25183db1c06290a006c0030002006c3248b451d5e3a6400688708037000c008800b04c2006c011801d0d2a2124aa3801d0946020401783c106fd008e04e801b004a002c2518925145a290c0638a44803700941b0830704aa09840088001017e0eb41b18a612c4a0d2400d802f00450096033801184c2000c0258025002200c4a8040118096009401a801100790096000800b0022012c130801d00060094a80896511a20aec17f806500e2158406c4025836e026a011c0031d5a351c7578e6d1b6a39d467985810f02379200fc649093d004600e804b00220d7c03480608023012c00089c301720984001804b0002270c012802d149a02749e68e970b4e0f84008802a8027000c09e8eae8023005c04f8024801f000c3628f92801b387404e4009828205cc0388bf3025e03ac07b40038016003c0118227001e015c2ad8275001a0aac005855b0026002400e801f009a00a400183430091000e00880028053013400f80090cee011a006c00b001e0034011c01d0012089c0d780db00d900360078009044e00a400e800c8027002402b8227109e00ca006c227001e015c2ad827504e647f43b987c30016002411381af024e0e4c02a80ff009a007c02b82730a3e013c338800d108e0eb41d98013035a008a027d3031dd2102421a83e0809b007c0048057002a0bd46964049908e011e427801280530074026401f85ba0ba400140138012387c17a8ee6802304cc391400f801e004423e800b001200bc3b04011801602dc137801d001201ac02b8227042a1e44aa382eb103a3652004c0110012036c113826f00a50046008802900260aac004801f008e46e4b31804906be19241fb86b105360a743494049802200a400480130556007c1b38047844e0074024401f802200a400f96632372011c00980090b960a6c14588d0803f002c004801d003d011e00e80090052004c155801100160d9c00f401b853606d2008c01d044e0024014835506a6011c00580010c92004400d929722c5011e01483550002002c004801d0c92007a014c009003a00a200fc0470e45004e009800900de013c34a88d1224601dc9a383f7003e0a1a03bc013069a02fa027c22700ae007405b826f279a095400580f5004a02e46de8ec1009e1c8c09980e480df004c004800b04de0074023800f8d2a003a023c05701ea011a022c0db00a5004e00e8009044e004c06d802980ae002c177801500060bec00b8409044e58ac244814e80130074004802911a2011400480db00de006413e926e80df089c02b809101e603fcaf040458012011404e8029149a1c3402b8227012208d403782ab01da016c065876680df002430d836f0052077c1d940458012036c30d836f0016011401180570379011602b82e280130024017800909ce089c00581f5008a000c110955c801301bc137807700de095403780b7044e14e439188d3001201048b1938b07ea07aa03bc06f001609bc05b807700f210246f7899b2b36425a03cc057092e266cacd8d3480ef015c444406f80ae089c005817903ea009c00180450602374421c8057044e20740b6807708123cb40d98f3680d70c044e04057812e0074136805700a2009c1138271279a002c0fa80030602374493d877304ae01aa02bc05704e2095c186800b00de565c45b406f804e373c3fc80931335015e005805705de079202bc4a9000e09c412b806f001a52cc05f805706ea4dfc314406f844e315c01393cd1f121dcc035c7c3044e315c013800b03ea373c035406d844e0b6c775406b8016089c01b81f5008a0284796904a80bf0aac02dc0bf0016001c000805b13de246c033898d13ce04d400e829080b7279c05f8007028227844f6871100b5017619c822d23324ed202dc0ef0ac201c40c3800a80b300740014053803a004a024c00b210e403c00d4043820a)) (q (ReplayFast.packedGroup 2 0x1c0a0800b001e24cc4928631280a20e48ca8235116e4c9c496400f81a205042e4800b001e0164008877b003d0046002800b00b204cc0038a6c801f001406881410b92001c00582c9116e0a3c39d9027109a08d4acb4009800a05040038001022a29e449a8ec714990016002806700020ecc004826f04ca) (q (ReplayFast.packedGroup 1 0x18c40a080ed0006041402f834310710026002805f0006003c0044003800a00741ea80070002019c02880dd131a0ec41a4801900061e42007c00501a2) (ReplayFast.packedGroup 0 0x34002800b0002002408a800701ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32573 : (runProg 6 (evenMask 217) (s32573,get4 s32573 0) p32573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h44 h84 h86 h88 h90 h100 h102 h104 h106 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s32573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1815 u100 100),Z6123,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7044,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z178,(R (R (R Z4280 u22 22) u86 86) u102 102),Z178,Z178⟩,⟨(R Z1048 u22 22),(R (R Z5422 u90 90) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u34 Z2144 34),Z6414,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z3096 u44 44),Z7225,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4888 u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1308,(R Z5656 u106 106),Z1308,Z1308⟩,⟨(R u113 Z2527 113),Z6671,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),Z7611,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z588 u44 44),Z5054,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1494,Z5954,Z1494,Z1494⟩,⟨(R u49 Z2707 49),Z6855,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),Z6171,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2955 113),Z7099,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4740,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),(R Z5519 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2241 u111 111),Z6463,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3127 63),Z7270,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4940 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R Z5733 u106 106),Z1381,Z1381⟩,⟨(R u49 Z2546 49),Z6720,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,Z7658,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5108 u90 90) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1522 u22 22),Z5994,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2755,Z6899,Z2755,Z2755⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5374 u22 22) u86 86) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2001 u40 40),Z6230,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2992,Z7122,Z2992,Z2992⟩⟩,⟨⟨Z284,(R (R (R Z4789 u22 22) u86 86) u100 100),Z284,Z284⟩,⟨Z1239,(R (R (R Z5544 u90 90) u100 100) u106 106),Z1239,Z1239⟩,⟨(R (R Z2342 u110 110) u111 111),Z6522,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3191,Z7352,Z3191,Z3191⟩⟩,⟨⟨Z485,(R (R Z4970 u90 90) u102 102),Z485,Z485⟩,⟨Z1407,(R (R Z5768 u100 100) u106 106),Z1407,Z1407⟩,⟨(R u49 Z2597 49),Z6753,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z7709,Z3395,Z3395⟩⟩,⟨⟨Z682,(R Z5152 u100 100),Z682,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6034,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6968,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5394 u22 22) u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2096,Z6298,Z2096,Z2096⟩,⟨(R u127 Z3050 127),(R Z7168 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4836,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1292,(R Z5598 u100 100),Z1292,Z1292⟩,⟨(R Z2370 u48 48),Z6607,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R (R Z3226 u110 110) u128 128),Z7465,(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨(R u79 Z543 79),(R Z5003 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1443 u90 90),(R Z5805 u102 102),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2664,Z6820,Z2664,Z2664⟩,⟨Z3462,Z7794,Z3462,Z3462⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R (R Z5317 u22 22) u86 86) u100 100),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z6087 u110 110),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2855,(R Z7012 u110 110),Z2855,Z2855⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R (R Z5340 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u34 Z1834 34),Z6138,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2926 49),Z7051,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z194,(R (R Z4302 u22 22) u86 86),Z194,Z194⟩,⟨(R Z1074 u86 86),(R Z5457 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u34 Z2154 34),(R Z6434 u110 110),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3101,(R Z7234 u110 110),Z3101,Z3101⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4908,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1343,(R Z5674 u102 102),Z1343,Z1343⟩,⟨(R u113 Z2531 113),(R Z6695 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),Z7630,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨Z593,(R (R Z5076 u22 22) u86 86),Z593,Z593⟩,⟨Z1499,Z5962,Z1499,Z1499⟩,⟨(R u49 Z2719 49),(R Z6878 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3542⟩⟩,⟨⟨⟨Z35,Z3817,Z35,Z35⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5361 u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u34 Z1929 34),Z6190,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2968,Z7105,Z2968,Z2968⟩⟩,⟨⟨Z247,Z4749,Z247,Z247⟩,⟨Z1181,(R (R Z5525 u90 90) u106 106),Z1181,Z1181⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6482,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u63 Z3140 63),(R Z7289 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R (R Z4944 u22 22) u86 86),Z459,Z459⟩,⟨Z1389,Z5750,Z1389,Z1389⟩,⟨(R u49 Z2550 49),Z6729,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,(R Z7674 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z645 79),Z5116,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1542,Z6006,Z1542,Z1542⟩,⟨Z2774,Z6906,Z2774,Z2774⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5379 u22 22) u86 86) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2007 104),Z6246,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7127,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4796 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1259,(R (R Z5556 u90 90) u102 102),Z1259,Z1259⟩,⟨(R Z2347 u111 111),Z6570,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3197,Z7415,Z3197,Z3197⟩⟩,⟨⟨(R Z507 u106 106),(R Z4976 u90 90),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1418 u20 20),(R Z5786 u100 100),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2622 113),Z6767,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,Z7720,Z3418,Z3418⟩⟩,⟨⟨Z689,(R Z5165 u106 106),Z689,Z689⟩,⟨(R Z1627 u24 24),Z6042,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2815 63),Z6974,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3644⟩⟩,⟨⟨⟨Z141,(R (R Z3986 u22 22) u86 86),Z141,Z141⟩,⟨(R u84 Z1011 84),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2107 u33 33),Z6318,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z3061 127),Z7172,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,Z4857,Z349,Z349⟩,⟨Z1296,Z5606,Z1296,Z1296⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6619,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7574 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5011,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R Z5816 u102 102),Z1470,Z1470⟩,⟨(R Z2672 u20 20),Z6826,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3467,(R Z7813 u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5321 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1770,Z6095,Z1770,Z1770⟩,⟨(R Z2881 u24 24),(R Z7023 u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R (R Z5344 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1879,(R Z6154 u110 110),Z1879,Z1879⟩,⟨(R u49 Z2932 49),Z7067,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4381 u90 90) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1142,(R (R Z5474 u102 102) u106 106),Z1142,Z1142⟩,⟨(R Z2212 u44 44),Z6442,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3111 108),Z7240,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4914 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1356,(R Z5715 u100 100),Z1356,Z1356⟩,⟨(R u113 Z2536 113),Z6703,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),Z7635,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u108 Z601 108),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1504,Z5970,Z1504,Z1504⟩,⟨(R u113 Z2733 113),Z6882,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3828,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z889 u22 22),(R (R Z5365 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1933,Z6210,Z1933,Z1933⟩,⟨Z2978,Z7110,Z2978,Z2978⟩⟩,⟨⟨Z265,Z4757,Z265,Z265⟩,⟨(R u88 Z1216 88),(R (R Z5535 u90 90) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2303,Z6490,Z2303,Z2303⟩,⟨(R u127 Z3154 127),Z7299,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z472,(R (R Z4949 u22 22) u86 86),Z472,Z472⟩,⟨Z1394,(R (R (R Z5754 u100 100) u102 102) u106 106),Z1394,Z1394⟩,⟨(R u113 Z2571 113),Z6737,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3372,(R Z7683 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z656 79),Z5125,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6018,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2778 u22 22),Z6914,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z999 84),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2015,Z6271,Z2015,Z2015⟩,⟨Z3018,(R Z7148 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),(R Z4814 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),(R (R Z5566 u90 90) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2356,(R Z6586 u110 110),Z2356,Z2356⟩,⟨Z3202,Z7426,Z3202,Z3202⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4980,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1427,(R Z5791 u102 102),Z1427,Z1427⟩,⟨(R u113 Z2633 113),Z6785,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,(R Z7729 u110 110),Z3437,Z3437⟩⟩,⟨⟨Z694,(R Z5177 u106 106),Z694,Z694⟩,⟨(R Z1631 u24 24),Z6058,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2837 127),Z6981,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3661⟩⟩,⟨⟨⟨Z159,(R (R Z4126 u22 22) u86 86),Z159,Z159⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5410 u22 22) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2130 u106 106),Z6338,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,Z7191,Z3071,Z3071⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4866 u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1300,(R Z5615 u100 100),Z1300,Z1300⟩,⟨(R u49 Z2511 49),Z6627,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),Z7579,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z562,(R Z5019 u100 100),Z562,Z562⟩,⟨Z1480,(R Z5846 u106 106),Z1480,Z1480⟩,⟨(R u84 Z2682 84),Z6831,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3493,(R Z7839 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1789 u33 33),Z6103,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u104 Z2888 104),(R Z7032 u110 110),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5350 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u33 33),Z6162,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u113 Z2946 113),Z7081,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4733,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),(R Z5510 u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2219 108),Z6450,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3119 u128 128),Z7247,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4919,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R Z5719 u102 102),Z1369,Z1369⟩,⟨(R u49 Z2542 49),Z6711,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z7641,Z3318,Z3318⟩⟩,⟨⟨(R Z612 u80 80),(R Z5095 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1512,Z5982,Z1512,Z1512⟩,⟨(R u113 Z2744 113),Z6890,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,(R (R Z5370 u22 22) u86 86),Z935,Z935⟩,⟨(R u34 Z1943 34),Z6222,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2986,Z7116,Z2986,Z2986⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4784 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5540 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2338,Z6502,Z2338,Z2338⟩,⟨(R u127 Z3165 127),Z7332,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z481,(R Z4966 u90 90),Z481,Z481⟩,⟨Z1400,(R (R Z5759 u100 100) u102 102),Z1400,Z1400⟩,⟨(R Z2593 u98 98),Z6745,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3380,Z7687,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z660 79),Z5145,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6026,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2800 u102 102),Z6921,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6283,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u63 Z3030 63),Z7160,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4819 u90 90) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1287,(R Z5574 u90 90),Z1287,Z1287⟩,⟨Z2366,Z6594,Z2366,Z2366⟩,⟨Z3212,Z7453,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z519 15),Z4988,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1437 84),(R (R Z5800 u102 102) u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2645,Z6809,Z2645,Z2645⟩,⟨Z3455,(R Z7783 u110 110),Z3455,Z3455⟩⟩,⟨⟨Z705,Z5192,Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6071,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2847 127),Z6989,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3670⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4262 u22 22) u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1037,(R (R Z5417 u22 22) u86 86),Z1037,Z1037⟩,⟨Z2135,Z6347,Z2135,Z2135⟩,⟨(R Z3092 u44 44),Z7216,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z380,(R Z4871 u102 102),Z380,Z380⟩,⟨Z1304,(R Z5636 u106 106),Z1304,Z1304⟩,⟨(R u49 Z2522 49),Z6663,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3244 63),Z7587,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z577,(R Z5027 u102 102),Z577,Z577⟩,⟨Z1490,Z5887,Z1490,Z1490⟩,⟨(R u84 Z2691 84),Z6837,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3500,(R Z7849 u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1810,Z6118,Z1810,Z1810⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7036,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u34 Z1821 34),Z6126,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2912,Z7047,Z2912,Z2912⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1070 u86 86),(R (R Z5424 u90 90) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u34 Z2145 34),Z6415,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z3097 u44 44),Z7226,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u88 Z391 88),Z4889,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1310,(R (R Z5663 u100 100) u102 102),Z1310,Z1310⟩,⟨(R u113 Z2528 113),(R Z6690 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R Z7619 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z589 u44 44),Z5055,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1495,Z5955,Z1495,Z1495⟩,⟨(R u49 Z2713 49),(R Z6870 u110 110),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5355 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),Z6174,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2956 113),Z7101,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4741 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1165 88),(R Z5520 u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6470,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u63 Z3128 63),(R Z7279 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4941 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z5735 u106 106),Z1382,Z1382⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6722,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3326,Z7659,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z630 15),(R Z5112 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1529,Z5995,Z1529,Z1529⟩,⟨Z2756,Z6900,Z2756,Z2756⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3849,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z949 84),(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2002 u40 40),Z6231,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3002,(R Z7124 u110 110),Z3002,Z3002⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4790 u22 22) u86 86) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1242,(R (R Z5548 u90 90) u100 100),Z1242,Z1242⟩,⟨(R (R Z2343 u110 110) u111 111),Z6526,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3194,Z7397,Z3194,Z3194⟩⟩,⟨⟨Z486,(R Z4971 u90 90),Z486,Z486⟩,⟨Z1410,(R (R Z5769 u100 100) u106 106),Z1410,Z1410⟩,⟨(R u49 Z2598 49),Z6755,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,Z7710,Z3397,Z3397⟩⟩,⟨⟨Z683,(R Z5156 u100 100),Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6035,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6970,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5395 u22 22) u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2099,Z6302,Z2099,Z2099⟩,⟨(R u127 Z3051 127),(R Z7169 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4842 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1293,(R Z5599 u102 102),Z1293,Z1293⟩,⟨Z2373,(R Z6614 u110 110),Z2373,Z2373⟩,⟨(R (R Z3227 u110 110) u128 128),Z7467,(R (R Z3227 u110 110) u128 128),(R (R Z3227 u110 110) u128 128)⟩⟩,⟨⟨(R u79 Z544 79),(R Z5005 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,(R Z5806 u102 102),Z1447,Z1447⟩,⟨(R Z2669 u20 20),Z6821,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3463,Z7795,Z3463,Z3463⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R (R Z5318 u22 22) u86 86) u102 102),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6090,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2859,Z7013,Z2859,Z2859⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3746,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R Z5341 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z6139,Z1871,Z1871⟩,⟨(R u49 Z2927 49),Z7052,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4306 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1075,(R (R Z5464 u100 100) u102 102),Z1075,Z1075⟩,⟨Z2155,(R Z6435 u110 110),Z2155,Z2155⟩,⟨(R u108 Z3105 108),Z7235,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z406,Z4910,Z406,Z406⟩,⟨Z1344,(R Z5692 u106 106),Z1344,Z1344⟩,⟨(R u113 Z2533 113),(R Z6698 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),Z7631,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z594,(R (R Z5077 u22 22) u86 86),Z594,Z594⟩,⟨Z1500,Z5963,Z1500,Z1500⟩,⟨(R u113 Z2727 113),(R Z6879 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5362 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u34 Z1930 34),Z6198,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2971,Z7106,Z2971,Z2971⟩⟩,⟨⟨Z249,Z4750,Z249,Z249⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5531 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z6483,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨(R u127 Z3151 127),Z7290,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z465,(R (R (R Z4945 u22 22) u86 86) u106 106),Z465,Z465⟩,⟨Z1390,Z5751,Z1390,Z1390⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6731,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3353,Z7675,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z646 79),(R Z5117 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6007,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2775 u22 22),Z6908,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3613⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3860,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z953 84),(R (R (R Z5380 u22 22) u86 86) u100 100),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u104 Z2009 104),Z6250,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7142,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4797 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1260,(R (R Z5558 u90 90) u102 102),Z1260,Z1260⟩,⟨Z2353,Z6571,Z2353,Z2353⟩,⟨Z3199,Z7420,Z3199,Z3199⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4977 u90 90),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1420 u20 20),(R Z5788 u100 100),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2623 113),Z6768,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z7722,Z3420,Z3420⟩⟩,⟨⟨Z690,(R Z5173 u106 106),Z690,Z690⟩,⟨(R Z1628 u24 24),Z6050,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2824 63),(R Z6978 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3645⟩⟩,⟨⟨⟨Z146,(R (R Z4058 u22 22) u86 86),Z146,Z146⟩,⟨(R u84 Z1012 84),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2108 u33 33),Z6326,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z3062 127),Z7177,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,Z4858,Z353,Z353⟩,⟨Z1297,Z5607,Z1297,Z1297⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6622,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),Z7575,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5012 u100 100) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R Z5817 u106 106),Z1471,Z1471⟩,⟨(R Z2673 u20 20),Z6827,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3488,Z7815,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5324 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u33 33),Z6098,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7024,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1892 u33 33),(R Z6155 u110 110),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2935,Z7070,Z2935,Z2935⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4394 u90 90) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1150 u24 24),(R Z5475 u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2214 u44 44),Z6445,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3112,(R Z7244 u110 110),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z426 1),Z4915,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R Z5716 u100 100),Z1364,Z1364⟩,⟨(R u113 Z2538 113),Z6706,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3271 63),Z7637,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z5086 u22 22) u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1506,Z5978,Z1506,Z1506⟩,⟨(R u113 Z2738 113),Z6884,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5366 u22 22) u86 86) u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1934,Z6211,Z1934,Z1934⟩,⟨Z2981,Z7112,Z2981,Z2981⟩⟩,⟨⟨(R Z268 u22 22),(R Z4761 u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u88 Z1217 88),(R Z5536 u90 90),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2304,Z6491,Z2304,Z2304⟩,⟨(R u127 Z3162 127),Z7320,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z475,(R (R Z4950 u22 22) u86 86),Z475,Z475⟩,⟨Z1395,(R (R Z5755 u100 100) u102 102),Z1395,Z1395⟩,⟨(R u113 Z2572 113),Z6739,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3373,(R Z7684 u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z657 79),(R Z5131 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6019,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2779 u22 22),Z6915,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1000 84),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2029 u111 111),(R Z6278 u110 110),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3019 63),Z7150,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4815 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),(R (R Z5567 u90 90) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2357,(R Z6587 u110 110),Z2357,Z2357⟩,⟨Z3203,(R Z7430 u110 110),Z3203,Z3203⟩⟩,⟨⟨Z512,(R Z4981 u100 100),Z512,Z512⟩,⟨(R u84 Z1428 84),(R (R Z5796 u102 102) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2634 113),Z6790,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3439,Z7730,Z3439,Z3439⟩⟩,⟨⟨Z695,Z5178,Z695,Z695⟩,⟨(R u88 Z1643 88),Z6066,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u127 Z2840 127),Z6984,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3663⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4182,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1016 84),(R (R Z5411 u22 22) u86 86),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2131 u106 106),Z6342,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3080,Z7194,Z3080,Z3080⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4867 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1301,(R (R Z5618 u102 102) u106 106),Z1301,Z1301⟩,⟨(R u49 Z2514 49),(R Z6658 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),Z7580,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z565,(R (R Z5022 u102 102) u106 106),Z565,Z565⟩,⟨Z1481,(R Z5851 u106 106),Z1481,Z1481⟩,⟨Z2684,Z6833,Z2684,Z2684⟩,⟨Z3495,Z7840,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1791 u33 33),Z6106,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u88 Z2889 88),(R Z7033 u110 110),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5351 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1897 u33 33),Z6163,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2947 113),Z7095,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4735 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),(R (R Z5511 u90 90) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2223 108),Z6458,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3124,Z7262,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4937 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R Z5723 u102 102),Z1370,Z1370⟩,⟨(R u49 Z2543 49),Z6713,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,Z7642,Z3319,Z3319⟩⟩,⟨⟨Z618,(R Z5102 u90 90),Z618,Z618⟩,⟨Z1513,Z5983,Z1513,Z1513⟩,⟨(R u113 Z2745 113),Z6895,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3841,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z938 u20 20),(R (R Z5371 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1944,Z6223,Z1944,Z1944⟩,⟨Z2987,Z7117,Z2987,Z2987⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4785 u22 22) u86 86) u90 90),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5541 u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2339,(R Z6518 u110 110),Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z7342,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z482,(R Z4967 u90 90),Z482,Z482⟩,⟨Z1401,(R (R Z5760 u100 100) u102 102),Z1401,Z1401⟩,⟨Z2594,Z6747,Z2594,Z2594⟩,⟨Z3392,Z7702,Z3392,Z3392⟩⟩,⟨⟨Z669,Z5146,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6027,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2801 u86 86),Z6938,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6286,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u63 Z3037 63),Z7161,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4825 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1289,(R Z5576 u90 90),Z1289,Z1289⟩,⟨Z2367,Z6595,Z2367,Z2367⟩,⟨Z3221,Z7458,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z524 15),Z4989,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u84 Z1438 84),(R (R Z5801 u102 102) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2647,Z6815,Z2647,Z2647⟩,⟨Z3456,(R Z7791 u110 110),Z3456,Z3456⟩⟩,⟨⟨Z714,(R (R (R Z5313 u22 22) u86 86) u90 90),Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6078,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2849 127),Z6990,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3680⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4266 u22 22) u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1038,(R Z5418 u90 90),Z1038,Z1038⟩,⟨(R u34 Z2141 34),Z6402,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3093,Z7218,Z3093,Z3093⟩⟩,⟨⟨(R u88 Z382 88),(R Z4874 u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1305,Z5650,Z1305,Z1305⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6666,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3247 63),Z7602,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z579,(R Z5037 u106 106),Z579,Z579⟩,⟨Z1491,Z5891,Z1491,Z1491⟩,⟨(R Z2694 u100 100),Z6838,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3505,(R Z7850 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5332 u22 22) u86 86) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),Z6119,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u104 Z2897 104),Z7040,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u34 Z1822 34),Z6134,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2920 49),(R Z7049 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4290 u22 22) u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1071 u86 86),(R Z5430 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2146,Z6418,Z2146,Z2146⟩,⟨Z3099,Z7227,Z3099,Z3099⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4905 u22 22) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1311,(R Z5671 u100 100),Z1311,Z1311⟩,⟨(R u113 Z2529 113),(R Z6691 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),Z7622,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5074 u22 22) u86 86) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1496,Z5958,Z1496,Z1496⟩,⟨(R u49 Z2717 49),Z6871,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3814,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),Z6182,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2958 113),(R Z7103 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4742 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R Z5521 u90 90),Z1167,Z1167⟩,⟨(R u112 (R u108 Z2275 108) 112),(R Z6478 u110 110),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u63 Z3136 63),Z7282,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4942 u22 22) u86 86) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,(R Z5736 u106 106),Z1383,Z1383⟩,⟨(R u49 Z2548 49),(R Z6727 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3328,(R Z7663 u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z631 15),(R Z5114 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1530,Z5998,Z1530,Z1530⟩,⟨Z2761,Z6904,Z2761,Z2761⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5376 u22 22) u86 86) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2004 104),Z6234,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3012 u106 106),Z7125,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4791 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1247,(R (R Z5550 u90 90) u100 100),Z1247,Z1247⟩,⟨(R (R Z2344 u110 110) u111 111),Z6527,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3195,Z7411,Z3195,Z3195⟩⟩,⟨⟨Z496,(R (R Z4972 u90 90) u106 106),Z496,Z496⟩,⟨Z1413,(R (R Z5772 u100 100) u106 106),Z1413,Z1413⟩,⟨(R u49 Z2610 49),Z6761,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,Z7711,Z3399,Z3399⟩⟩,⟨⟨Z686,(R Z5159 u102 102),Z686,Z686⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6038,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,Z6971,Z2806,Z2806⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z5396 u22 22) u86 86),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R Z2104 u33 33),Z6306,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u127 Z3056 127),Z7170,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4850 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1294,(R Z5601 u106 106),Z1294,Z1294⟩,⟨(R Z2374 u48 48),(R Z6615 u110 110),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R (R Z3229 u110 110) u128 128),Z7567,(R (R Z3229 u110 110) u128 128),(R (R Z3229 u110 110) u128 128)⟩⟩,⟨⟨(R u79 Z545 79),Z5009,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1452,(R Z5809 u102 102),Z1452,Z1452⟩,⟨(R Z2670 u20 20),Z6823,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3464,Z7796,Z3464,Z3464⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R (R Z5319 u22 22) u86 86),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z6091,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2860,Z7014,Z2860,Z2860⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3749,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u15 Z761 15),(R (R (R Z5342 u22 22) u86 86) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1873,Z6146,Z1873,Z1873⟩,⟨(R u49 Z2929 49),Z7056,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4308 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,(R Z5465 u100 100),Z1129,Z1129⟩,⟨(R u34 Z2156 34),Z6438,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3106,Z7236,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z414 1),(R Z4911 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1345,(R (R Z5708 u100 100) u102 102),Z1345,Z1345⟩,⟨(R u113 Z2534 113),(R Z6699 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),Z7632,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u108 Z595 108),(R (R (R Z5078 u22 22) u86 86) u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1501,Z5966,Z1501,Z1501⟩,⟨(R u113 Z2731 113),(R Z6880 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5363 u22 22) u86 86) u100 100),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u34 Z1931 34),Z6199,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2972,Z7107,Z2972,Z2972⟩⟩,⟨⟨Z258,(R Z4754 u90 90),Z258,Z258⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5532 u90 90) u100 100),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2295,Z6486,Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z7291,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z466,(R (R Z4946 u22 22) u86 86),Z466,Z466⟩,⟨Z1392,Z5752,Z1392,Z1392⟩,⟨(R u113 Z2568 113),Z6735,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,Z7677,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z647 79),(R Z5120 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6014 u110 110),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2776 u22 22),Z6909,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3614⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z969,(R (R (R Z5381 u22 22) u86 86) u100 100),Z969,Z969⟩,⟨(R u104 Z2010 104),Z6258,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7143,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4798 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1273,(R (R Z5559 u90 90) u106 106),Z1273,Z1273⟩,⟨Z2354,Z6578,Z2354,Z2354⟩,⟨Z3200,Z7422,Z3200,Z3200⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4978 u90 90),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u84 Z1425 84),(R (R Z5789 u102 102) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2624 113),Z6781,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,(R Z7727 u110 110),Z3434,Z3434⟩⟩,⟨⟨Z691,(R Z5175 u106 106),Z691,Z691⟩,⟨Z1629,Z6051,Z1629,Z1629⟩,⟨(R u63 Z2826 63),Z6979,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3649⟩⟩,⟨⟨⟨Z150,(R (R Z4060 u22 22) u86 86),Z150,Z150⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2109 u33 33),(R Z6334 u110 110),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3063 127),Z7187,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z354,(R (R Z4859 u100 100) u102 102),Z354,Z354⟩,⟨Z1298,(R (R Z5608 u100 100) u102 102),Z1298,Z1298⟩,⟨(R u49 Z2509 49),Z6623,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),Z7576,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5014 u100 100) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,(R Z5818 u106 106),Z1478,Z1478⟩,⟨Z2678,Z6828,Z2678,Z2678⟩,⟨Z3489,Z7817,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5325 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1787 u33 33),Z6099,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7026,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R (R Z5346 u22 22) u86 86),Z811,Z811⟩,⟨(R Z1893 u33 33),Z6158,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2940 113),Z7071,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4553 u100 100) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),(R Z5479 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2217 108),Z6446,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3113 108),Z7245,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4916,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R Z5717 u102 102),Z1366,Z1366⟩,⟨(R u113 Z2540 113),Z6707,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),(R Z7639 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z5087 u22 22) u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1507,Z5979,Z1507,Z1507⟩,⟨(R u113 Z2739 113),Z6888,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R (R Z5367 u22 22) u86 86),Z917,Z917⟩,⟨(R u34 Z1941 34),(R Z6218 u110 110),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2983,(R Z7114 u110 110),Z2983,Z2983⟩⟩,⟨⟨Z269,Z4766,Z269,Z269⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5537 u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2318,Z6498,Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z7321,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z478,(R (R Z4951 u22 22) u86 86),Z478,Z478⟩,⟨Z1397,(R (R Z5756 u100 100) u102 102),Z1397,Z1397⟩,⟨(R u113 Z2574 113),Z6742,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3375,Z7685,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z658 79),(R Z5138 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,Z6022,Z1553,Z1553⟩,⟨Z2781,Z6916,Z2781,Z2781⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z6279 u110 110),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u63 Z3024 63),Z7151,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4816 u90 90) u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1285 u90 90),(R (R Z5569 u90 90) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2358,Z6590,Z2358,Z2358⟩,⟨Z3208,Z7433,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z513 15),(R Z4982 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u84 Z1429 84),(R (R Z5797 u102 102) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2635 113),Z6806,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3451,Z7731,Z3451,Z3451⟩⟩,⟨⟨Z702,Z5186,Z702,Z702⟩,⟨(R (R Z1655 u80 80) u128 128),Z6067,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u127 Z2841 127),Z6986,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3665⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4254 u22 22) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1020 84),(R (R Z5415 u22 22) u86 86),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2133 u106 106),Z6343,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3086,Z7201,Z3086,Z3086⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4869 u102 102) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1302,(R Z5623 u102 102),Z1302,Z1302⟩,⟨(R u49 Z2515 49),(R Z6659 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),(R Z7584 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z568,(R Z5023 u102 102),Z568,Z568⟩,⟨Z1482,Z5875,Z1482,Z1482⟩,⟨(R u84 Z2686 84),(R Z6835 u110 110),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3496,Z7841,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5329 u22 22) u86 86) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1808,Z6107,Z1808,Z1808⟩,⟨(R u104 Z2891 104),Z7034,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5352 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z6166,Z1911,Z1911⟩,⟨(R u113 Z2952 113),Z7096,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4737 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),(R (R Z5514 u90 90) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2224 108),Z6459,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3125 63),Z7264,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4938 u22 22) u86 86) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R Z5725 u106 106),Z1371,Z1371⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6714,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3320,(R Z7656 u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z619 15),(R Z5104 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1516,Z5986,Z1516,Z1516⟩,⟨Z2750,(R Z6897 u110 110),Z2750,Z2750⟩,Z3579⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3842,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z940 u20 20),(R (R Z5372 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z6226,Z1977,Z1977⟩,⟨Z2989,Z7119,Z2989,Z2989⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4786 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1235,(R (R (R Z5542 u90 90) u100 100) u102 102),Z1235,Z1235⟩,⟨Z2340,(R Z6519 u110 110),Z2340,Z2340⟩,⟨Z3175,Z7350,Z3175,Z3175⟩⟩,⟨⟨Z483,(R Z4968 u90 90),Z483,Z483⟩,⟨Z1404,(R (R Z5761 u100 100) u106 106),Z1404,Z1404⟩,⟨(R u49 Z2595 49),Z6751,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3393,Z7704,Z3393,Z3393⟩⟩,⟨⟨Z671,(R (R Z5148 u100 100) u102 102),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6030,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6959,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1005 84),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2083,Z6287,Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z7162,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4827,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1290,(R Z5585 u90 90),Z1290,Z1290⟩,⟨Z2368,Z6598,Z2368,Z2368⟩,⟨(R (R Z3224 u110 110) u128 128),Z7462,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4995 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1439,(R Z5802 u102 102),Z1439,Z1439⟩,⟨Z2652,Z6817,Z2652,Z2652⟩,⟨Z3458,(R Z7792 u110 110),Z3458,Z3458⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5314 u22 22) u86 86),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u34 Z1723 34),Z6079,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u127 Z2850 127),Z6991,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3682⟩⟩,⟨⟨⟨Z172,(R (R Z4270 u22 22) u86 86),Z172,Z172⟩,⟨(R Z1044 u22 22),(R Z5419 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2142,Z6406,Z2142,Z2142⟩,⟨(R Z3094 u44 44),(R Z7223 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4876 u106 106),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1306,Z5652,Z1306,Z1306⟩,⟨(R u113 Z2525 113),Z6667,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),Z7604,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z582,(R Z5039 u106 106),Z582,Z582⟩,⟨Z1492,Z5943,Z1492,Z1492⟩,⟨Z2700,(R Z6852 u110 110),Z2700,Z2700⟩,⟨Z3506,(R Z7851 u110 110),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5333 u22 22) u86 86) u90 90) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),Z6121,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u88 Z2898 88),Z7041,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3743,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R Z5339 u22 22) u86 86) u90 90),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1828,Z6135,Z1828,Z1828⟩,⟨(R u49 Z2921 49),Z7050,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4294 u22 22) u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1072 u86 86),(R Z5455 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u34 Z2153 34),Z6426,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u108 Z3100 108),Z7229,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4907 u90 90),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1341,(R (R Z5673 u102 102) u106 106),Z1341,Z1341⟩,⟨(R u113 Z2530 113),(R Z6694 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R Z7629 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5075 u22 22) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1497,Z5959,Z1497,Z1497⟩,⟨(R u49 Z2718 49),Z6873,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R (R Z5360 u22 22) u86 86),Z864,Z864⟩,⟨Z1923,Z6186,Z1923,Z1923⟩,⟨Z2965,Z7104,Z2965,Z2965⟩⟩,⟨⟨Z244,(R Z4744 u106 106),Z244,Z244⟩,⟨Z1171,(R (R Z5522 u90 90) u100 100),Z1171,Z1171⟩,⟨(R u108 Z2278 108),(R Z6479 u110 110),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3137 63),(R Z7288 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z455,(R (R (R Z4943 u22 22) u86 86) u102 102),Z455,Z455⟩,⟨Z1388,(R Z5737 u106 106),Z1388,Z1388⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6728,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3351,Z7665,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z634 15),Z5115,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,Z5999,Z1536,Z1536⟩,⟨Z2767,Z6905,Z2767,Z2767⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z951 84),(R (R (R Z5377 u22 22) u86 86) u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2006 104),Z6242,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3013 u90 90),Z7126,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z4792 u22 22) u86 86) u106 106),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1248,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1248,Z1248⟩,⟨(R (R Z2345 u110 110) u111 111),Z6530,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3196,Z7412,Z3196,Z3196⟩⟩,⟨⟨(R Z506 u90 90),(R Z4973 u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1416 u20 20),(R (R Z5773 u100 100) u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2621 113),Z6763,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,(R Z7719 u110 110),Z3417,Z3417⟩⟩,⟨⟨Z688,(R Z5160 u102 102),Z688,Z688⟩,⟨Z1606,Z6039,Z1606,Z1606⟩,⟨(R u63 Z2814 63),Z6973,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3642⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨(R u84 Z1010 84),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2105 u33 33),Z6314,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z3057 127),Z7171,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4852 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1295,Z5605,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6618,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),Z7569,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5010,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,(R Z5810 u102 102),Z1464,Z1464⟩,⟨(R Z2671 u20 20),(R Z6825 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3465,(R Z7812 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,Z6094,Z1765,Z1765⟩,⟨Z2870,Z7015,Z2870,Z2870⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1874,Z6147,Z1874,Z1874⟩,⟨(R u49 Z2930 49),Z7057,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4310 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1141,(R Z5470 u100 100),Z1141,Z1141⟩,⟨Z2189,Z6439,Z2189,Z2189⟩,⟨(R u108 Z3107 108),Z7237,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4912 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,(R (R Z5710 u100 100) u106 106),Z1355,Z1355⟩,⟨(R u113 Z2535 113),Z6702,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),Z7634,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u108 Z600 108),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1503,Z5967,Z1503,Z1503⟩,⟨(R u113 Z2732 113),Z6881,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1932,Z6202,Z1932,Z1932⟩,⟨Z2977,Z7109,Z2977,Z2977⟩⟩,⟨⟨Z262,Z4755,Z262,Z262⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5533 u90 90) u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2300,Z6487,Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z7292,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z471,(R (R Z4947 u22 22) u86 86),Z471,Z471⟩,⟨Z1393,(R (R Z5753 u100 100) u102 102),Z1393,Z1393⟩,⟨(R u113 Z2569 113),Z6736,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,(R Z7682 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z648 79),Z5124,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1550 u86 86),(R Z6015 u110 110),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2777 u22 22),(R Z6913 u110 110),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z2013 104),Z6270,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7144,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z300,(R Z4813 u90 90),Z300,Z300⟩,⟨Z1274,(R Z5565 u90 90),Z1274,Z1274⟩,⟨Z2355,Z6579,Z2355,Z2355⟩,⟨Z3201,Z7423,Z3201,Z3201⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4979,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1426,(R Z5790 u102 102),Z1426,Z1426⟩,⟨(R u113 Z2632 113),Z6784,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3436,(R Z7728 u110 110),Z3436,Z3436⟩⟩,⟨⟨Z692,(R Z5176 u106 106),Z692,Z692⟩,⟨(R Z1630 u24 24),Z6054,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2834 127),Z6980,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3651⟩⟩,⟨⟨⟨Z152,Z4114,Z152,Z152⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2121,(R Z6335 u110 110),Z2121,Z2121⟩,⟨Z3068,Z7190,Z3068,Z3068⟩⟩,⟨⟨Z364,(R (R Z4861 u100 100) u106 106),Z364,Z364⟩,⟨Z1299,(R Z5611 u100 100),Z1299,Z1299⟩,⟨(R u49 Z2510 49),Z6626,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),Z7577,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5015 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,Z5823,Z1479,Z1479⟩,⟨(R u84 Z2680 84),Z6830,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3491,(R Z7837 u110 110),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5326 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u33 33),Z6102,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2886,(R Z7031 u110 110),Z2886,Z2886⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5349 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1894 u33 33),Z6159,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u113 Z2943 113),Z7074,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4562 u100 100) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),(R Z5509 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2218 108),Z6447,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3117 108),Z7246,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4918,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1367,(R (R Z5718 u102 102) u106 106),Z1367,Z1367⟩,⟨Z2541,Z6710,Z2541,Z2541⟩,⟨Z3317,Z7640,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z611 108),Z5089,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1510,Z5981,Z1510,Z1510⟩,⟨(R u113 Z2743 113),Z6889,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3831,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z934,(R (R Z5368 u22 22) u86 86),Z934,Z934⟩,⟨(R u34 Z1942 34),(R Z6219 u110 110),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2984,Z7115,Z2984,Z2984⟩⟩,⟨⟨(R Z270 u22 22),Z4767,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5539 u90 90),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2319,Z6499,Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z7331,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z480,(R Z4952 u90 90),Z480,Z480⟩,⟨Z1398,(R (R Z5758 u100 100) u102 102),Z1398,Z1398⟩,⟨(R u113 Z2576 113),(R Z6744 u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3378,Z7686,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z659 79),(R Z5141 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6023,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2790,Z6920,Z2790,Z2790⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u112 (R u104 Z2065 104) 112),Z6282,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u63 Z3025 63),(R Z7159 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4817 u90 90) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),(R (R Z5571 u90 90) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2365,Z6591,Z2365,Z2365⟩,⟨Z3210,Z7441,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z518 15),(R Z4984 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1430,(R (R Z5799 u102 102) u106 106),Z1430,Z1430⟩,⟨(R u113 Z2636 113),Z6807,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,(R Z7772 u110 110),Z3452,Z3452⟩⟩,⟨⟨Z703,Z5191,Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6070,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2846 127),(R Z6988 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3666⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4258 u22 22) u86 86) u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1023,(R (R Z5416 u22 22) u86 86),Z1023,Z1023⟩,⟨(R Z2134 u106 106),Z6346,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3089,Z7215,Z3089,Z3089⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4870 u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1303,(R Z5635 u106 106),Z1303,Z1303⟩,⟨(R u49 Z2518 49),Z6662,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3242 63),Z7585,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z573,(R Z5024 u102 102),Z573,Z573⟩,⟨Z1483,Z5879,Z1483,Z1483⟩,⟨(R u84 Z2688 84),Z6836,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3498,Z7842,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R (R Z5330 u22 22) u86 86) u90 90) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1809,Z6110,Z1809,Z1809⟩,⟨(R u88 Z2892 88),Z7035,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5353 u22 22) u86 86) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1918 u102 102),Z6170,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2953 113),Z7098,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),(R Z5518 u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2225 108),Z6462,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3126 63),(R Z7268 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4939 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1377,(R Z5732 u106 106),Z1377,Z1377⟩,⟨(R u49 Z2545 49),Z6719,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,Z7657,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5105 u90 90) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1519,Z5987,Z1519,Z1519⟩,⟨Z2753,Z6898,Z2753,Z2753⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1998 u40 40),Z6227,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2990,Z7120,Z2990,Z2990⟩⟩,⟨⟨Z275,(R (R Z4788 u22 22) u86 86),Z275,Z275⟩,⟨Z1236,(R (R Z5543 u90 90) u100 100),Z1236,Z1236⟩,⟨Z2341,Z6521,Z2341,Z2341⟩,⟨Z3177,Z7351,Z3177,Z3177⟩⟩,⟨⟨Z484,(R (R Z4969 u90 90) u100 100),Z484,Z484⟩,⟨Z1406,(R Z5762 u100 100),Z1406,Z1406⟩,⟨(R u49 Z2596 49),Z6752,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3394,(R Z7708 u110 110),Z3394,Z3394⟩⟩,⟨⟨Z679,(R (R Z5150 u100 100) u106 106),Z679,Z679⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6031,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6960,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1006 84),(R (R Z5391 u22 22) u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2084,Z6290,Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R Z7167 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4831 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1291,(R Z5589 u102 102),Z1291,Z1291⟩,⟨(R Z2369 u48 48),Z6599,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R Z3225 u128 128),(R Z7464 u110 110),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u79 Z539 79),(R Z5002 u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1440 84),(R Z5804 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2658,Z6818,Z2658,Z2658⟩,⟨Z3460,(R Z7793 u110 110),Z3460,Z3460⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z5316 u22 22) u86 86),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z6086 u110 110),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u127 Z2852 127),Z7006,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3683⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1046 u22 22),(R Z5420 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2143,Z6407,Z2143,Z2143⟩,⟨(R Z3095 u44 44),Z7224,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4887 u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1307,(R Z5653 u100 100),Z1307,Z1307⟩,⟨(R u113 Z2526 113),Z6670,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),Z7606,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z5040 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1493,Z5951,Z1493,Z1493⟩,⟨(R u49 Z2706 49),Z6854,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,Z7852,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),Z6122,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7042,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32573 ok32573)
