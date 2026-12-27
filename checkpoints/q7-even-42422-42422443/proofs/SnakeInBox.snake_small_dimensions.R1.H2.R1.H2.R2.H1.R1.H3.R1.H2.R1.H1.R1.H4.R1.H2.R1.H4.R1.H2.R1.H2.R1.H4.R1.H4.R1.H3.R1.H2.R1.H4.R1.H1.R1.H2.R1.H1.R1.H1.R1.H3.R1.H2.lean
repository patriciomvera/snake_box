import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s38664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 846777890921480248) (lf 57349)) (node (lf 85837127663781805736280076) (lf 810733698323644444) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 9150512914241415659596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 122610311299164) (lf 1827023) (lf 1827023))) (node (node (lf 110511187435657) (lf 3490139) (lf 1098999263142838352) (lf 110511187435657)) (node (lf 3557138473) (lf 11677319208) (lf 3557138473) (lf 3557138473)) (node (lf 106115557171361) (lf 666609717040283660) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449960527) (lf 8117459179931387346952) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706439) (lf 112161125400616) (lf 13892706439) (lf 13892706439)) (node (lf 11745452175) (lf 900822184887795756) (lf 11745452175) (lf 11745452175)) (node (lf 120410282221707) (lf 105014501179430) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528440393833) (lf 990868890815528972) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691192343) (lf 105562780467216) (lf 3691192343) (lf 3691192343)) (node (lf 9002857885867424759956) (lf 7084387493895012302902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569875) (lf 990895278490615868) (lf 14698569875) (lf 14698569875)) (node (lf 8658067569) (lf 828753597881057318) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 729663413244969092) (lf 3359035) (lf 945857082723811384) (lf 729663413244969092)) (node (lf 121508719730829) (lf 85770228826140) (lf 121508719730829) (lf 121508719730829)) (node (lf 9224227823600260169882) (lf 9150566962934502342742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 6124985639985762959368) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3342697) (lf 13624254603) (lf 13624254603)) (node (lf 10847144907794660253702) (lf 102262903357480) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 47834058006599) (lf 105012756414476) (lf 47834058006599) (lf 47834058006599)) (node (lf 1657395039200723024) (lf 666609716033650700) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10805715085) (lf 12215148598) (lf 10805715085) (lf 10805715085)) (node (lf 16107700368) (lf 112158508154924) (lf 16107700368) (lf 16107700368)) (node (lf 1679563) (lf 860290894329774122) (lf 1679563) (lf 1679563)) (node (lf 136905708437688) (lf 801722103438393364) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143619751945) (lf 85772107743256) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968418983) (lf 119858981978166) (lf 135801968418983) (lf 135801968418983)) (node (lf 103366625961301253300994070) (lf 1004423676470984774) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3318163) (lf 9002812842170206535722) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 103361072988220) (lf 4764803079)) (node (lf 86441664369572614215221262) (lf 7896107269240841109532) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311917) (lf 630578720997998600) (lf 68723839311917) (lf 68723839311917)) (node (lf 66527500755017) (lf 7453232278088559411208) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3825541129) (lf 1117005965339246632) (lf 3825541129) (lf 3825541129)) (node (lf 127007486173319) (lf 1004411578487455764) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846315731) (lf 765688908372852748) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 16107462768) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 864786794288775214) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405532717255) (lf 105015306551346) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926889558077) (lf 8117414150532183326740) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 101715094446217) (lf 864774695634173976) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279136297) (lf 136351925076026) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426767385) (lf 1099000918181838922) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522833) (lf 990885382684540970) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133315338247) (lf 3162451) (lf 990900775847395398) (lf 40133315338247)) (node (lf 2214830105) (lf 9150666010240467468316) (lf 2214830105) (lf 2214830105)) (node (lf 1564735) (lf 74773166686216) (lf 1564735) (lf 1564735)) (node (lf 2056427) (lf 801715507442368520) (lf 2056427) (lf 2056427))) (node (node (lf 918820095555379332) (lf 3441023) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167022219) (lf 864790088797028396) (lf 129205167022219) (lf 129205167022219)) (node (lf 57730333745161) (lf 1098983322371915796) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355885498548) (lf 8117414146134136815628) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 99516339626131) (lf 810727101253910544) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074901) (lf 7896071253637961613364) (lf 4094074901) (lf 4094074901)) (node (lf 12396716465226540220488) (lf 1004418177973239864) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2105595) (lf 6567806593440074252326) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 7379562404179991855128) (lf 14698127515) (lf 14698127515)) (node (lf 106115288719513) (lf 8043699260418551283784) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725718605901) (lf 990907373118521426) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195173) (lf 8117414167024857743410) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3457327) (lf 891813887195267128) (lf 155659)) (node (lf 103914386186381) (lf 918820090991149084) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399648923) (lf 119860458373196) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 134148204068959) (lf 876647) (lf 876647))) (node (node (lf 900803497552822404) (lf 3342685) (lf 120953259130968) (lf 900803497552822404)) (node (lf 1315106070263595048) (lf 918833285130780712) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 12953526433) (lf 1004400582834143244) (lf 12953526433) (lf 12953526433)) (node (lf 16175194319) (lf 74772696924168) (lf 16175194319) (lf 16175194319))) (node (node (lf 44531361882121) (lf 548904) (lf 44531361882121) (lf 44531361882121)) (node (lf 16040452239) (lf 900825483422728236) (lf 16040452239) (lf 16040452239)) (node (lf 129207314768011) (lf 1004418176765280294) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528305946681) (lf 6936723450620822208532) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838921751) (lf 109960827043856) (lf 5838921751) (lf 5838921751)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 16443482323) (lf 1098981670956818492) (lf 16443482323) (lf 16443482323)) (node (lf 8657969217) (lf 8117414160427787976742) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 73733) (lf 3506491) (lf 990893080071340088) (lf 73733)) (node (lf 8117414157133615939724) (lf 98966515908636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738222026781) (lf 131956025983066) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449944167) (lf 6936642379230459625480) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624369291) (lf 3457393) (lf 13624369291) (lf 13624369291)) (node (lf 127005338427527) (lf 12885426216) (lf 127005338427527) (lf 127005338427527)) (node (lf 56630687883271) (lf 1004423672578670604) (lf 56630687883271) (lf 56630687883271)) (node (lf 2105585) (lf 6567788564747913576460) (lf 2105585) (lf 2105585))) (node (node (lf 1812111379) (lf 12483584058) (lf 1812111379) (lf 1812111379)) (node (lf 63225878470707) (lf 14630469676) (lf 63225878470707) (lf 63225878470707)) (node (lf 13758980237) (lf 93464864423978) (lf 13758980237) (lf 13758980237)) (node (lf 8389615707) (lf 7305739396888977145876) (lf 8389615707) (lf 8389615707))) (node (node (lf 48932092846089) (lf 837753097467265048) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651925142) (lf 7379562422871689527354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1099000917913403462) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178761) (lf 828755796904312874) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79187223900077411688054791) (lf 3162443) (lf 945859282820808764) (lf 79187223900077411688054791)) (node (lf 1564833) (lf 900805695703154716) (lf 1564833) (lf 1564833)) (node (lf 68723570810909) (lf 860278797419986952) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129453998121) (lf 747672311913824264) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321394720907) (lf 3539321) (lf 86321394720907) (lf 86321394720907)) (node (lf 10920940896786378440712) (lf 1117012562409111592) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1035945575462789254) (lf 122605479264276) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2007157) (lf 801717706465624076) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 6641512492847125954576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639475) (lf 113261375242286) (lf 3825639475) (lf 3825639475)) (node (lf 1071978770998050958) (lf 990889780932476978) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 14020102025499227422780) (lf 909808493958610964) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 828750302635278484) (lf 1080947480969183256) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524816023605) (lf 900825486912454720) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 6376063056) (lf 1794139) (lf 1794139)) (node (lf 3293461) (lf 990885382684606506) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926016521) (lf 3293523) (lf 990902974870585418) (lf 40134926016521)) (node (lf 4362346521) (lf 105557411594280) (lf 4362346521) (lf 4362346521)) (node (lf 516143) (lf 105012487979016) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 828737104132898824) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 89619862355984) (lf 3154255887) (lf 3154255887)) (node (lf 1053944578863022218) (lf 963869282075574316) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1663051) (lf 765703202493775910) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 891789697939456012) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339658901) (lf 79173159059472) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447603) (lf 109963242962996) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728595) (lf 1004423675531460664) (lf 1728595) (lf 1728595)) (node (lf 2105535) (lf 7453250308979743342630) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 7896107267041817853976) (lf 14698111115) (lf 14698111115)) (node (lf 136902151184565) (lf 8043708267617806041160) (lf 136902151184565) (lf 136902151184565)) (node (lf 1567303803656044572) (lf 1098993765584724050) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3326245) (lf 9002920932959310135346) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 8117477220718175928376) (lf 1204357)) (node (lf 103914654638229) (lf 1080949679992406044) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001394393243) (lf 8043744299713359953998) (lf 138001394393243) (lf 138001394393243)) (node (lf 13060808272824844976194) (lf 6272523563778688778248) (lf 13060808272824844976194) (lf 13060808272824844976194))) (node (node (lf 1812045835) (lf 3195235) (lf 1812045835) (lf 1812045835)) (node (lf 1368103) (lf 864791188308672552) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 891789698409218060) (lf 614467) (lf 614467)) (node (lf 16040911055) (lf 945830695518486536) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512728588) (lf 98966985670700) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16174817455) (lf 105561438289964) (lf 16174817455) (lf 16174817455)) (node (lf 1053962173263995018) (lf 1004423674323501094) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 113643491687329514818043960) (lf 6789167512429386874900) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429659287) (lf 112159850332176) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123407757334) (lf 8043681236124437119030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443400341) (lf 108858027147334) (lf 16443400341) (lf 16443400341)) (node (lf 141303889133760) (lf 990883183661285414) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 891816086218522684) (lf 9463472261)) (node (lf 270359) (lf 7527109337371195686940) (lf 270359) (lf 270359)) (node (lf 68723570860085) (lf 136355548954736) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449927751) (lf 666607517547266056) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740152582155) (lf 3178869) (lf 24740152582155) (lf 24740152582155)) (node (lf 1035923583015338118) (lf 927851479636181032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 1099000914021089292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8255332435) (lf 7453232280287582666764) (lf 8255332435) (lf 8255332435))) (node (node (lf 3422773267) (lf 105564056027200) (lf 3422773267) (lf 3422773267)) (node (lf 100617462112403) (lf 1117024657037197356) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832738445) (lf 1099000916034355242) (lf 14832738445) (lf 14832738445)) (node (lf 8255135803) (lf 8117396136133673811988) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252196339615170568) (lf 927825091356852248) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953558581) (lf 864793391358541882) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 1004418179181199434) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178765) (lf 846770194340085802) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 990895279094595644) (lf 13355786375)) (node (lf 1564827) (lf 8043708243428550230044) (lf 1564827) (lf 1564827)) (node (lf 103916399665309) (lf 1004400582565707784) (lf 103916399665309) (lf 103916399665309)) (node (lf 108807456308923179341512744) (lf 6936741458422261956616) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112709673787525) (lf 3391869) (lf 112709673787525) (lf 112709673787525)) (node (lf 32438613270539) (lf 131949717749800) (lf 32438613270539) (lf 32438613270539)) (node (lf 57729796874311) (lf 81370236518420) (lf 57729796874311) (lf 57729796874311)) (node (lf 13724936103172250681396) (lf 828739303156154380) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10182728842672787832836) (lf 7379400270195359711248) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 64325524299827) (lf 7379517383576880857140) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535523155985) (lf 1098976173398679602) (lf 44535523155985) (lf 44535523155985)) (node (lf 1056863) (lf 990873288056635412) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 7896017195049270280216) (lf 1269787) (lf 1269787)) (node (lf 35737953443865) (lf 117660629778496) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825607806998102042) (lf 12818645072) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3490073) (lf 7453313365971596410930) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760605869320014209030) (lf 3490135) (lf 115454627168336) (lf 79791760605869320014209030)) (node (lf 12953329821) (lf 117653515894824) (lf 12953329821) (lf 12953329821)) (node (lf 1564847) (lf 1004423672310235144) (lf 1564847) (lf 1564847)) (node (lf 16108044492) (lf 7305757404690416893960) (lf 16108044492) (lf 16108044492))) (node (node (lf 5301985295) (lf 819744752848519196) (lf 5301985295) (lf 5301985295)) (node (lf 33538124898317) (lf 837769590141796396) (lf 33538124898317) (lf 33538124898317)) (node (lf 99739700883462732043010058) (lf 860288695038050342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130743) (lf 945832893065330700) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147957909) (lf 8043591143241168617488) (lf 12147957909) (lf 12147957909)) (node (lf 134702859460787) (lf 113261777895476) (lf 134702859460787) (lf 134702859460787)) (node (lf 12470404365078690807826) (lf 1098979471933562936) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056383) (lf 8117333095634495160358) (lf 2056383) (lf 2056383))) (node (node (lf 15944730714125) (lf 9150503878454858579992) (lf 15944730714125) (lf 15944730714125)) (node (lf 1116998273120780468) (lf 9150548940839411433544) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832738461) (lf 122610311200856) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 990889780731117618) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 101160975990840) (lf 1335431)) (node (lf 121508719763613) (lf 864776894657429532) (lf 121508719763613) (lf 121508719763613)) (node (lf 7010609527555859234970) (lf 131955220676686) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 630578719991365640) (lf 1990891) (lf 1990891))) (node (node (lf 5033517067) (lf 3178857) (lf 5033517067) (lf 5033517067)) (node (lf 56627600613383) (lf 864793387331960872) (lf 56627600613383) (lf 56627600613383)) (node (lf 1646725) (lf 76972189941772) (lf 1646725) (lf 1646725)) (node (lf 1974385) (lf 1098953083654569992) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 819754099167117364) (lf 9731956877) (lf 9731956877)) (node (lf 16107700398) (lf 1117002666804314156) (lf 16107700398) (lf 16107700398)) (node (lf 44535388921869) (lf 1098983323579875366) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303956283577) (lf 6789203541226405904404) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642887) (lf 131951059927056) (lf 14429642887) (lf 14429642887)) (node (lf 101717107859607) (lf 112162400469046) (lf 101717107859607) (lf 101717107859607)) (node (lf 2007189) (lf 108864469663814) (lf 2007189) (lf 2007189)) (node (lf 3219847) (lf 91266445148198) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155205) (lf 3547567) (lf 909830484728037436) (lf 1155205)) (node (lf 221199) (lf 7527136358968959959068) (lf 221199) (lf 221199)) (node (lf 35738221977645) (lf 105014501302310) (lf 35738221977645) (lf 35738221977645)) (node (lf 16577781959) (lf 6272640657369000624136) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3342709) (lf 24740957921293) (lf 24740957921293)) (node (lf 7046766631) (lf 927853678659469352) (lf 7046766631) (lf 7046766631)) (node (lf 113812943986823) (lf 1004400583371014164) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443662547) (lf 747674510937079820) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 981897979403911246) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 7084387489496965791790) (lf 102816619585683) (lf 102816619585683)) (node (lf 61028197556295) (lf 1004411580500721714) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250171) (lf 7453331363877431509012) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715094462613) (lf 83571205537816) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558569) (lf 918836586887086138) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 990902975072010314) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375377) (lf 891806191687614506) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3178833) (lf 108857557385286) (lf 13355901063)) (node (lf 1826967) (lf 9150566931048665137180) (lf 1826967) (lf 1826967)) (node (lf 864795044787683484) (lf 891787499385962504) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925227) (lf 765686709349597192) (lf 1925227) (lf 1925227))) (node (node (lf 7526974222789667537028) (lf 3539325) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10994736881380318601226) (lf 11677319212) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 57729259986953) (lf 1004423673115541524) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712114419) (lf 7305757406889440149516) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836931263069331460) (lf 810727101253877776) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4094107701) (lf 7379535397975390371892) (lf 4094107701) (lf 4094107701)) (node (lf 62127843418185) (lf 1004411580903374904) (lf 62127843418185) (lf 62127843418185)) (node (lf 974959) (lf 81370840498196) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 7527091320773662916632) (lf 6107389979) (lf 6107389979)) (node (lf 94300641436780481642561560) (lf 12885917760) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 9224371956933029675162) (lf 134155384815696) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440927) (lf 828760194950823986) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110511187370119) (lf 3277145) (lf 120952453791824) (lf 110511187370119)) (node (lf 864779649611399312) (lf 8321859624) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 96718788228421268288241696) (lf 1098953083654234120) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1966284) (lf 846751503716155400) (lf 1966284) (lf 1966284))) (node (node (lf 13892722831) (lf 89620667662364) (lf 13892722831) (lf 13892722831)) (node (lf 11142112669538808283150) (lf 1080963973643681836) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120410416455883) (lf 891817740720455718) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781943) (lf 1098955282677628940) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925125) (lf 7084387473004291375120) (lf 12147925125) (lf 12147925125)) (node (lf 134702591025301) (lf 981883683135504436) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698602707) (lf 105015977639996) (lf 14698602707) (lf 14698602707)) (node (lf 1958111) (lf 6936804525309719674918) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 131951596797976) (lf 51129237020685) (lf 51129237020685)) (node (lf 1116998273120764056) (lf 13422788680) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 778327) (lf 134153237332056) (lf 778327) (lf 778327)) (node (lf 3244331) (lf 9003001997752602951730) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 8117414170323392626744) (lf 90117)) (node (lf 86322065875085) (lf 837755296490520604) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550600218) (lf 8043744298613848326220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 1098999263142862940) (lf 843877) (lf 843877))) (node (node (lf 684626317392527492) (lf 3178845) (lf 134148204068944) (lf 684626317392527492)) (node (lf 3020234757) (lf 837768490630152232) (lf 3020234757) (lf 3020234757)) (node (lf 141300197728441) (lf 1004384090159480844) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449731119) (lf 909801897425715208) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 117658683621416) (lf 13892968591) (lf 13892968591)) (node (lf 16040452267) (lf 918836583665713196) (lf 16040452267) (lf 16040452267)) (node (lf 129207314800843) (lf 91265841102886) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926621122665) (lf 1098955282677825548) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838675991) (lf 864770301614358544) (lf 5838675991) (lf 5838675991)) (node (lf 1098979476296319124) (lf 102266795671606) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 133605361377491) (lf 1004423675799896124) (lf 133605361377491) (lf 133605361377491)) (node (lf 8658067521) (lf 9002839861568947552294) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3391803) (lf 990893079266000952) (lf 1089541)) (node (lf 6936696433977169445004) (lf 6862999529118679597084) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548349) (lf 131955757547606) (lf 1548349) (lf 1548349)) (node (lf 860261) (lf 6272559592575707807752) (lf 860261) (lf 860261))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 10847144912192706764806) (lf 900825483422728232) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 56630687899719) (lf 76972190007308) (lf 56630687899719) (lf 56630687899719)) (node (lf 13577380161132323209296) (lf 666609716570521612) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10805715081) (lf 100066497888310) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 13825065004) (lf 1466419) (lf 1466419)) (node (lf 13758980237) (lf 1004411579963850794) (lf 13758980237) (lf 13758980237)) (node (lf 140754200477880) (lf 801722104512135188) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 31337759285257) (lf 83565836828696) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968320663) (lf 131953610063926) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 108858631249990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326211) (lf 6936804527508742930474) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 1098981670956695612) (lf 4764852231)) (node (lf 1319067) (lf 109961632350236) (lf 1319067) (lf 1319067)) (node (lf 68723839311901) (lf 1004379691844468744) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642341) (lf 747672310303211528) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046897705) (lf 14362001448) (lf 7046897705) (lf 7046897705)) (node (lf 1035945575865450695) (lf 909808494965243924) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16846315699) (lf 8117333081340843999244) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 16644333688) (lf 12013756563) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 7527172397661583638574) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 113813078204559) (lf 97862910935090) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329235005) (lf 846758100785922068) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101715631349897) (lf 900803493190008856) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279136281) (lf 12483264570) (lf 66524279136281) (lf 66524279136281)) (node (lf 1549304248486510664) (lf 115455096930384) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3178773) (lf 93465468338218) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13745036271621) (lf 3195219) (lf 108858631192646) (lf 13745036271621)) (node (lf 2214830097) (lf 98959536521256) (lf 2214830097) (lf 2214830097)) (node (lf 532543) (lf 122604673957896) (lf 532543) (lf 532543)) (node (lf 1925323) (lf 9002812823478508863496) (lf 1925323) (lf 1925323))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 837765199679471754) (lf 900818886352863276) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99135754527527676485877768) (lf 1098959680724262932) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2023543) (lf 846753702739410956) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 837748699420786704) (lf 10537312403) (lf 10537312403)) (node (lf 7852236853) (lf 105565196386356) (lf 7852236853) (lf 7852236853)) (node (lf 12396576851988690042896) (lf 105015709204536) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105591) (lf 6789167522324991524902) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 105563317338136) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184567) (lf 112163608428616) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398229021) (lf 1004423677276291154) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227941) (lf 846774593460338738) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162419) (lf 891813888269008952) (lf 9518817189505810874372)) (node (lf 121506572230797) (lf 927827290380107804) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001394393267) (lf 131955086458956) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 134155384815720) (lf 942183) (lf 942183))) (node (node (lf 900803498022609030) (lf 3318163) (lf 1098999263142838360) (lf 900803498022609030)) (node (lf 1315106069726691332) (lf 12080021544) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 17248559289) (lf 860288693293219852) (lf 17248559289) (lf 17248559289)) (node (lf 16175194287) (lf 990866690986868744) (lf 16175194287) (lf 16175194287))) (node (node (lf 44532435656717) (lf 136350381572136) (lf 44532435656717) (lf 44532435656717)) (node (lf 131403384971407) (lf 918839882200645676) (lf 131403384971407) (lf 131403384971407)) (node (lf 1053962173398221003) (lf 105014501244966) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66527500640313) (lf 747678907372978196) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893331) (lf 8855337954478412857360) (lf 10268893331) (lf 10268893331)) (node (lf 31339772796967) (lf 9150449851752004452406) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832787605) (lf 1099000917242314812) (lf 14832787605) (lf 14832787605)) (node (lf 17249018097) (lf 846767996390572070) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 9003002001051137835064) (lf 1409392645)) (node (lf 8117414155484147122316) (lf 810733703155580956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311931) (lf 136354072559706) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986815079) (lf 7305577260705321746440) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 127005875298439) (lf 1116998268757737512) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821735768226848834) (lf 105012756545548) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990771) (lf 6789149493632830849036) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 102265521143866) (lf 3422724115) (lf 3422724115)) (node (lf 11289920813158069854226) (lf 16107044908) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1810637) (lf 122606955724842) (lf 1810637) (lf 1810637)) (node (lf 8389615675) (lf 7453313349478921994260) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 864774695634141208) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9076653869361651826838) (lf 7527136375461634375738) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 111057050402890) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 9002839863767970807850) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3195211) (lf 990895278289256508) (lf 9597689991)) (node (lf 1826977) (lf 7896125283639350624284) (lf 1826977) (lf 1826977)) (node (lf 68723570745373) (lf 1004393985495842824) (lf 68723570745373) (lf 68723570745373)) (node (lf 66527500509225) (lf 9002758780282980319240) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112709673787531) (lf 3187075) (lf 112709673787531) (lf 112709673787531)) (node (lf 1400875) (lf 16107044904) (lf 1400875) (lf 1400875)) (node (lf 1035945575865442438) (lf 945837291984273428) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 68727597867123) (lf 9002812825677532119052) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 7526956208386795044880) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 117659421818926) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071978770998018190) (lf 1004423675128807474) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 14020102025498824769596) (lf 9002920916466635718676) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 828746454143238280) (lf 1116976278525018136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339638497305) (lf 112163071557696) (lf 31339638497305) (lf 31339638497305)) (node (lf 51133398278219) (lf 14965997648) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326229) (lf 93465468403754) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40134926082057) (lf 3342675) (lf 111057654382666) (lf 40134926082057)) (node (lf 4362346513) (lf 109955994976296) (lf 4362346513) (lf 4362346513)) (node (lf 1581247) (lf 74773166751752) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 8117396129536604045320) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 89620398538776) (lf 5301739535) (lf 5301739535)) (node (lf 8633913991695749628042) (lf 12080021548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033081294923) (lf 1004396186532397094) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130803) (lf 891789699013197836) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537345173) (lf 95667175669776) (lf 10537345173) (lf 10537345173)) (node (lf 101716973740181) (lf 8855337974269622157364) (lf 101716973740181) (lf 101716973740181)) (node (lf 63228026216531) (lf 105015709335608) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056439) (lf 765703201487142950) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 109961363914776) (lf 14698373275) (lf 14698373275)) (node (lf 136901614280857) (lf 113263120072776) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832853197) (lf 1099000918718709842) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 97862441107506) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 909828286778523704) (lf 1335429)) (node (lf 121506840682645) (lf 1116978477548240924) (lf 121506840682645) (lf 121506840682645)) (node (lf 102816351084699) (lf 117661569302606) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 6789032397843495747592) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3260771) (lf 2885787659) (lf 2885787659)) (node (lf 30239724216359) (lf 900819985864507432) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 1004411577950584844) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 990866690986934280) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512728584) (lf 105564055535660) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16174669969) (lf 927851479636181036) (lf 16174669969) (lf 16174669969)) (node (lf 1053962173398212746) (lf 105014501376038) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 113643749955258445145505848) (lf 6936741465019331723284) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159251) (lf 113259361976336) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 109963377180726) (lf 101717107957927) (lf 101717107957927)) (node (lf 2007261) (lf 122608834707526) (lf 2007261) (lf 2007261)) (node (lf 3162371) (lf 91266445082662) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 8117459208518689669180) (lf 10000343173)) (node (lf 270351) (lf 102265050841116) (lf 270351) (lf 270351)) (node (lf 33539064438813) (lf 16107143280) (lf 33539064438813) (lf 33539064438813)) (node (lf 6912794663) (lf 8117233999950018412552) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888523) (lf 3195253) (lf 24740957888523) (lf 24740957888523)) (node (lf 1035927981061849222) (lf 13422362664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 860278798225293332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7718199347) (lf 747674509326467084) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570256915) (lf 105561438314560) (lf 5570256915) (lf 5570256915)) (node (lf 133602945179827) (lf 6715425586424339398702) (lf 133602945179827) (lf 133602945179827)) (node (lf 1695823) (lf 1004403883919212594) (lf 1695823) (lf 1695823)) (node (lf 16846315739) (lf 828743702276407316) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210760) (lf 981868287690604568) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339772813353) (lf 109963645616186) (lf 31339772813353) (lf 31339772813353)) (node (lf 999917328870719638) (lf 111063492919370) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244301) (lf 8117414162626811232298) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 9003002003250161090620) (lf 11208351879)) (node (lf 1826971) (lf 113260167282716) (lf 1826971) (lf 1826971)) (node (lf 106115557138589) (lf 860288693024784392) (lf 106115557138589) (lf 106115557138589)) (node (lf 108807751456828358694338600) (lf 7305676339897124077576) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831877675) (lf 136347764326440) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 122605479329812) (lf 44535120453641) (lf 44535120453641)) (node (lf 13724918087124272316468) (lf 8117396131735627300876) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836931263069331474) (lf 7895909104260166680592) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3557187605) (lf 7896026217641687826484) (lf 3557187605) (lf 3557187605)) (node (lf 62127843434569) (lf 1099000916571226162) (lf 62127843434569) (lf 62127843434569)) (node (lf 1007735) (lf 81370840432660) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 98966247473176) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023593) (lf 119859653066816) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439179) (lf 6980100176) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490077) (lf 828760193340211250) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760605869320014209028) (lf 3178841) (lf 990907372917112912) (lf 79791760605869320014209028)) (node (lf 10805780625) (lf 360488) (lf 10805780625) (lf 10805780625)) (node (lf 1581121) (lf 105012488110088) (lf 1581121) (lf 1581121)) (node (lf 1966314) (lf 846751502105542664) (lf 1966314) (lf 1966314))) (node (node (lf 9731956875) (lf 864780749122306076) (lf 9731956875) (lf 9731956875)) (node (lf 4094009357) (lf 864791188308672556) (lf 4094009357) (lf 4094009357)) (node (lf 99740291179273090748661770) (lf 1004403883113906214) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880279) (lf 76971720179724) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 98965710602256) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 927840487606960180) (lf 134702322573461) (lf 134702322573461)) (node (lf 12470512451469747699730) (lf 1099000916973879352) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023663) (lf 765703203097755686) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569883) (lf 113259898847256) (lf 51131384569883) (lf 51131384569883)) (node (lf 9150449853405433594008) (lf 119860189937736) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 121510666272924) (lf 12818645080) (lf 121510666272924) (lf 121510666272924)) (node (lf 3424553) (lf 97863514914866) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 990893079265935416) (lf 1204363)) (node (lf 103914386137229) (lf 900805692213264412) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029098) (lf 136353267253326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 630578720528236552) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 56628003266567) (lf 900822184887795752) (lf 56628003266567) (lf 56628003266567)) (node (lf 1679493) (lf 122604942393356) (lf 1679493) (lf 1679493)) (node (lf 70926084153425) (lf 6124985642184786214924) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 9731956873) (lf 837768497676632116) (lf 9731956873) (lf 9731956873)) (node (lf 16107552912) (lf 109959484866604) (lf 16107552912) (lf 16107552912)) (node (lf 51132458688525) (lf 1099000915765919782) (lf 51132458688525) (lf 51132458688525)) (node (lf 140754200477940) (lf 6936777493816350752788) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14429905047) (lf 136349106503696) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 9150503894947532996662) (lf 135802102669479) (lf 135802102669479)) (node (lf 134155184259220) (lf 108858027212870) (lf 134155184259220) (lf 134155184259220)) (node (lf 3227907) (lf 990883184466690086) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1220741) (lf 3162439) (lf 945859281344397372) (lf 1220741)) (node (lf 778267) (lf 105563585773596) (lf 778267) (lf 778267)) (node (lf 35738221977629) (lf 105015977697340) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (node (lf 31338833174537) (lf 13690830888) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023060679) (lf 1004403881905946644) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443662515) (lf 9002758782482003574796) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 13825761358) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 102266258800686) (lf 133603213631667) (lf 133603213631667)) (node (lf 43435743043599) (lf 1004413779524010034) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846119099) (lf 846758099175309332) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094462601) (lf 783709901133545496) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558553) (lf 113262180548666) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426882121) (lf 1004423676739420234) (lf 66526426882121) (lf 66526426882121)) (node (lf 3440913) (lf 8117477213021594533930) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3211601) (lf 990900775847329862) (lf 13356032135)) (node (lf 1564815) (lf 131951865233436) (lf 1564815) (lf 1564815)) (node (lf 105565801365660) (lf 1004411577682149384) (lf 105565801365660) (lf 105565801365660)) (node (lf 7449960523) (lf 8117333079141820743688) (lf 7449960523) (lf 7449960523))) (node (node (lf 918813498284261508) (lf 3359103) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816082649227) (lf 1080959575597105196) (lf 102816082649227) (lf 102816082649227)) (node (lf 57730333810761) (lf 105013293416468) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905641320629) (lf 7453331359479384997900) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86321931657363) (lf 900799095143464976) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639445) (lf 102266661453876) (lf 3825639445) (lf 3825639445)) (node (lf 44535388905489) (lf 1004413779926663224) (lf 44535388905489) (lf 44535388905489)) (node (lf 974943) (lf 1098959680724205588) (lf 974943) (lf 974943))) (node (node (lf 10537361555) (lf 100065759117336) (lf 10537361555) (lf 10537361555)) (node (lf 106115288719541) (lf 1116998269026631744) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029609626) (lf 115461539430482) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490079) (lf 9002839868166017318962) (lf 3490079) (lf 3490079)))) (node (node (node (lf 84122371432581) (lf 3293529) (lf 6980042832) (lf 84122371432581)) (node (lf 1368227) (lf 810743593928343592) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601568) (lf 1098983321566609416) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1957999) (lf 9002857859474782650376) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 98966985670696) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594852366) (lf 1116992771199516716) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 129206509478091) (lf 1004411579695415334) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577650871) (lf 945832894541742092) (lf 16577650871) (lf 16577650871))) (node (node (lf 6641530511650192507012) (lf 102264245534736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 131953475846196) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309215443) (lf 103360469073980) (lf 16309215443) (lf 16309215443)) (node (lf 1958079) (lf 828753596270444582) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569877) (lf 136349643374616) (lf 51131384569877) (lf 51131384569877)) (node (lf 1531963) (lf 7896134317226884448332) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 134148203995224) (lf 778319) (lf 778319)) (node (lf 3309867) (lf 1098976173398753330) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 846777891995222072) (lf 155653)) (node (lf 103914386186389) (lf 864776894657396764) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124557991190806554) (lf 117661435084876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876645) (lf 1099000919389798492) (lf 876645) (lf 876645))) (node (node (lf 7379382255801213173892) (lf 3244381) (lf 990907372917162066) (lf 7379382255801213173892)) (node (lf 6778363945) (lf 864790088797028392) (lf 6778363945) (lf 6778363945)) (node (lf 12953559201) (lf 860278797688422412) (lf 12953559201) (lf 12953559201)) (node (lf 16175194347) (lf 909801898499457032) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 119857706909736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11745419407) (lf 12482723884) (lf 11745419407) (lf 11745419407)) (node (lf 120410416439435) (lf 122606687223846) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528306077785) (lf 6272640663966070390804) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3691175955) (lf 7527172381168909221904) (lf 3691175955) (lf 3691175955)) (node (lf 1098981675319574676) (lf 837769594571014198) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1089990970954113170) (lf 105015977771068) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8658034801) (lf 846767994779959334) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3440955) (lf 101162049798200) (lf 872488965)) (node (lf 8117288054694580748428) (lf 7084360458003596869660) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222026805) (lf 136353804124246) (lf 35738222026805) (lf 35738222026805)) (node (lf 958565) (lf 6567707497755597504520) (lf 958565) (lf 958565))) (node (node (lf 13624270987) (lf 3375473) (lf 13624270987) (lf 13624270987)) (node (lf 100617059360903) (lf 918839882200645672) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630687948871) (lf 122604942458892) (lf 56630687948871) (lf 56630687948871)) (node (lf 1657395039200673872) (lf 9002677717688710758412) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 720655664502898824) (lf 864793393975787578) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 32439284441139) (lf 1080977167783411756) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832738507) (lf 93464864358442) (lf 14832738507) (lf 14832738507)) (node (lf 140754200461496) (lf 9002812830075578630164) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 48929945329673) (lf 810731499300388888) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 122608834904134) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3350935) (lf 828755795293700138) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 945859281747066940) (lf 4764917767)) (node (lf 1319063) (lf 8855337961075482624028) (lf 1319063) (lf 1319063)) (node (lf 33538661785629) (lf 666607518017028104) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642313) (lf 747672310840082440) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046766601) (lf 1117010363385823272) (lf 7046766601) (lf 7046766601)) (node (lf 963883583378350214) (lf 1004413777510744084) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16309182643) (lf 765688909446594572) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 1335420) (lf 14161240211) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 109962840309806) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071978770998051014) (lf 122607492595762) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 14020102025499227619388) (lf 9002857866071852417044) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6789122479188201341064) (lf 927825091356885016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953542185) (lf 109964048269376) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549287205854838808) (lf 122609640030288) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3227925) (lf 1098971775352045610) (lf 3227925) (lf 3227925)))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 1098987168515031110) (lf 22541666230281)) (node (lf 4362346525) (lf 100059182366760) (lf 4362346525) (lf 4362346525)) (node (lf 516155) (lf 945830694914506760) (lf 516155) (lf 516155)) (node (lf 1925291) (lf 6936804508817045258248) (lf 1925291) (lf 1925291))) (node (node (lf 1140973579) (lf 10939924496) (lf 1140973579) (lf 1140973579)) (node (lf 1053944579064422562) (lf 918833285130780716) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13490512009) (lf 1099000914557960212) (lf 13490512009) (lf 13490512009)) (node (lf 8121147479) (lf 9002857861673805905932) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925139) (lf 900799095143497744) (lf 12147925139) (lf 12147925139)) (node (lf 64325524299797) (lf 864790092823658548) (lf 64325524299797) (lf 64325524299797)) (node (lf 101553901283135817486237712) (lf 101161445818424) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2105583) (lf 6936741474914936373286) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 9150449835259330035736) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297241) (lf 9150503904843137646664) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605853) (lf 115455701016658) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260709) (lf 9002857882564526833714) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 909828285167910968) (lf 1106053)) (node (lf 121508719730843) (lf 963856087935942684) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399583387) (lf 136353133035596) (lf 103916399583387) (lf 103916399583387)) (node (lf 843843) (lf 5460866824533992112136) (lf 843843) (lf 843843))) (node (node (lf 900803498022609028) (lf 3514795) (lf 134148204068952) (lf 900803498022609028)) (node (lf 1315106070263562244) (lf 1080962874132037672) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 9445602264933595545760) (lf 1004403881369075724) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943823) (lf 74773770665992) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035172900632860393480) (lf 136347495456808) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8781505959233624260750) (lf 12885426220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981897982156300426) (lf 122606687289382) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 113643749955258445950943288) (lf 9002758786880050085908) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893319) (lf 9150485859658302554128) (lf 10268893319) (lf 10268893319)) (node (lf 65424633258023) (lf 864791192335286326) (lf 65424633258023) (lf 65424633258023)) (node (lf 2007251) (lf 909835982755938374) (lf 2007251) (lf 2007251)) (node (lf 17249018049) (lf 891803991053746214) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 106501) (lf 3375425) (lf 1098979471933636664) (lf 106501)) (node (lf 8117414157133615890572) (lf 7084387479601361141788) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33539064504365) (lf 14630748250) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047274567) (lf 7453151213295266594824) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 819750800901554310) (lf 105561438289960) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 122604942589964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852679251) (lf 6936723446222775697420) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 12886237248) (lf 5570207763) (lf 5570207763)) (node (lf 11289920815357093109778) (lf 16643981356) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 14832738445) (lf 1004423674591936554) (lf 14832738445) (lf 14832738445)) (node (lf 8255332411) (lf 828743700665794580) (lf 8255332411) (lf 8255332411))) (node (node (lf 84628054144109948558278664) (lf 900803493189976088) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 122609103142986) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293449) (lf 7453331375972059414570) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 103361073053756) (lf 10134560903)) (node (lf 1269911) (lf 8043699236229295472668) (lf 1269911) (lf 1269911)) (node (lf 106115557187765) (lf 860280996443275272) (lf 106115557187765) (lf 106115557187765)) (node (lf 108807751488355205487820872) (lf 6567806576947399835656) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112710479093899) (lf 3219847) (lf 112710479093899) (lf 112710479093899)) (node (lf 32438747504683) (lf 16643981352) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 1004418175557320724) (lf 1646665) (lf 1646665)) (node (lf 68727597867061) (lf 6936804511016068513804) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004497941) (lf 83572547584016) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 136351119769646) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523156041) (lf 122607492726834) (lf 44535523156041) (lf 44535523156041)) (node (lf 1056887) (lf 945837291111841812) (lf 1056887) (lf 1056887))) (node (node (lf 828750302635278472) (lf 7084360455804573614104) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 66524279119913) (lf 918839885421969472) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608357357961242) (lf 120952655151184) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375385) (lf 990885383489945642) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 990902974870650954) (lf 79791760605864921497911300)) (node (lf 10805813401) (lf 112155286667304) (lf 10805813401) (lf 10805813401)) (node (lf 1564859) (lf 122604674023432) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 828737105206640648) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239499) (lf 10939990040) (lf 3154239499) (lf 3154239499)) (node (lf 4094009387) (lf 1080962874132037676) (lf 4094009387) (lf 4094009387)) (node (lf 58829979639883) (lf 860285396503117862) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130791) (lf 909804095912099852) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516071190661) (lf 7379508356586416799760) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025331) (lf 900818889842688052) (lf 134702591025331) (lf 134702591025331)) (node (lf 50033618214931) (lf 122607895380024) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056431) (lf 7748398214159633039398) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 9150485864056349065240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136902151184537) (lf 8043744296414825070664) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853149) (lf 120959097602136) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 1098976173398556722) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 9002920936257845018680) (lf 1138823)) (node (lf 103914654638221) (lf 85770228793372) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001260109995) (lf 9150548944137946316878) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 6936606350433440595976) (lf 1990887) (lf 1990887))) (node (node (lf 5033271307) (lf 3309923) (lf 5033271307) (lf 5033271307)) (node (lf 30239321546759) (lf 12214255656) (lf 30239321546759) (lf 30239321546759)) (node (lf 1679561) (lf 909804096918732812) (lf 1679561) (lf 1679561)) (node (lf 16040714415) (lf 74773770731528) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512712200) (lf 1335340) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16174817425) (lf 13422362668) (lf 16174817425) (lf 16174817425)) (node (lf 1679437) (lf 91266445205542) (lf 1679437) (lf 1679437)) (node (lf 113643749955257345633878072) (lf 765693307493105684) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429642899) (lf 117657408552976) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957911) (lf 9150485880549023481910) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810581) (lf 945864779774967878) (lf 1810581) (lf 1810581)) (node (lf 3187075) (lf 1098969576328790054) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122437) (lf 3506497) (lf 891816087292264508) (lf 1122437)) (node (lf 778273) (lf 837755300919853084) (lf 778273) (lf 778273)) (node (lf 68723570860077) (lf 16644014200) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911047) (lf 666607518621007880) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932939) (lf 3277173) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825541159) (lf 1117002666804314152) (lf 3825541159) (lf 3825541159)) (node (lf 118211393167559) (lf 1004393986301149204) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577896691) (lf 7748380185467472363532) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 13423108168) (lf 5570453523) (lf 5570453523)) (node (lf 102816485367955) (lf 98967723868206) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523139655) (lf 1004406082942500914) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315707) (lf 9002839851673342902292) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107194376) (lf 10200875032) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772813337) (lf 900822188377571386) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951382) (lf 111057050468426) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293453) (lf 846770195413827626) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3440975) (lf 1098981670956892220) (lf 13355835527)) (node (lf 1237135) (lf 117658213859356) (lf 1237135) (lf 1237135)) (node (lf 864795044787683484) (lf 1004403881100640264) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 108807751488355205487591464) (lf 7453250292487068925960) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112710479093893) (lf 3441021) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994736874783114616842) (lf 837765192095219756) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 57730333745223) (lf 990896931314827284) (lf 57730333745223) (lf 57730333745223)) (node (lf 13724936101522781798452) (lf 828739304229896204) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182836929063844724740) (lf 85771570872336) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7852171315) (lf 100067638165556) (lf 7852171315) (lf 7852171315)) (node (lf 44535523123217) (lf 860290895269298232) (lf 44535523123217) (lf 44535523123217)) (node (lf 1007727) (lf 1098959680724140052) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 7084369463003828371480) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023577) (lf 131954281152576) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 14966128720) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522845) (lf 828760193877082162) (lf 3522845) (lf 3522845)))) (node (node (node (lf 84122371432583) (lf 3211609) (lf 115455700910160) (lf 84122371432583)) (node (lf 12953329817) (lf 131948911886376) (lf 12953329817) (lf 12953329817)) (node (lf 11806208975238779568160) (lf 74773770788872) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16108044492) (lf 846751502642413576) (lf 16108044492) (lf 16108044492))) (node (node (lf 9731956871) (lf 927831143905607708) (lf 9731956871) (lf 9731956871)) (node (lf 1351112876580225036) (lf 900819985864507436) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 99740291233316286277107722) (lf 860290894061338662) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880247) (lf 990868890010124300) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 810727106085814288) (lf 10537312389) (lf 10537312389)) (node (lf 103916265447573) (lf 117659824472116) (lf 103916265447573) (lf 103916265447573)) (node (lf 12470512453668770955282) (lf 1004411581171810364) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023647) (lf 9002776811174164250662) (lf 2023647) (lf 2023647))) (node (node (lf 18143888187405) (lf 117657945423896) (lf 18143888187405) (lf 18143888187405)) (node (lf 1116994424628740248) (lf 131954818023496) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1826911) (lf 6980100184) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 1098976173398622258) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335435) (lf 3522871) (lf 101162049732664) (lf 1335435)) (node (lf 121506572181645) (lf 918820090991181852) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150620029082) (lf 13825441870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990819) (lf 8117197971152999383048) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3260777) (lf 10403029131) (lf 10403029131)) (node (lf 56628540137479) (lf 981886979388424232) (lf 56628540137479) (lf 56628540137479)) (node (lf 13691846788) (lf 945832893937762316) (lf 13691846788) (lf 13691846788)) (node (lf 1657395039200723048) (lf 6789068428839538032652) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 88520417976457) (lf 12080930868) (lf 88520417976457) (lf 88520417976457)) (node (lf 131954281660560) (lf 13690830892) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132727140365) (lf 860288695306485802) (lf 51132727140365) (lf 51132727140365)) (node (lf 1153058410315284664) (lf 7305712375291212873748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7896026202252887867526) (lf 9664692240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 113261912113206) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 122608834773062) (lf 1761367) (lf 1761367)) (node (lf 3285391) (lf 1098969576328986662) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3211591) (lf 103359999246396) (lf 1105927)) (node (lf 188431) (lf 864776898684125212) (lf 188431) (lf 188431)) (node (lf 68723839311925) (lf 12818571352) (lf 68723839311925) (lf 68723839311925)) (node (lf 15503777959) (lf 6936723444023752441864) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 3375481) (lf 42334217707533) (lf 42334217707533)) (node (lf 57728185999399) (lf 112158508154920) (lf 57728185999399) (lf 57728185999399)) (node (lf 118210990497927) (lf 1004406080929234964) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577880275) (lf 6936741460621285212172) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 105564793733166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929465358) (lf 122607492530226) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1130536563082215610) (lf 7748479269057321205780) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 88520954912905) (lf 810731499300421656) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524816023607) (lf 117660227125306) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106505241) (lf 122609103339594) (lf 48934106505241) (lf 48934106505241)) (node (lf 3457297) (lf 909820590197129258) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 945864779305205830) (lf 7305658333200028598407)) (node (lf 1826959) (lf 136349911810076) (lf 1826959) (lf 1826959)) (node (lf 103916332548252) (lf 909801897895477256) (lf 103916332548252) (lf 103916332548252)) (node (lf 7181262891) (lf 765686710423339016) (lf 7181262891) (lf 7181262891))) (node (node (lf 918820095555379338) (lf 3383707) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 129205167055019) (lf 819754091852234796) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933703852041) (lf 81370840555540) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443662517) (lf 846753701128798220) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516071190675) (lf 918813493921382416) (lf 99516071190675) (lf 99516071190675)) (node (lf 7852204085) (lf 837768495059386420) (lf 7852204085) (lf 7852204085)) (node (lf 62127843418129) (lf 101161445752888) (lf 62127843418129) (lf 62127843418129)) (node (lf 909407) (lf 990873288862040084) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 9150404799263056248856) (lf 10537361547) (lf 10537361547)) (node (lf 101717107974297) (lf 7600977402648716738632) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956382669815962) (lf 115455096979538) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522847) (lf 846774591849726002) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110510650499205) (lf 3342681) (lf 134148203937872) (lf 110510650499205)) (node (lf 1400995) (lf 864786790262095912) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705568800) (lf 1098953083654496264) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211023) (lf 7748524298456525225992) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 100066497314856) (lf 13892706443) (lf 13892706443)) (node (lf 11142328850567594819598) (lf 100063880069164) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 113813212455051) (lf 909832139229970470) (lf 113813212455051) (lf 113813212455051)) (node (lf 9150697582724241866934) (lf 990868890010189836) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 837748703850086416) (lf 1237015) (lf 1237015)) (node (lf 846777897163571348) (lf 136351522422836) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14430134419) (lf 122608163684412) (lf 14430134419) (lf 14430134419)) (node (lf 9445859000902036996286) (lf 828753596807315494) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 10201563160) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064487979) (lf 8043708269816829296716) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 134155384815704) (lf 1827035) (lf 1827035)) (node (lf 3326251) (lf 7305757431078695960632) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155655) (lf 3440943) (lf 9002857885863061717048) (lf 155655)) (node (lf 121506572230805) (lf 900805692213231644) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399648939) (lf 9150548943038434689100) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 134153237332072) (lf 942181) (lf 942181))) (node (node (lf 900799099506311300) (lf 3277149) (lf 115455700959314) (lf 900799099506311300)) (node (lf 1315079681447624708) (lf 900818886352863272) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 17248559293) (lf 1004393985764278284) (lf 17248559293) (lf 17248559293)) (node (lf 16175194343) (lf 9002920909869565952008) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 1335336) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 102262903357484) (lf 16040452263) (lf 16040452263)) (node (lf 129206509461643) (lf 945860936248999974) (lf 129206509461643) (lf 129206509461643)) (node (lf 66528306077753) (lf 6789149498030877360148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838659591) (lf 7600959357463881646096) (lf 5838659591) (lf 5838659591)) (node (lf 1098981675520925844) (lf 7379562420672666271798) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1810643) (lf 122608163815484) (lf 1810643) (lf 1810643)) (node (lf 8658034753) (lf 846767995316830246) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 1098979471933505592) (lf 1409359877)) (node (lf 8117414157133615939732) (lf 7379508363183486566428) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738222026797) (lf 14362312790) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 6789068426640514777096) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3441009) (lf 11476885643) (lf 11476885643)) (node (lf 127005875364007) (lf 963875879145439272) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834057990151) (lf 990868890211549196) (lf 47834057990151) (lf 47834057990151)) (node (lf 1974511) (lf 6272640659568023879692) (lf 1974511) (lf 1974511))) (node (node (lf 1204243) (lf 927843788759089210) (lf 1204243) (lf 1204243)) (node (lf 32439284424723) (lf 14362001452) (lf 32439284424723) (lf 32439284424723)) (node (lf 121509793849485) (lf 105014769680426) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056315) (lf 6936804515414115024916) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846101) (lf 819738698689347608) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651925158) (lf 12214829110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038389123694614) (lf 1098987168514957382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3424519) (lf 828755795830571050) (lf 3424519) (lf 3424519)))) (node (node (node (lf 4765048839) (lf 3375433) (lf 8117513251714218213436) (lf 4765048839)) (node (lf 1319055) (lf 9150485866255372320796) (lf 1319055) (lf 1319055)) (node (lf 68723570810925) (lf 1004384089891045384) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642281) (lf 8117315064743311228936) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017453136196747268) (lf 3506553) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 57728185999369) (lf 14630469672) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035941177416278150) (lf 81370236452884) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9224480056519836713138) (lf 6789203536828359393292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 684626311150501904) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 112161863598126) (lf 1482805) (lf 1482805)) (node (lf 999912930287337614) (lf 990896933328093234) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 114852675792889672658288700) (lf 9002902902068126203924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 720660063086346376) (lf 10200907800) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737953542169) (lf 9150485886046581620800) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691900403601495359512) (lf 12818514000) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3277077) (lf 945849387216158762) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 111056580640842) (lf 40133852274697)) (node (lf 2214797329) (lf 102258474057768) (lf 2214797329) (lf 2214797329)) (node (lf 516151) (lf 1004418174752014344) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 828737103596027912) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973575) (lf 9664225296) (lf 1140973575) (lf 1140973575)) (node (lf 1053937981793255562) (lf 927840484519739436) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13490503816) (lf 860280998456541222) (lf 13490503816) (lf 13490503816)) (node (lf 8121147447) (lf 891789697402585100) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657349) (lf 9664036880) (lf 86321931657349) (lf 86321931657349)) (node (lf 7852171285) (lf 7527172400960118521908) (lf 7852171285) (lf 7852171285)) (node (lf 12396716465226540187664) (lf 122607895248952) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2105567) (lf 7305676356389798494246) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 7527172385566955733016) (lf 12550627467) (lf 12550627467)) (node (lf 106115288703129) (lf 7896134315027861192776) (lf 106115288703129) (lf 106115288703129)) (node (lf 68725718491165) (lf 122609640210514) (lf 68725718491165) (lf 68725718491165)) (node (lf 3309861) (lf 9002902918560800620594) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 909828285704781880) (lf 1138821)) (node (lf 88521223348365) (lf 10469310492) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001394393259) (lf 13691224140) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 6124949611188743929864) (lf 942187) (lf 942187))) (node (node (lf 1138699) (lf 3162467) (lf 1098999263142936668) (lf 1138699)) (node (lf 1315106070263595012) (lf 98964368425000) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 581699) (lf 860290892316508172) (lf 581699) (lf 581699)) (node (lf 16040943791) (lf 1098953083654373384) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389073414974177288) (lf 10939760680) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953444497) (lf 1116998268757737516) (lf 12953444497) (lf 12953444497)) (node (lf 1053955576194228362) (lf 990896932522786854) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 113643749955258445950812216) (lf 6567806583544469602324) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282175639) (lf 7600977371862391160848) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 7527172402059630149686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728661) (lf 1004413780866187334) (lf 1728661) (lf 1728661)) (node (lf 17248952513) (lf 91265371340838) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 172037) (lf 3408193) (lf 891816085681651772) (lf 172037)) (node (lf 270363) (lf 7379535384781250838556) (lf 270363) (lf 270363)) (node (lf 33539064504349) (lf 1117012562677792858) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274535) (lf 666607517010395144) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 1035927981531652258) (lf 918844280247222312) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217785703672605851654) (lf 1098955282677751820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852679219) (lf 7305658327697637818380) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570224147) (lf 12885450816) (lf 5570224147) (lf 5570224147)) (node (lf 102816619602099) (lf 1015852) (lf 102816619602099) (lf 102816619602099)) (node (lf 1679501) (lf 122606955855914) (lf 1679501) (lf 1679501)) (node (lf 8255266875) (lf 828743701202665492) (lf 8255266875) (lf 8255266875))) (node (node (lf 84628054252200188107210772) (lf 918817891967893528) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1515577) (lf 9150449853951027707962) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 945866978798223434) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 846770193803214890) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 1098981670956761148) (lf 11208302727)) (node (lf 1269903) (lf 112160655638556) (lf 1269903) (lf 1269903)) (node (lf 106115557187741) (lf 1004396184519131144) (lf 106115557187741) (lf 106115557187741)) (node (lf 108807751488355205487820840) (lf 6789167505832317108232) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 86321394720901) (lf 3375485) (lf 86321394720901) (lf 86321394720901)) (node (lf 58827026571307) (lf 1015848) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933703852103) (lf 105013293285396) (lf 48933703852103) (lf 48933703852103)) (node (lf 13724936103172250681444) (lf 828739302619283468) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 83417800140907063963435012) (lf 702640709660016656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094074931) (lf 6863008549512073887796) (lf 4094074931) (lf 4094074931)) (node (lf 62127843434573) (lf 1098983324385181746) (lf 62127843434573) (lf 62127843434573)) (node (lf 1056879) (lf 81369766690836) (lf 1056879) (lf 1056879))) (node (node (lf 828750302635262088) (lf 7379508360984463310872) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 66524279119897) (lf 113262583201856) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357895706) (lf 122610311200848) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3424537) (lf 6936804531906789441586) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 111057654448202) (lf 79791760605869319544422404)) (node (lf 10805813393) (lf 113254932512808) (lf 10805813393) (lf 10805813393)) (node (lf 1564855) (lf 990866691188293640) (lf 1564855) (lf 1564855)) (node (lf 16175161549) (lf 9002839845076273135624) (lf 16175161549) (lf 16175161549))) (node (node (lf 3154239495) (lf 89620666974236) (lf 3154239495) (lf 3154239495)) (node (lf 3020251149) (lf 98964368425004) (lf 3020251149) (lf 3020251149)) (node (lf 99740291233317385855918146) (lf 1004400584578973734) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712130775) (lf 909804097522712588) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876933) (lf 7600869285471334072336) (lf 10268876933) (lf 10268876933)) (node (lf 103915996995733) (lf 112162266251316) (lf 103915996995733) (lf 103915996995733)) (node (lf 12470512453668972421186) (lf 1098983324787834936) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056415) (lf 765703202024013862) (lf 2056415) (lf 2056415))) (node (node (lf 1286173) (lf 112160387203096) (lf 1286173) (lf 1286173)) (node (lf 864792845495992472) (lf 117661166649416) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 121510733389981) (lf 120952655151192) (lf 121510733389981) (lf 121510733389981)) (node (lf 3309863) (lf 9002956961756329164850) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 945857082321141816) (lf 1204359)) (node (lf 121506840682637) (lf 810733698323677212) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001260109979) (lf 119860592590926) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 7305541231908302716936) (lf 1892515) (lf 1892515))) (node (node (lf 5033287691) (lf 3342691) (lf 5033287691) (lf 5033287691)) (node (lf 56628540153895) (lf 1116992771199516712) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758963845) (lf 1004413776973873164) (lf 13758963845) (lf 13758963845)) (node (lf 8855513644349823500462) (lf 990866691792273416) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79724190736521) (lf 11678277678) (lf 79724190736521) (lf 79724190736521)) (node (lf 12886327440) (lf 1080973869248479276) (lf 12886327440) (lf 12886327440)) (node (lf 51132727140427) (lf 122606687420454) (lf 51132727140427) (lf 51132727140427)) (node (lf 136905775554745) (lf 9002776801278559600660) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159239) (lf 119856431841296) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669491) (lf 8043699250522946633782) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443482261) (lf 1004418178912763974) (lf 16443482261) (lf 16443482261)) (node (lf 3195139) (lf 990883183661350950) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 909830484191166524) (lf 10000375941)) (node (lf 221207) (lf 7379562406379015110684) (lf 221207) (lf 221207)) (node (lf 68723570860061) (lf 122606687084582) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 9002677715489687502856) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740152582149) (lf 3309941) (lf 24740152582149) (lf 24740152582149)) (node (lf 2751782921) (lf 109959484866600) (lf 2751782921) (lf 2751782921)) (node (lf 127007486189767) (lf 1004396185324437524) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846332147) (lf 747674509863337996) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 13691543628) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 100067235512366) (lf 133603213615283) (lf 133603213615283)) (node (lf 61028331806795) (lf 891810589130145842) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846250203) (lf 7305757411287486660628) (lf 16846250203) (lf 16846250203))) (node (node (lf 84122774184073) (lf 1116976278524985368) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136309) (lf 112162668904506) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553853078) (lf 122609103208522) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326221) (lf 9002857878166480322602) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 909835982286176326) (lf 11208417415)) (node (lf 1564823) (lf 119857237147676) (lf 1564823) (lf 1564823)) (node (lf 105565801365684) (lf 1004406080123928584) (lf 105565801365684) (lf 105565801365684)) (node (lf 108807751488355205353373736) (lf 765686708812726280) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 702640716170477700) (lf 3506557) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 10994736881380184383498) (lf 900815587817930796) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 48933166964745) (lf 990873288258060308) (lf 48933166964745) (lf 48933166964745)) (node (lf 13724936103172250566708) (lf 9002839847275296391180) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182836931262867980292) (lf 79167790317584) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64324987412501) (lf 7084387492795500675124) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843434513) (lf 1004406083345154104) (lf 62127843434513) (lf 62127843434513)) (node (lf 1007711) (lf 990873288056700948) (lf 1007711) (lf 1007711))) (node (node (lf 3959644171) (lf 7379517368183718068248) (lf 3959644171) (lf 3959644171)) (node (lf 66524279021593) (lf 136352327729216) (lf 66524279021593) (lf 66524279021593)) (node (lf 8191345281055680184474) (lf 134148203995216) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3408159) (lf 8117396152626348228658) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110510650499207) (lf 3227993) (lf 1098993765584617552) (lf 110510650499207)) (node (lf 12953329809) (lf 136347495268392) (lf 12953329809) (lf 12953329809)) (node (lf 11806492703664705601592) (lf 122604674154504) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1917132) (lf 8117414143935113560072) (lf 1917132) (lf 1917132))) (node (node (lf 11745239183) (lf 10940022812) (lf 11745239183) (lf 11745239183)) (node (lf 1433647) (lf 12214255660) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385788735498) (lf 1004406082137194534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781975) (lf 76972793921548) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147990677) (lf 100065222246416) (lf 12147990677) (lf 12147990677)) (node (lf 134702859493557) (lf 119858847760436) (lf 134702859493557) (lf 134702859493557)) (node (lf 102158438020456222074355730) (lf 1004418178241675324) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023615) (lf 9002812839971183280166) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 119856968712216) (lf 33537050976269) (lf 33537050976269)) (node (lf 1116998273120780440) (lf 136352864600136) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778331) (lf 14966128728) (lf 778331) (lf 778331)) (node (lf 3162411) (lf 990889781536456754) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335443) (lf 3211577) (lf 1098979471933440056) (lf 1335443)) (node (lf 121508719730837) (lf 10469343260) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227824150619963546) (lf 119861129461846) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 133056612319394) (lf 630578721601978376) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 10847144912193109426215) (lf 12482723880) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1630279) (lf 1004418175020449804) (lf 1630279) (lf 1630279)) (node (lf 1657386792662138960) (lf 6936642381429482881036) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731940489) (lf 900819991971561526) (lf 9731940489) (lf 9731940489)) (node (lf 131954281660560) (lf 1117004865827602476) (lf 131954281660560) (lf 131954281660560)) (node (lf 14832738507) (lf 828755796300333098) (lf 14832738507) (lf 14832738507)) (node (lf 1153058410315284664) (lf 801722102901522452) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253401) (lf 7379400274593406222360) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 117659958689846) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 990900776048754758) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293443) (lf 6789203553321033809962) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 990895278289190972) (lf 2617319431)) (node (lf 778263) (lf 7600959364060951412764) (lf 778263) (lf 778263)) (node (lf 35738221912093) (lf 122610311200831) (lf 35738221912093) (lf 35738221912093)) (node (lf 1108016365720617126) (lf 7305658325498614562824) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112241161) (lf 13825065000) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023109831) (lf 891794096455729172) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880243) (lf 765688907835981836) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 14631067738) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273753084066) (lf 9150449847353957941294) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100949364644900102929432590) (lf 1004418177570586674) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727732084797) (lf 846758099712180244) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 101715631349909) (lf 819738698689380376) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339772715033) (lf 119859250413626) (lf 31339772715033) (lf 31339772715033)) (node (lf 66526426882073) (lf 1098989367538212938) (lf 66526426882073) (lf 66526426882073)) (node (lf 3490065) (lf 93464394596394) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3260753) (lf 945864780378947654) (lf 1122313)) (node (lf 8191210140627507527822) (lf 10469998620) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 105565801316508) (lf 1004413776705437704) (lf 105565801316508) (lf 105565801316508)) (node (lf 1958123) (lf 9002776794681489833992) (lf 1958123) (lf 1958123))) (node (node (lf 918820095354028164) (lf 3408255) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 129204361715851) (lf 837768490630152236) (lf 129204361715851) (lf 129204361715851)) (node (lf 57729796874249) (lf 122605479460884) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712114357) (lf 846753701665669132) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268876947) (lf 9664004112) (lf 10268876947) (lf 10268876947)) (node (lf 64325255864341) (lf 7379562419573154644020) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843385361) (lf 122607895183416) (lf 62127843385361) (lf 62127843385361)) (node (lf 115457138689183988937637950) (lf 1098959680724336660) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 102264782405656) (lf 12550643867) (lf 12550643867)) (node (lf 136901614297269) (lf 7896125307828606435400) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 122609640079442) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 846774592386596914) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110511187370117) (lf 3391835) (lf 120953259130960) (lf 110511187370117)) (node (lf 1466531) (lf 900815587817930792) (lf 1466531) (lf 1466531)) (node (lf 12953559225) (lf 1099000913752653832) (lf 12953559225) (lf 12953559225)) (node (lf 7584210991) (lf 891787498916200456) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 105564055535656) (lf 11745222791) (lf 11745222791)) (node (lf 11745452199) (lf 864793387331960876) (lf 11745452199) (lf 11745452199)) (node (lf 129207314784459) (lf 1004413778718703654) (lf 129207314784459) (lf 129207314784459)) (node (lf 2039929) (lf 76972793987084) (lf 2039929) (lf 2039929))) (node (node (lf 1677910023) (lf 7379562399781945344016) (lf 1677910023) (lf 1677910023)) (node (lf 1098981675520925874) (lf 12080611380) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16309248211) (lf 990896933999181884) (lf 16309248211) (lf 16309248211)) (node (lf 8658067577) (lf 8117396146029278461990) (lf 8658067577) (lf 8658067577))) (node (node (lf 85835946946058649289785356) (lf 85764860084252) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 67624059232299) (lf 113263388508236) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827031) (lf 120959097700444) (lf 1827031) (lf 1827031)) (node (lf 3391789) (lf 846777890384609336) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p38664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x168a2d3c5f90b4d16862fc85a08b4b17e42d2453f8bf614fa84cc559213113c624884f089eb124427a44ef892213ba2bac4930ae9465e13e9196a2ef09ec8bb51538bfe454a8a7c65d229d0aa607f82a8a25b1b1489650eb84fe43aa887c465221d440e2479102a22f17f488b50cf88da433a186c47106190b8e13e82e285cf09f417342e584fa0b922eac5fd0ba942a613f90a88a8f18042a345458c0215122a5c6010a950e9e23783a6875711bc1d543ad88de0eb2210c46d0841106e236841a883311b420c42b384f60aca157c27b055d0ba613e82e8867b09fc19e434184fe0d02156c27b055916e62ff85b88b6f17fc2db45b58bfe16d21d2c46f07490ea623783a8868b09fc1a2433f84fe0cfa1a1c27f06850bae13e82ea8b6317fc2d845b38bfe16ca246c46b091942ae34490aa8bbb17f42ee45d98bfa17622ebc5fd0bad176e2fe85daa31f0f948c7516384fa458a872c5ff21c9441e13f9106a1db11bc87651a182560cac89c8156a33f14ac33b47cf91861f3a0ffc2630172429c11c81fea33b05ac0e342b18c7a0ac23ebc7d70481466e30a86e08fe7230c3f951838322460c0e34871911a21c240bc8c3102d4666029825ea32f0c0405182e6a32b1f2445b519380b618f4265519181fe03ec010518f88de1bc40c783a8a2e3463c8b889ad07762a4a8b8c3d122e1463e4f08b87077e2a8a8c6c1e901e6097a3eac8390fa9462e13981c4a3131a1c342861ea30f11bc0c783a49183230c4604a91a30e2a444d583bd134d2a461ea83c31521461e1eb83c107a62752719d1871c6607ec0fe8e0c9c6738cc0fb8e1ca30f38a470a81f91ced4616027803301052e2e17f82e493bb2e2c4ee51838bfe42b48bb86f70b6d1076236841ca303090c12681c4a2ff013c04147fd90561ff25c5cb8b07a20eec54b4b8b95560efc5c5517d849609640e249dd93ba26dc1dc89e4a2f745d48bb5179802e020a8bbc04f056545d631d86370ef945ce13681c4a2e3275c1dc89e0a2df18b4020916d8ca645ae0379169913e1eb644587aca2cf09cc0e650c58756063c0cb808890074314401441f88da107a8b2c1df0451458e33680ab05d11a4e349868f0c3d458604982d6a2bf266c05c8a5ca2bb17045f7515b8b7e16f45fb5159a2b206a40d28e9ca2b33b440d18ea2a2af393c78881a51f4d45563b587610e45454e0c885b48f43124432e87a1229d4546121824d038d453e04c82d6a29b090c12681cca29704b4017836721ce452687081548f93222c3e448678c4a219c43088a311961f94458828d228f0f5c36947cb90561f2a8a2c6130c2a1cf2856c63d2159450e3b8876d0ed60a9c1d6825506190aa63b8876d05520c328a0c67f0d4144fe3c18478a27b1fdc3ef513b8d5e04ac0aa832b2273202c3e151378c0217fc2655135834a0552899c30d014a040c287513181320b52405c8cb101544be13981cf81f204920e5c1cb048a073a896c1470b090e3e233838ea257015408184ca856309ec02d830705611436050850ca25307840ee850ca24f17fc85a802103b6097a892c82d2247237440151218492096c092511f84ea444e0c881cc81c31b9c88940dd81ba003c070511d84f60ac288dc0a10a1d42b613d90ac8a9318040818548a233028428851178e6615fc2ec51158cc619d2889c467052619fc17e823d072144460c7827507c20732887c73103b21002886c46d0e721a143be510b8bfa11b439d877ca21300ec24e51078d8a051c1a0422d8b96145c601422b8456090c11651058c460a32881c633008e12c2880c2b705161eae03687258fc223343d547218e4a1d8c39050ff90da23743e650fd858a0a2a87dc3fb08b543e6018811f01b543de0f78156a1eb0d8c176828ea1e709b40e450f18d320c6a08ec215023a035a877c26d04ea11523cec79d116a1b52876c6fb03360ea20dec1bd036e097a875c6c30e760d0a874c12d02ad439e3128367051d439637d819b0b69438e0ab90e18fca1f1e45187c69093212446587b0a1bf00e424e50dd83061b940d990db8e2643663e8888d118d435e23381810dce0e4438990d59026237445e408d813e035a045c08d001a022a869d0d3037e05ea869d0c904be06e40bd50d18cda02ac28750cf8e72106a866c09f05fe0b9a865c17b0036432409080d6a19304e409b825ea18716bc37e50bf8c5e430c32987eba17e1faa2a4c6950a91429613f83732149431e0c783dd03891fc630085488f4b1e943f848439116210a862c8dd114920ee46588488f2b1e5441d50c38002430631782a0a17f232c44c47f791961fda85ec83d109542ee23f83f8a173064412f489b8f3a219a428c62d095d1e663cc889a907b1e6441e47a189e61e843fd47ed919a1fb23d0c7a110a142de23f8454901b232c3f547f9901a22ec3fc47bd91561ef285ac19503320082859c19703260082858c18d03160082857c0e9022542b602d82b2a15717f427c854888f7118c23d50a986d604ec1a050a781720432852c13b0d760d02851c245049a08a2850c1dd03c2144284ec247049e08a284dd09d2142426a849d09306b20d247ee50a186ba0d247f2509d86b2427284fc7690ec2077c20e509ba13642761b1834f1fb5426e7e78355200d42662a98bfea12f156c2a68992a12b15642a78beaa1273f4c1a78ffea12300a4017802d1c19) (ReplayFast.packedGroup 6 0x2252957c3230d920e12956d0b300420cc41d452ab878606043738390a553191456552a7a2ba27ec4f585bb13e945768ad915d18494a965968b150b82271a951c1fb03fa3a8a950c1e500414a7e3228ad2a347191c8d1529d833616e294dc6e50e1d4a660ed8222828305140a0825ea52f15e42d8529583be1144111529384d210f43c183c708f14a464cd855118354a3e3c187290bc2480a946c46d03be097a917c1010d1248ba945c1df083d489e0339226a33b09b486b919ca51317c48f9925f004148de173868d246d4a1e34a81030a95494e0c49252a50b08448645283868e497484d5281813e49fe33282e6a49f266c60d855517ed477692781eb23ba107a93ec24f232e107a93dc1890dd2090440d838ea4f3057c0b78020a4ef00c406b52758af216d2939c7a30f9e06aa932d26503ca0cf2938c03f054549be12a83aca4db019c0d95265a20e499419f526b8cd60ba2934c2370805499e52e85e71819499636185d8a4c700cc042526188ae089a92fc1db02c60892887c325221d497609d833ca4b7066c2db5259832216da40ec81d0ebd494692885790ed6176292bc6bb0dc149560ef8226a1af17c4126818d0316470c8f990d6a4a71ba41c752518af2175c2da85012169493e28081e90bb5493600b817aa3ef13e49244855a3ee2152925c1e504bd49263b08765248f176c922c24f0fe11f563ea8200a48700dc06b5241849e176a91fc799111d4276115909d045204940198077245147b68f6847ca43711b490d523d806644c4010523ba262020a91cc7cf106211f291bc66d0fe148d631c84c8a46742b42735231831e07228eec2e705c619b48ee522f8972152a721ce8d0572390a916c82b0b9d48ae23d82010fa620d2893c0cf224d48a60ed81dd0041489e0c081b2a44b0784114522383b6058c11352218f0611048ff521f8de61df290ec6830a79486e39a841d0d7f1afc3be42fb8d060bea90cc27122c9485e32992158f321f82909c0510109484639c841ea41f15e4906c5d90ed616d23e0c0e90cfe1f028e8c44323a1482e0748110a413074c3958402a40f199417250b98bfe42e2902c783240711ec3a49201914620ba8ffc26b017a477a8fec16702b600828fdd0ab09f2040407e85d723f3160401051f790de16928fac16b039547ce06a8175044947c639884eb0b9d47be23c91ed8fa206ca8f5d0b3075547a6078853ea3cf1cec2ee51e58dd206242d251e3831e0ea28f0c0e923bf11ec8da8110a3bb07ac2ed47d58faa23628edc1d90e62100a8ecc24704aa071a8ebc18f07554756027911ca3a7060c0d951d18f0611ea8e7c1e10bb547360348112a39718f426451c983be115a8e3c24f0249471641588d6a38709b40b58224a38308e48dfc2ef080546f627c854891b71cac46d867f059a46a64529123104246a417d51bb89f21d3e0f5873b0bb51a963b985b68d3f1a943a7869ea37309943c4847aa36f0b3417d51b58f7e20d28d9c549063546c6075853ca35f03e485551ad91521a8a8d5c0a101bd22be41b88ae8fa31f4441a44e38942138a8d4c2390805469e8988086a34b1cac3a451a38cfa1a8a8c6c68305f9173639485cca30714c406e517b84aa07328b7c47f08bd45060698224a27f1ca43a447fd8ffa1f6a89ac0a301561fc2898c04b009a097a880c79f0fb11f0608886a10f8222ba87ac6890a95439e00a8082a1bb09b48ce50d7819a0082866c4b50b6d432e0758112a18b0b2c20150af828e1b141a148d591aa1f3c0d950a7806e432a5c5c27b23052a4623790c493bb13648b748e384f645ea433c35d10cd03861e080e091c300a488048df8b7e437246ec0272269236e3c0914091a70f0c86b48d184c6429a466c5fd23191e8604c87a0919709ec5c548c39522277245dc463227d22d632e913090a3123c42848ab805e439a446c62521e90476018811c91171bb438d488184fa433223ec46308f90bee23482fa89ef124427b483984d642ba255c48f095512c624784b08723119c1c842fd88d20bf217cc46905f113ce24884f288f3118c23c447788c611da23ac46308e915ce2498572895b123c25644af891e12ba259c48f096515be249856e8aef124c2bb4571892615c22e7c5f70b9d14f62fd853c8f4f20e43d34837907220da40ec83910391f0641c87c08483223412047d3911a1f4a42bc88d10ad20ae44688808f7f22343df47d1911a1f42005c82b00151fa641587e88f6f20ac3db47af90561eba408c82b10211e7e445879e90f7222c43d47b591161ed2434c88b10d122a645588a8901322ac4044801915620023fac8ab0fe90126461804890df230c43748a391a6234243fc8d310fd208e46988228fff234c3ff489191ba2242436c8dd10d9208646e8820902723744094897914622d2443c8a3110d21e64518878910b22ec442485d91762172426c8bb10991ece45d87b290eb233443a485b919a216a40fc8cd103d1f7646587dc8f27232c3c94861919621823afc8e30ebd225646f875e912723843af489191b61d7a308c8930c21223e44886108fbb223c30847db912e18423ecc8950c2109063ed82408f4f1f7412047a38fb20902024c7a70091002e3d1800a8f3f1e7c005479b8f36002a3cbc79700151e4e3c9800a880b1194202440188ca1002201c465080517462fb85d08b9b17dc2e645a38bf2)) (q (ReplayFast.packedGroup 6 0x12c42b98d019136210267ec623242e4412367c6210ca6227444b86cf0bc230aa67cc5bf13291c96392828a99eb1da4237877708d633d24eec6210e0a277267ac3f707de1b7c38d4cf182560d4c97a4ced8d5e2f6a05ac7df0fce1e4c3e480b502ad339e43487e699671e7c3f34c85a12e2fac2a88988975f1dc4128858d0b26176253eca7d175e37e43838df2975f1c2c3848e0694fb358c6b587051add1156331911881db1dc412880ed19662ebc6878d0114fa115428e8517190a33f405086630a22163c2ec445581da32cc53e85990ed2115412b877702e2163c68585b5180a31264f785bf0e36303253eca7d005a14bc6424a7d8a2a11b4238852f0a42321467e8a7d19da196432e82e519cd29f66428c4914f933b604a8baf1a1e03b465987df107613d42e5858f1a0d312698382ef19cd2ebe076859519652d0604a87e70f6a031a499c62d0955162602884c883a719fc44940eda642074c68789330fbe202c3f2889708aa0d1c01787e70f92055c0aa8b4101da162468c40ed81da099422a834726321b5436984430f060f5467a847919e220c41b4881719da4aac1954589805e4c8422a834703a6343c49987e70f9205540ab87df101603b468581a719e20ddc1b68cf519da10a419686b30b12341a5a0c1d31a1e18942c98d18926724cc0178a7d88aa0d1c974828e926711b42359309260e33d467382ef190a088422d41d3805e11541a3847108d6074c68c8625126622ac146930719ce0bbc18b8c85023e2d046894933a64200bc22a834712661f9a0e9d321005e11541a381d318922ebc3f387c902ae05540fd81a314f92ebe624802f25d211541a3828f051a4c241608a7d99ea0ddc67849338f9224ca0e9c25708da1ddc235858d1a16341c2da8a7d03de074a59fd149051d29f601a9321005e11541a381570f861f14430888514fa127428a852119fa172c2f44a7d892a139467c859f180a15c42f08c2681db11541a38d130c4629f459f802f26420a3c3f387c901da33d45d78d1906ee33c40aa81a71a1524ce499815698730884236846b08b52f6e38286d2975f4c64689862308aa0d1c53e8b3f005e0a3c3f288970da61c1468540ed94fa11b42358aff1a26188c22a834714fa2cfc017828f0fce1f249908157175e3464689862308aa0d1c53e8b3f005e0a3c3f3843701d92ebe2118d130c4611541a38a7d167e00bc14787e5112e1f9c3e4814b08da11ac3649319070a4c7c68390e90daa10dc57f4b3f9966115459f836b19da0dd49858cf496830b146244b3f94fa344c2358cf1058629a253ecd1308aa11b43b4877708e211ac984930719ea339c53e8cb306ea0dec6788d190e3a1c1c5d782cd167d29f69838ce705de3214238846b26264c84017930719ce4c2467a8d130c4611541a3847108d63124162828d0fbe202c5a0837706d234646769319065a0b3453e4b419a263124162814b04ae09242358cf1038a4c3a499c1ef08da11ac0e9c1fb08b633d2076c7c908aa0d1c017932102ae05541308c3908da1184237847108d61b7c5ed893317622e345a092ab03a6060440d824101de03b43cf53198d5e4c646765321825a04ac6838ced263f11b4237931d828e1b141a2531b806a127298cc46d08de1aac3568345028e341a98bc287262b1f8c06247f98a5e1272001c003000a0b5c3fc832ca6174c24236846b26162bfa984c2ed26114c4e08f8316a62311b423892f8a61f068c4d5530d961e0eec57d530b87fa4c26673930788da11c490351478d5e04ac983832b101e202c3e488b1228e0552983c3bf07824c160aa91950da54c0e35d833e8fc71ecc3f15301844607dc97fca25144610ac51552fd88da11ac22b52fb8e0a2df297cc09f05c54bde01792f582aa438488252f389b218b402084b0a5e300bc0aa90e105194bbe35981350ae54b860d3815496674b94146445588aa33b49708b32a5db0a3c972c6d3169f225c3f2445588da11bc238846b16660d4c1a4834f196633c467a83ef0382115410d9121062d2cce237847125ca2ccc2368b4f15ba0b349038ce6a5d74b9c1f852e5a5ca4ba63118d12a5cb11bc23592eb07de4ba40e08cb325da00bc0cf92e502aa1f1c3f2828f25d211b4238846b062e047c64282f308ae33d2976c46d08de049c095833d19d94ba66248d130052342c237846b25d60fbc0cf92e90dfe4b94238862309c20b1488287e70fc21eb43cc80730cae041c34c831ea5d733c4972846b25d60ee45b152eba5ca2a2a974d2e508de11ac5be83f119e20ef41e08a84a5cf1da43bb871aa5cb4b84676846d08de11ac1a48353069e33c46598cf507de05ac22c52e38e360fc2970c46d08de0cfc92e86bb19660d9c68c52df87d605c40e452dd88de11c496dc04f0559168e2df85a2a5b310f445d52d788ca1cac44852d588560624374832507620e3c45d88131059477e13591dea5a72fd45f5855713112d665138b6d086e2d62968c9950aaa304a35fc6c30d7d4b3e7968367203d098e0178286840302ec1318200a59b09342ee521d81e24872965c191038d4b26069826f04514b1e037872505194b160f5873b0bb14b0e07980f500414b060ee81db257f01ec03a8020a57b234495dd1b508f94ae60e9872b08014ade37c83aca56b1ba40c48390a413112c16692088b47060c37285a2a567205c41252b19046) (q (ReplayFast.packedGroup 6 0x17fc71f8e4b8b762b0a71fcdf718da137c6e54e2d8dfe17fc8ae4e2b8bfe17f435586ad193e389e09e85849c4b225c44e4e218b7e2dd267cc389065531e61b3828c87e711fc1f94c4d9926464c6434be58bfa18045b3c6630a15237e02884c491ab020419048678dca060c3c383d508fa20c43e7886f118206cc2d284d90e251ff639d81eb083d1ac63c187292405184602d91ca8b931e2c39144a582561abc1ab815522720cb2251c70b057a194a14cc243238d07d667c899a82ff18845ed40ef87f60ba205ac7c910d205542df85728167011c15040498092126c33b404980921ab401a803b0046004432c8619016604d40968e250c4a02d43ef87e50fee225c71880ef0da61c1471a40ef868e0d8c1a18e2907f6101c71182ef22c102d63128619016a0d1c1b1835d06860d047148e27080e0e4c7118e2105de0a2c15c8e348167012433186190cb21ab424c80350076008c008800d092602cc7168625012a05fc3ef80b5068e03bc1b1835d06860d047148e2707f6101c1c98e231c420bbc8b0828b0ffa1fec14c879e82ff184c32c849310c21f743c985730b3a12a471540b5851e0bbc3328e228167012431280b306ae19643568023092602d4455914b0fbe1f9c3f2880b10c21f743e48897065615cc87486d50da60f0c0bf81f50efe18b446f40b580921894059835705de012433186130cb21ab424d8499006a003424986650cc2197c72a8c4d189e396433c86a91cba395c3be8bdb0e0a146426d88b117ca2d9c3ee872107be1bbc317862d0566132471f40b3816618941b380350cc6184c32c86ad09361264011800d092621ac45c87db0ae61b4c2ce84c902fe18b425484a5094602d445582ef0cca397205ac0b517ba1a342a2417f89320034309859d099200d43328e5305de39fc2df914a8167008c312937906ce196435684930f961fa4874815511560a340fa81f905de02cc005817f0b92184444b889b0daa1b4c2ba85730e521dfc1eb85bf11aa1d222e4c613093600d400682990b921ac43328e4d26de38e2358d37f1c9d17263568499006a008c00681a710ce15cc2ce84a9099239fa240c0950a364cfa0c3c823080103be1aa83671c49012601a80491d0e00ec71b812d18f231f424d80230022003c00684930cc614442e484810fee21842ba935f0ae2183c30386ab1cc64de473d937f2716397c049916105aa1e4c1fd80ef030e0d0c74c83471c961f9c3e4815703ea07c412088290d61120624d8035007638dc0118011001a1f7c9b4938c809300d401d8e370936008c008800d0902012474c4c7b812a04b40fc851b0b96055c3e1883b10c213d414dc60f0ae90126096862326f2025463c8c7d09264da49bf8e4b1cbe1f7c3f3865d0fee1e4c3e49161116a055c0aa80ef03ea07c40bf82410f4620a435887dd053618b402446b18d621acc2004481806a120428c8e8e890300340088023006a00ec71b800f06a6398c1b08e7b2716126c1a3835b1cde4e3404a8c7b18fe1f7c3f387f710761ed406380c503de041c9bf8e5f0cba458445a84f309ea0fec17b85330b920cf422c81ed020a0e54240825ea71b392c74c538b85de397c9c2c66527094de61799378853719743fb87930fba0a6c45a4e2b899238aa9c4c47f08ad4e1e1b182f3051d4e1620382e8a7071c142e1538186ca07dc874537f8cca19da9bec6650ce94dee17f927ea6d30bbc33b86651cbd392e311828f05160d4c1ad82b91cc639bc725839326d21854159537986c207dc871828ea6ef198c2875375a42a0a2a9b9c1e10bb9339e16286ad026a339c6f953718c5a136402084aea6df0e4c159536d8c5e49c29b5c62d09b2194a3f6c7ed0f2d4da61a3835b06820e4c737529d8df64a72169c2d3051d4d9e2e08a5ca6cb10dc36a5363a6aa1c3a9b0c46d08d60ddc22b51018c4a1abc146832b05a7202c3ef42d185a60b4414bc295052e4402915c26524554d7e09a86b30ae94d76236846b15be2b842148a16a6b714a49acc6630ced173e076847108d60a3415c85cf062d4d5e2158ae0a6ab20dc4645353865a20443ed53518f0e1c3c464883708f94d3e3c3847ca69b145406f534b901a0a829a4c0110036036a9a3c01501b50366008801b01b131ce236846f0d760db419f45cf81da0adc08f8c72812f1ab4096849301da11843ef87e70fca21843e488970ae615d487481550da61b542df86e503061ca42f281d504c21dfc38988df118e00fc41582410f26025c2e753458c3219da3e0c7850f814d0e38386d288ab14a422a5341902e1eea99fc5cb09e94c9e26f862d008219440368557095d03b6993852f01da4b74890932ca67b01b48b48650a677026432e853509e54ce63168650a17b42f427953378dfe0fda175c61905d54cd61ae828c9087210c3ec47fd8cba1ff48a7533382e20712998c7af00dd4cbe1e183d515e54cb6238846b062d4cae34c8674a653184c33a532781da11bc23882af264b184c33b53238d3219e2990d0d9035d4c6634c8650a627198c88d530f808201ba985c02f03460b0496353098c321b8297ac46f08d64baa974d2150c9d48fe04980c4a29311b42388e078cda02ac1754ce799ce15ca6f9c02906aa44126b7d23f0ca5346690a86509a17342c6024d13801a1272687c65d09e5342e60685bf13dd341e273910899db18841ab8cec8963) (ReplayFast.packedGroup 6 0x334c38d870525a2138426a8c47029e33025f4c5fd0c02134429a8be88963204425893311ada146c2c780c70ece1dd438d8e3f1ca7163c72985cb25a2138426a8c67029e365a71fc5fd1bbe172c6154d6d89622044998851b0b1e031c6b687051bbe172c06385ff0bfa180460f8c09182e12545f984a10c9636740a78e3e9adb17fc2fe8dfd1bd6172c60f8d6d18114e269c487070e0a359a9c4cdfd0e1635ca998c0c71b824e2499887051b6d4e263b387750e354cc606393311b6d4cde62f814f1b1d4cc66d6851d09b64b465fb9179892a303273dc5ff0c0218bc3168cff2326363a729c5fd185539362ff86011a1a464c6ce4e2780660704705c04f011138062ff86011a36464c6d44df78bfe17f4713456d82760d0a258c811018e36ec70280950962031c70286210ece1dd42c78de30e3637c4382856d09c213546f3cc71029e36822b6cda5092217fc2fe86011baa167c6d09193029e3444638803f057e194c44c87930ada30aa6eac5ff0bfa18046108bf1182a12542758c06896336940008005004a31c42c7814f1bc637c46d086ad0b3e13542584da58bfe1804317862d1a9b34448c98da090a7199433947b790a61edc06148118b323314408858d19b233342e585fd1651337e311802d051d20462cc8cc5018e337c3ef8d4d10220d1c1bb8cbb005a0b0c882481199b202bc1258253044a353422e845f07f6163466688111972101c1778cb69023172c09a86b326be21ac408832d069211fc65d4cdf99be35361798cbc99bf2184057824b04a608946628cd919be0dc465c858d199a172c9af4cdf90c220ec22e858d199a172c240935f0cba32e42038cb6995b07048c24c77802245e2449c8c1112515ae2b587dc8f8b17f429885f2818f353429787c50b1a379c6fb80c70b32337c0d28c77029e36942cf85931c0217fc1258253195a08946dec1f914a935363e2858d1bce37dc063859919be069463b814f1b4a167c2c98e010bfe37546028e4d0a3a32b2624c0470c6612ba3e2cdd50f8a14546248cad0a3239ea624c7c50a2a17f4300850d1b7a145c700858725a237dc6f38c77029e36942cf8e4c8f8b37dc3e28c490a5e3532624c7750ece1c6c063819f18911f16063819f0ece1dd46fb871b0f8a3126624849522b51f167058cad266237dc3ba87670e36394c3e28dbd0a4235362ff8c048f8b053c6d280c70f8a38042c38de70b3e353429a8dd49a9b17fc3008bfb182a125471647c5812a053c6d2848f006a031c0cf85ff0bfa172c6f3912d0b1e353466f8357025600ac0fc81570f861f143c987b3007a030c083808294a317f430085350b962942998c7670eea37dc38d8c77195a031c12e85ff04963754092810903e94b4606385951bee069466f51478a4a2f92729c0c70ece1dd42fe8df70e3630ac2ff85fd0b7e307a6c3c051226d31ee99887da829f17fc30092d0818f053c72982590496031c6568d870a5e437c2c685991bce37dc0e3859f18f5361e8a380c7195a44e46de814f04b2092c300933721be361c0e384e51baa36949b4c5170a6a2ffa6c3d1391b7a394c2c78de70b96361c28b8dd4a66f031c2978cac818f4cdc063533f87ca1b8299bc14f1ca609642ff824b0c0216342cc8de71bee071c2cf8da525a3014427284c4818f031c8a3ce010b2a161c6f3814f1ca60964125852b1bee071c2cf931b18f713946d240c79c1644e46de80950a364b4463d914719be07e406387b50fce22aa968c02b228e337a63dce0b18f6451e89c8dbd0a36394c2c78de70b96361e3b387750bfa37dc38d8c09185635b624a85bb17e531ee2ef80af227236f42ff824b04a617f466f822503f2189417983671b0e31ec0ac8de70f8e44b43f28d4d051a12948a383fb1ada11fc22d52b1820e0c5a901c5fd08a948062fe8601015619b428951cb8d760d0a89cc52117c934be00a80d6829f34bc295814e9a5f27bc5f28dbd0c0234bc27589f29a5f17f44fb4c498ece1dd46248df6829f27f44e3814f1c0217f48ae91390496094c6978d87044e111c1bc89d29a5f38042fe915d2272053c697844f08461b241d789f713c61ca43c18477238f48043a24d2f86ee4e220a7ce010bfa457489c8e0b029e337c8e389d32396086c65683551a9a271c1778d2f08fe101c22b51cba38e274c70583631b0d471e0a78cdf1c0217f40bb915c829f382c70085fd22ba07bc89c824b04a6052c11391c7068e0da42298d4d02561abc0178625029e1f0c3e4880b116e0cac3698389266d471e705836713a546b62ff85fd2259465609586af0c4a00bc0aa91950da944e63b3877522721c747058d6d13f61c246fb51399c0217f489c915d934227dc2f289fca27344e44e98d6d0496094c8ae916182ee089a8aec2590eea0dc422983a913c6276c1de86df13f544e67298d6d04b217fc3ba860106b60d2466f8d4d214a37dc2c883ab2326379c2cf8da49d0f09641258595039139ee5f28dbc85f703c417d4e4d8bfe17f460f8601182630142868e4c9ca7394c6ea8e87092a39ea747c8790b893a1e30085ff25a22fba729ce7b1ca609742ff824b0c0237542978125010201d46fb84c51b4a133c5f74e7b8bfe30142ff860118262f946de85ff0bfa13ac60f4e6f8bfe26542ff8601182615446024e5f8e624ac48874e538bfe27d2727d1ad106539362758dbc9c7f)))) (q (q (ReplayFast.packedGroup 6 0x33bc6758491226e0d5432e86151bee34249a983fd19ee1c6c726837525f50ffe31085ff0c02464c6c78d391a461244357865d0fb61fa41f98cad18b50fce1628df285af18842ff860107e6464c0278d8f1a72348c62d84910d5e197416282d687e7188467f8cfb19de33ac24880510d5e19742b58c4b05af1f6c3f48df2800704bc662888f0962031c2fe86270c1a18bc3168e01053e115473d800319f633bc89b803d002a01442b58c4b005237cc3ef87e70f5a01b408382d719d602643c981350b1e342216bc0370ede094c33282e9011a086c20e4003818e17fc3009193278218b469c83550bfa115473d860b0c121dbc12984211a4602641f98d7507fa0bb416b80030fee1f7c44643f386ea086c85b429f8bfe1804626412f8962031c2ff8601053e18bc3168c4d018e0a7c3178cc50c5a380431586290c1618343138609111e0dac09d87670bfe1dd42fe8601006e115473d84ed025e086c0bd81c10e360fcc67d84c3226e0054099c49501bd04be311836b235a1dbc12985f5083e49741c98c371a1233ec6758cf7226e02641768363007a01442b58c4b051200a43ef87e70fca1e7c3fb87ad112e04bc099914f05aa01bc03683ff01d2099c3d3875f0e061b4a276c037018e18bc3168e010c4e188c33284ed013e33ec1749137080e00f40288cf70ad6312c1b18029051a1f9c3d6806d020e0b3e29780da853f031c311888f06d604ec8d68cc5096217f41678cb11bd600dc22a8dc10d9e346c15c881102f6086c10e8e050b961f64332809f25020ba417b886921520e2414f880d1132194434c867290d30cec339831107dd1f666c591ad1bd6124c3b782531a62107c32e82ed06861aac3ee87d90fbe21a414580050ae9204615c85fd08aa37048d68deb0926188c0cf81c118fe00a401f806f0f522034150936d05ee0e2485492810d5635bc69846cf8bfa11546e091ad1bd6124c01b80c70c460dac09d876f04a60a441c984ed1c0242a492e8d31083e1854355865d043645dc3ee817b18fe1ea40cf82c500524c3a167c88f198a1d9c3ba82cf072642a430a91770e360fce447839306d6497430085ff23261dbc12986cf083e0fcc2978d0687e7223c25880c71886324c162802907e6067c40843f386d60fca367c88f06d60e4c92e86010bfe464c09d84b1018e092c129840709da16546498229007605ec0cf86cf058a00a4408c9dd194913b61c990a90c322202167c88f06d6331425880c70ece1dd4276819f03821c6c715856b059e1994940809f05ee0ba42038b730d9e00a401f806f054220343d446cf98da1b3c62b456b85720b1462542cf8bfa11540638623235a0b3c6848cff19d6343424986ad0cba2042167c5fd08aa07040cf80c70c4646b416787051a5636dc6ef8c6d092219743568029007e31ea167c1c1235a031c2ff85fd0ca62264406916d07124db414f8a77158a2b244868c4f18ce0b3c2b5516d86d61dbc12993c524b938ae3118c87194a310c15c870522d92dce67b8d0d0d9f0d8c97d44ed911e0dac276888f0d9e2dcc9ce46cf998a223c25880c70ece1dd42fe93bf1c56321c15c871b194a1c145fb86cf22f14e7609d876f04a600dc0bd821b083e0d0c30c8b798a5e19da5b9c88f0276092c129866525020b941738595080e003c9ce44ed911e0dac09d91ad09621de412e85fd061a48042768c871a1233fc01b817b043a086c6888cf70b960d8c3a18b7889db0bdc0638623111e0dac66287670eea0ae427687050e36194c44c880d053e0e241fa44ed911e12c40638ca506d604ec8d6803702f6087410d84ed0d5a377a276c62309da35f43a18df089db36dc2fe84ed06c6360c6bb85cb185913b624885fd0c021b545bc8b73116213b43ee53c78a5e19e29e2d3bd083d4f0e04f82e6a7331aec9cc53c18cca22029ccc7670eea4e629dfc88f0962165465453bd84364cc28b6c029007e45b25f4cdcb17d236729ddc5ff0c02237a9dcc11f01054ece3d78844972f0e2c5cb52c7807e4b1a9d8c5ff1c4338844e953a38b3e3082662c599111d320e0e0811f2309223e2588c83196e223c2fe8455198a14bc2c98cd927664e8c6644cb7899a1fe601c87f8911f33949d885fd0962320c22a8cc50922031c3118cb5007214bc65b888f0f32334c38293230c9932de2fe84b11906115466286590cba32dc04f82e70cea4ede18980daa767163466685cb27654ed62fe86010142144a9d9c5fd18114ec62ff85fd0d5a1abc666912d197138963698e250c9d4ebe2cf88990f2a440a9d6c34108414eae2e58d5aa7530f1c0d793a78fa211e29d2c17701b94e8e66c851719894d4e09a86b326a54e8635686d2a73f006c0bd48e1807e23829cec22902f512c689c84b0a7371aec9ccc7230dc14e5e30093958aaa2c8a9c9c13b02f54e4629a8c48a6cb10bc9b2538f8c5e00fc15f82a0a1fb188c87e4cc18c460a2a258ccc10b2a12c29c6c1c101054e2e10f933188fe0dd422f52d18cca0ba26b7c65d0fb933062588cc51ade330271fc47f064135be06387670eea35bc2c98ce519a61c6c38285871baa167c6664d6f89aa334a660ccc5096202bc12e824b1982053c623852b199204940848519132135b62ff86011a261312408c7051add12c640884b119b235b46624cb58bfe1804317862d196a464c6604d6d8a36339406387670eea) (q (ReplayFast.packedGroup 6 0xa7c305861316f1183659f84b1029602bc0a7860d19f629646ba804f0c16185c30a861304b2092c12987750dc219dc5ed8aeb05de348c17f88cb055a101c1d483e308be17c41124bdb8496094c1a9835b121a18a41c9847f0682117c00d9288967f12c4015814f0c1a33ec52c8d750c4630bc027860b0c26000c12c8775068e0ddc1b8862907520b0c156828d05fe1f84691879905de19443398313272e255a52cca59053e182c30a862317b529660a78cfb009e183430586150c2600c408f80830c46067c67d8cc5110200bc52c83611a460bb459f4c2f8c161a645994bdb896229645624b338c2619ca562c02f26f129662ff85fd024e04b42c287da8d9f086c921460d9c021b3c0a7860c8d9f17fc2fe86ad0d5e1f6c896890c8c1b33ec70086210c16185430980030c1a1b3c258888f053e37dc9da87db1b1e124c3ee875f8cba220469146cf9c02188401783670d9e18a438382c316651b3e67d804f1c02183440583670d9e0ab4310860b0c260bfc6918e4d17b622e43f48a5905de2de414f460d8c4222c43af83670c191d7e458889919f618843058615111e1d7c4ee8ac5268618a2562c6210006389c72684cd0e0a194a52cccfb0c42182c30a88ab111e1d7c14489dd86aa0d744868629072642a23afc4b1053e223c67d82c3190618a2305c60b121a296431489dd068e0d743af49dd8c16243452c86290586188c8d687db0926361c00187670eea30bc69189dd053e480c6c7865d158a223c2cc8e010e3a1c1c3568b7d0fba0dbc3ef8d7505da0a224eec60b121a296431482c30c4646b43ed84b1005a2772617c60b121a361c67d804f04f62b14258888f053e00cc09d809f00412b16305890d235a1f6c52c8629005e0b0c31189dd851a1f9c3e48e4d102304b4970460b9b0e33ec02782590eea0c8c30583a9056503be40587dd065a1964077460b9b0e33ec8bb860b23a918365ed8e4c8c17182c31183530c1a0bdc67d804f05fe348c408829f10d300c408f8086902300bc408460d8c1600bc1a9862305ee33ec306829f05fe348c408c2ef01260a3c3ef87f710160b5430786ce8c1b00c40178353071233ec0278d93023e020c0cf83dd2276480c7008d8f0b26368428b849516dd182e67d84b1111e320c14f40038c4e18bc316860b00061c0c6c3860d111e204448683550b323802408c6270c5e18b400187030c160d1c52c862910d21d7e9cc8e008c1b18bc31680030e06182c3138cfb06a60d6c48689dd0c51000e162862f0c5a1834486875f0c522b14270860b06a6000a3afc3490c151836562805f0c5a18bc12c876704961dd43068629039a1c8c0d488108c1b2b1402f862d0c5e09643b3824b0eea30bc0a581a5038e1834700871b0e0a26da306cc2f0c161aec1b0862f0c5a46b43ed8c2f025a2b140d280270c160d1c30686270bfe18046269193226e1d7c61b8cf7007a005c3d4829f0f260d0c049840719d5313667d83930682005c9b74c378c5e18b48d687db025a2b140d280270c160d1c30686270bfe18048c991370ebe33dc01e80170f521e4c1a1840719d602649018e7a985f2b142708002958b18b43178e4c921b17fc300890c90d30d74305c62d0c5e182c726480f806a382a3d3c2c505191b3e1c483931a7204ac195460b8c1618b4317880f1c021c1436787750ece1c6c3d3888f02e227ea3d3c60b0c5a18bc4078e010e0a1b3c3ba87670e361e9c313814b13f6096412581c707ba053c8bb8cfa8c171e9c316862f0c4e21a40d2860b0e0629660a78cfb13bb013c9b748698c5e18b443487db0eea1d9c407871b1c021c1436785fd0962223c14f81770b2a480c6d28e7b0b96394c52c85e7185d21a62ff85fd225a2774305c62d0c5e203c70087050c06182c36988b11016189c0d28703029e33ec69c9177025633e2407c62d0c5e203c2c687da901f1e9c316862f0c06182c3138ac5186e33140cf93b116fa04b401781a50e06053c67d917707120e4c1f18d39065621a440787c902ae312e0f7845e986f312c317862d0e0613843018029058a0a343f387c90f5a01bc0038c3698971e9c316862f0c16189c0a78cfb22ee013c9b783891a7204d4195880f0f9230de6628b73805e0552562c7a70c5a18bc301860b0c4e0de41b68377196a00bc096886902aa1f0c3e3880b0fca0a341628703029e33ec69c8cf922ed21a6017819f034a1c0c0a7803519f635d402793790106047c14f47a78c5e18b456287db0c5221a4161888f09620a7c301860b240639ec2cc8e010f4e22c445c88610fd20a3400285750b9616546d24ac590d227762c7888e921b34e48c98cee90d30964125814b039218b43178e4d0c52069c3ba87670e46204638589fa8fb717fc3008d092326365a3ecc03101111e9e301860b26851d7e2ff8601098644dc266803d00dd1c0e2ff860118b6464c62546cf8d9218b431787670eea1c6c97d8e4c8267223c36484b1053e1d9c3ba834706ba18a40998cfb1aea18ae1c9847f25c504ce01b85ff0c02464c261913719ee005410d81328c5317fc3008d59232633ca16bc5fd08aa223c01b8003025e33143b7825305ae199404f82e9083a13b610d83ff8a5e037a16bc0c71c02188444785ff0c020b5c8c983ff1b1e34e469184910d5e19743ed87e907e6047c62d42d7818e380416b8621111e1d9c3ba8cff19f6) (ReplayFast.packedGroup 6 0x1e0c4cf50e384d64af286bc5f924f542ee310934290cf16ec43350b786aa4402678c02f19e142761ad930a8e971e043a5509784ce489a843c73b23b9418612290d691b710d446d505f84d64782471d2dd11c541762389132989b050c62647a78c461e9a82bc11f24ed29060178a409f1b00ac9c04f1d83b247c2748c5f123e539f6135920a9cf700a487e4e53886e4ae2715c26523a1380607c90f49a2f0b5c68b4df78c5a18bc7c64df384fe09f46eac4571b7b117c0ef84209b4b00e429191aa8ba7174c2884d9784de42726bac6fb24b535b62f68d6c9adf1b9c1c74d6d8af234ea698cd3117e534fe68292d29a7b41bc84485cb210d34ee0f085d89a73418482e85cb20ad34c64cb8555182d348e69184df09a239f2691d05f09a63a4268dc0590989342612682450449341668285550abe3062682c9930aa6266267fc635098d33ee02a825e99f3425c4c8855517fd33de67b89990ab2264267bc55f0ab6302a679cbcf0aaa2f12677cb9d0aaa2e4a675c361069e3c8265ac26f01ea097a656c3df055d321e643835306ce3fb2643cf5506aa3c7a63dcc7b06aa0d4c7a34c7b9e3a0d9c7f34c5b98b63fec1b38f2298b70d541a98f5e98af03b415c82b51ad5313e8ba82b3031a4662626c25304a2312e35f8342986f1bfc6854be9910a2192528cb4d01d2266a526c68d0c3d27a613988cd257e17f4925499f8bc21ca489f928f11ae08bc91647fb84e212323bcc6df0e411d7e2c38df0845b1abc19541518266092c12985fd0b1a2fa40a88ca51bbe12c40a58593044a37c40fc822d0ebe2f946db475f8b96146c526422d896237c40fc8dcb14a214846db41518b1a054411685931bc508b62cc81330b3e223c0968593111e000c0998be909aa05443af82d719521de40278035045a1fec0cf849501111fee01581550f8614843ca8dbb1b9e14d4255477984b217fc12581c718e2069424a89e88ebf164c2ff85fd0c0230146098c1f09d62f946dd4151826613545f485ff0496094c2fe85df02a2167c3af8599044a1de460285e3183d1de62ff8a548ebf167c2ff875e82a3177c09984d517d2163416b824b04a6327c25881f9029608943fd8c37009e00d40a8819f0ef202220a8cbe90496177c129858d193e12c40a5822503f200ac16b825902a21f1c3f2899f039208b466f82f31aee0ddc8b74c378296096412581c718ce06944cfc495133d1fee0a581f904b2092c61b81c70ff6319a61bd31b0ef31de46e24be98b1a04cc30092030b262fa429790df186e312c6d893691b89312e2c685930b32437c61b888f240617fc2fe859f189a30bc6258dac989b166412c85ff0496071c6268c5f034a27d2626c5ff0bfa312e2e58c1e986f378c2cf849f09ce373c617c11f1cdd2fa62c98df1240636dc2c68ddf0b9604cc24f8be9185e372a5f4d2031b6e12545f44c2f8bfa180429a851717f930461b6834097e304b40958d3e82a305640a88347024e04ac5f38d3f0d760d041ad83931ac12fb61f081c897cf17fc2fe86b90b092f6e01790e305192cfe1ad8a6294830d6c14649dd8dc2243630c8672890300c4240462986ee42ea305c47f14b1120602793b885af0b5c686429b8b960a6c24042d78266135416b86290bfe1804258888f190e163c9018d0919fe167c3058be68c57006c00880d68c1b179452a42d7921a33fc09984d50ece1dd430682d71a2118364868cff0c1a04ca16bc5930e360b5c2c3862b1ba924368a39203190e12c40a58d110496094c9018c87044a07e43bc8d048ff706944d047798a3a125452746298ef218a23edc1f914851de609984d50ece17fc3ba85930e360b5c5f885870c57167c6844629826613540a585ff0496094c688862b1a3618a42c68c87044a34240fc859f148118ae26a87670eea1b24382871b17ed18a69018cff0bfe17f42c98d110c1a1634684859f0b962fb2306c6011a0a14d428b849517fd0fce455913d11690b5e68d87051a1908b63b38775068e0d9c1b0835b06a608b468d8d8b1ae618ac6a9422d85ae0d4c1ad83470ece1dd4116939b1a6508b6099835306c20d1c3b782530b1a164c30686bb045a33dc0278393067e0ab417f841e845b1aec2c9858d006a04cc26a83f3045a18a4684422d84fe00d424f859f0c5217fc116875f892a2fba314c04f0726020c156830f07dd08b63bc85ff0eea17f431f8d111a0a187c116866319fd18360a585ff0496094c6a58d3f0b3e183469d9203044a36f4644460d8bfe17f430085cb182214d469e43f38d764cfc1f9460b8a6a34121f9c6bb0682005c00d8593006a11fc1f9811f010e144e24a80da87e7052c1258253044a117a16bc35306b60d841a3802f0bfa18046b38d0d1afa351402791ad0d760e4c9b782ad1bbe0d0419f861305ee04b400d83fb080e144c6958db708fe197404c83ef05b2067c3fd87c91896054214fc54f157d04ce306888f0266163c3ed41338c1a12c414f888f0c161c0c01486230006124c59f8e010d5a0b5c67d86290fba1f7c3d383f306c627744868615026518a632c93b50ebe363a16bcb3f1c021ab4249860d09620a7c311800305ae1f7432c8b7885af12c414f860b0e0600a431187df0f4e0d74314852f05ae13346b64b3f998a18363068e4c94b30e4c1f8460d8c161c0c0d282c50296092c12c81c71369182e0a78d930c1a))) (q (ReplayFast.packedGroup 6 0x18de31b911c9c770ae471d5489857233f272ec2b7291138e672e82b91c7152de35686d49c7b52dc73c82b91c7952de15b82c51f1552d673482b71ef952ce2a98abea12b42545f154b1858a3a22a57ce89056e3e3a725ce4b1599390ea548e42a95b26d42e08acca9570b1415b8f72a9530b1415b8f92a91300fc3d554478c461eae01487ab05194c5e85881cca61b024c1779316a3735224a234e4fa61a27023c4c7891c9e46e295ed30d257a272aa53c429087e2c0aa52c4331755528e13489eaa12b42545fa53d5978a4f545ea54a18c4644faa4fc78908f952765e885bf13c5526e2db92a6a9330ef41ea89d8a92f1e2435041ad84d206b2a4acba3077627e2583cb070d39524e12680aca923032c06890b2a27f0bbc89f548f89be386aa46c24504aa0492a45c6450d3952261348265134128cea44842b088628caa44cbc30852297a78ec5e11e39521e1a28384a90b30c460d855317ed51560f29454a9071c5430f47978f321e5aa40c24d04aa02b4858547f9ade51f611b8400a38b179c4c84f1d8f0610ac78e91c5234951ee0bb822a902b05dca0e4187830e2052a31c42f086228f240cc78728c520264048818a8f3500c95354778aa23062a3ac3611ea951ce80e8705203d51c680c907d0e0e41ea7e7cf2706a63f3aa37c21504f151b60b49172a87b0cbca1e841c8967011c25947258e4a01ba679ccf3130150563b99415149951ae2188a2ea8d33ba426c8efea8cf4854144546593d627cc2a689ee9d4700b475154638efe2f623d1c9eb0aa627ca0f9c1f30f453fde7ae83531fed11e63c48478a8c3170449a545f8f0e11e2a2eca3b175a10dc5ec5267a4ce30d2a2dc34f1fd951667ee83552085515e31a84caa8ab16042ee481d8bf22072a29c6bb0681514607c8546a89f1e1c5ea544d81ea0172831c57d0b69416682c8e7fa0c6137c2688e7ea0c73a542699062a0b33a2482c84d920f5512e6ba92a6a89318d42614357a00e3c9c1ab8fce884b109421d843d1469511e4f182611475199e2f385e51811143e333850ea88b027404d825ea7bb015426345a58dca12849ee85a4a8870c949295441814e097aa17d0b1285e0082a1fc20301bd50f612683a8a877003400a80dea8732f3c5e5854d178950460cd9411075950de79c85171e8150d6383908aa86717ac2ea53f7829a09843bf86cd27ed50c633482e4a6434c8438954138bda504aa17c15d038950b630a86190d2d4fde0c086e727ed50ae1e38b7ca6c70ea41d381972239258e20d896308394a4e1ea92930d9a4d8aa14c57b0b69509e2bf84f90ba9509601b817aa847197c339542183be1144197841ca83f034ca0ec5f10455506e13d827f074d506632f8674a82f00a43d58e7aa82b12d4a004a4d8d222932a09c57f1a754cbe2da85b10332131a986d32f2619504613f86c50c3d503e48a861ea81b082c06f540b86660ea28f0c3bd23c150260c783e522cd501e265805907591ba659685bb164d138e37484e28a7f1554075853ea80b19143258a74a80742d42db47158af6454a388c7150e9a1c42a00c57b0b614ffe082825ea7fb028c173453f83121284374853ea7f72c54591854d16394fe62218a1e903b1cac40e53f7a6421c3a72fc40705c92d262fb8e5e968f2d1c2a88b48a7eb006c00b8104a7e70cbc87653f183360eb29f7c7650ee61c6a72fc4671cbd4fb61f1871ca767099c4af52f380824bcc9d9806ca7d711341a28382a7d33bdc3838ef890ab01442a3481d88ce1ba440e92b48a7f215429f53e797ea170461850ffa1fe06ca9f2c24d07594f8e0c08d6ea7c31b942d253df902e0e429eec23d0a7d4f6e3168cfca2d301048b49338a7b30e0c19a845aa7af43240ce53d58aa62f3a16cc7f705b14e9e134814d08764e9c0d853d38aa62c8a259c63309654f460148e7b09b201043d550d98366436438753cf83360eaa9a5d34b0fbd4f3600b808489c7062427140b38c6602ca469c5c111a54c3e9878b2ca7973d641a98ff2a6f3050c9bc53c984ca110c45d487f90fe20ba9e2c5f1238544fe016923f0fc60a2a3eac1d50faa44fa9dfc14d03554ee69c085da836b101c1c141b1836a08c40d851ef8f0e47ba9dac05705654ec61f6808aa3df09a48f7530b813a4c2a9ced0af07594e6e4d6814d140d4e5e0f58420a5c7016c88e50db80ae4b8a84bc6e721b6425a3f5c62f271e1fac3285355a6aa1c4a9c0c1eb03c211729bcc40906854db63d4806ca6d31dfc366870ea6a7003c00a8088a687013c02683ac9a5f0034697527ba4f62bec1d88b0ea67f0f3c531530f8b7e2c9a985c20901ad482e01b920aa5c70e6415952e1813a082406f52d3906246ae40b92b4908f003c8d544e38942138c2d2886d108d4af61de89bea5731034174527b876e0f24579525b89421692925c13b068148b611080dca44f43240bd5169a2d201b2905c21b02f6006c06b51f3828216128f8c171070d478637387129127224c3894b079182229a57fcaff087a10945834aff95fe10c458851dd94d229e42158a66a3a3027c06d50f5902643d28d5c0150109466609f8340a2f3107c94581e701bd45b6137822295332ab421a8a98a27b0144263513b82860d02899caad08962812880c12b045943f653c89ff088629a287ac8bd0e1d25a600a82e692c7029c173494f929e258c21b8968933f) (q (ReplayFast.packedGroup 6 0x35c45f4850b19c617e444184e51bf6369c0d3870b1266171c43cc8791081220e42c888318f9216642c8e0890bf026c05087f090b315dc6b882c717d217ec42c8563021232bc2978aba90b3142c6718be910bd15de5f4850b19c615dc63e885910bf217c43c85f91bf606942e248598aee31f45f485fb0ac2158c34c8109278e32ba2bbce0917d215dc42c87952a8a217c43c80350bf224cc6d384e52a8e0222499c5fb0bf224ca2bbce0917d217ec2b181070ac21a6401a850b19c617e42bb84e51bf6369c31684ab108a21043f488791b12191c2e14d89805e44141b08e3f1b11550e1618a40a69b02542784be997d2550c63e4be9899a220e2858ce3006a15da321c1f90ae22fa42f445718bee17e409685708aef17ec2fb87f9093a32bc29585211c0636fc0fc80950bd213c441d88828a1738249a6850b1b7e15dc441887310b21f7c2fd85f70bf216547018dfb0bd2136c2e181ef0ac2158c3218647020e4d7c657802d01720a2a9afc52f01b915de2fd85f70bf220ec43084ef09e2183c00485770b1e37a2285c5950a15354609e80209807136c7044a4b8bee3022355c6ef22a512b602084ac8a17380c9a685f70bf2198c2909109099a163c6f4954d195e55442b7935f0d56354413f861f0a164b1452581772a9d142e2fb85f90a16300c25f86f70b61292e2fb8de926be35442fc856f0d5615c4093954f06de0d146c490e503fa292aaa8c5fb10c6216c9958560aa9f17dc2fc85710ade4d7c09386ab06863542aa6c03b0a424424331934d0142446c06f81630ce224dcaa5d22f00414d36aa5934d1b7d552e28b954aa69b55346578515007617e4050934d0ff24ddc25a84b901be058caa4554d8a3a552e2ca8e02a69b145401d85f901424d3410e820308aa198c3fc937702c6163c2ec86710ed648bc2d89549927a00829a6c03b2699551e0cf85c51bf555162fd85f9007a01442568da6aa8713746fd46b38d660caaaa0c07522cd44d6344913524fd54fe2ab8b70990b32145f14e07a862381c3f8553d88de1bc43be50978b82425aa9cc05b2a7154ee4ac8067134925b64e7806512d954e631e84c6929301ac0348948aa6f1bdc2db526b881e49aaa9ac6bf067d4bb631292ecaa671b0435e877c93cf1bcc3be86c10b7126164f3898500ca2abaa98c6b70d6a1df2a13c733284d54be135952d888211ea8e6c26b0aaa47328c6c16302ea46426b3c0f12319358e6b38d6304bd54ae37686eb0c3d49b623e823d10621f3c93655298f1a0fa4a8d551d84d65472a93c3e523ad5496377871aaa471bbca90c4b5219a547e12a854aaa3b4aec08953e1830616fc9f0551b88a61fea936c26724d954663a6847caa2f11bc1fb8c56aa2b3f541aa902680e71bbc2db407180e60004038551388a24a2a9d3c3c7274d512626194492a2318e43be550fa2a208922d2c5bb0b492a360b3815b08e2464412f81dd23f922b63228a8c900709ec18646a384d611ea350c67f0d42200c17e45a58cfa1e1432286a3114e22b443785a482234aec088550d831e07122d2c8570b495416a828544aa1754245718b09087a2c6aa84d50916be11045b655098872111c5e45507810e012c028854a8a7f19f429f5505899201543f8535795be4d5c577547d80a2021a9aad35508f9234e32588d2a73b19843394cb3906220b440b882128fa0e3a0acc19b1aea43945ca939c82a30544063415382b200140a94287856e00fc6598286aa070f441dc89daaa0330a461985e514b5513e13981692582088aa14c6f32851504e3c2944ea8171bd4a0553e387864f8aa00c6f3280147a634191e88f4f00a43d353cf8e66504a38ac6f30e294b8e37d93ce972b18f497140b5825a02d25c3c6950d120c62551caa3172a0f041e98b86a9ff392c55954fda04a0ae47be4b95972a0ee45e354fb8c8e192c5fa54f985860ad47cc530fa61e271a7bdd01d05723dea986c02d05724c327d2cecf05de3e92a7bc2b51f253e0e15c8f829eff3dfc15c9028a9eb004400b8088a94f250c47685bf12792c2e16487f31061287658594a7143953ce15c8ef6a823504487254f1802600640444cff80a233faa77cf8f057241eaa76c1bb04bd53ae5668ac30b7e26d2a74cf8f1de63efc83d8623057244faa73cee305de3ed284cd04d05723e1a2a6d0990a9a302aa72c5591595538e7c282b92081153684c854d183106ce0d987d18fa211d2a70c04f0c6d537e1778faea9bb0bcc17694c505723b12061c1f902ae0024061429f95960a7c55d54ada95a2acaa6dc3d313f55326a6494d987720f4c5d254d797a216ec5eb4e479c8e0b1415b8f9aa9ab2e241df89e2a9a706040c18b9ea93b52745eb4aa395462ad41de8a92a9a32a8c55a83d5135922be457949ea99f188c26c80410f55383e70f82bd1c1d53360b881ca94cb29a453b83bd14c9532e74a82b91c89517680c8e6909be4092519ca3328b953265eb83c11711531e5548a95077a2b32a4bc06b0365219e1348866915f22bca4b4d0f8132343aa62c2f305da3a9a7d8cedf05de3ec2708c2ed1c21391e72382b91d2d530e15b8eb8a9833aac1778f62a97f396ca5ec2ef1c71396e70782b91c3d387670e82ef1cb5388e1778e22a97742c48c554b987a60f045794f81870e0e4c1c24e3b9f0238ec16182b51c9138ee71d8e6c9f030b0416282b71f01) (ReplayFast.packedGroup 6 0x21362fb84f118562fcc2bd85f9183e43945d085fb182e13bc3a8859b0a5a21342da87730fe2091c07c81c7132e27dc1e19096909b17dc5f985f9183e0644a46893889e317dc2fc8c1f0af61bbc2da84f10296166c5fe851f10992ff62fb8bf31812437c98d855b291a265a278c57b0bee17e460f86ef0b6a2fcc49f85fb182e13c426e884d10ca166c622851f26352196884803b09fa42d2426c5f70bf2307c2fd8c170af61bbc2da82550fe21d94a9244f18bee15ec2fc8c1f0dde16d449f85fb182e142c6ee8cd10ade219442685fb0bee442424d8515216a023c27e84f11b6915de2e08576927313bc6fa84dd099e126c63a92131b4515ee2fd85f70bf2307c60b893f12722fcc5fe84bf18ca03e44cb855b0abe3024614857b18df19bc30f4c6598ca17dc2fc8c1f17fa17ec60b84bf127e1fc4aa2857b8bee17e42bd8c1e98cb17dc2fc8c1f127e17ec6328c1697fb17dc49c8bf3127e17ec60b85f9183e2ff42a58c658af629325fec5f7127e17ec60b85f9183e095407c95370b6e265c3b986f30ab6151430f84fb181124e62fb893f0bf6305c2fc8c1f265650542a2854b04aa029449c8a4b8cc6144249cd537219a1dcc3798545116713ec30f48858a8a151c3b985b984aa16e2441c5450a8e1db4920487d8baa175c3b6924490ef07ac8f348758cc2187a42ec5f9127a17ec60985f7183e1db43448a4d184615fc2ac85d510b717ac60247338e661cdc30f483f8d121fc22e9c6250e860d8ca5b45778eb608d411f87512641159e07c854a8ac717ec2fc8c0518262fbc2ac855b184638044ca456185fe2e52277c5630a2a142c2fb84ef0a5e14ac2908ca31bde36d442c884f1136221c2f4856f03f237742c78cd089df158c26d85150a1617ec2fb852f0a561484671887310ee20ec430885d110a15bc2b0869909de21646dc8daf0bd2163c0fc8cc289df17ec2fb8c9509de1964339456390b6158c28585670bbe16542c38ccb0ba6338c43988610ade327486f84e518de15da2e9cccb194633446ee90df0ade139443593830aed159e28585d3006a4c6c272856710ea328c6cd8933108220fc44d884d0ade377443e9287250234a427b8db50cc61154050888290fb21f428b93131b6921f62fd85f714962ff243ac50b0ba64c6c2728567006a17ec2fb8ce310e621d43ca8c65116624cc2c78c91197e33b469b827f028e1b1443e8bdf0af211545fe85171b1921f652685450a96028443cc1010041174e28585d319c621cc430856f10fa166c64e8c65007644249958be9127212e425a84b710f2187c39991170baa04e4054802092732f7c88d85d50bae1dac12685b490fb142c2e98ce310fa1fa42c789391902317462049398072437c2738939265616042bf857917be12e4526885f00412f7e2fd85f9182524e62fd85f710f212d42bc893890f317e449e45d38a1617e46f78ca318d600e486f84e710f2163c2e985171b6a115405093770b0215e425c954890f330f431085f50bf2166c6ee856f10d61fa40148ce71ae21e9c6a18d65068e0d8c13f813b21a635ea2b1c85b0ac6142c98d84e510f22f7c2b38587199731944398ce31b3638fc6ee4c658f2a2184499856f1b29159e6cf85671bdd2f7e2fb85df0a3a166c6048a4b8bf215e46024879a636139428585950b1e2f7c28e8a4b17d255442b78d951bba159e499887919c5158e42d850b0bf6159c2ca858f17be14745258be92aa215bc6328ddd0212338c2b1885d10ed2fa633086630ba92f7e6f78de119c62fa42b7456790b6159c2858bdf0aee31bc6718def19a2161c62e8dbf1bb931be439887d10c21fa42b78c6f0b0e317466b4c6f98ba332a2bbcc6b18de338c2c388730aee31925efc5df0a3a174e2fc859b0ba62f7c60255458cc6187a5efc5fb0bee12d42bc8bfc8ba717dc2fc8bde8acf142c2fb85f909ce1274884800f0046174caa285670bbe14745ef859aaa8b01242b7886b27071fa462e4567815e159c5f14c0390ba20fa2e9c5f9188a32fc162810925e5159e9c185191266211441f87e910ba159c66b8ccb0ba6330a2b3c5fb18ba22ac6378c41017a14642b3869918054e0e6cf8c911b2a14642e98d8ca69b139498d53358d4e1df227bc5fb0bee026432e84f6a65717ec2fb85f9183e12d460b50d3806e086c97090d32586037271fc9331082226c2b7485b899a137c26d885a9c130d7c85d485ba63631aa425c85b1095380e3c5952497c30144272808897bf2f7c2bc8be09bf700d4272947c9bd3165466e4dbf8aee1f7a6d3c4b51c0135c6161933499c717e49c14caf814200dc06d4c7d8a52028406d4c5d86ce1e9a601cc5d0a4a19e242cc5fb0bee4d322b7c6ad0bee17e42b745778d5a17dc2fc85768b8f0284010457790c215ba285c50b180637ea285c5770a2a142c67185c718fa21646fd8d891bd2437c6b88cae90b3171c63e850b19c621646f48dfb1b1317e40d285c50ae22fa6430887290b315dc28a8be91ae232bc01c85871c06145c6df866308aa446c05085810af221626b8c5770a3a35c25f4c69917d235c62c38e028ba7198c2e94be98aee145428b91151b7d171e70485770a2a142c67180352636171c6f485871c06147428b8caf1b7e028433184552236220e2c08579265621662fc8c23127a552a2e3c4e51b4e24cc68085708aef382442c8c7d0aee))))) (q (q (q (ReplayFast.packedGroup 6 0x8d611d8483118a22a410084ab0d921d743ab85f7046a08fc3a88459291630a222cc78f185a11645e9448389561b243ad87510e1e136c38644598ec222f445f88c91026228c41b874525b2108c221842b16ee295c5df909f28420c8c6b78ba08477080422c823b0eca17dc49f8c2b0f16548c6148bf30ab2157c604899701f213bc45987f088b317dc2fc8c1e8477116425586b90c3a08043b287630bee17e460f823b096a2fcc24185b521ca454c126824504aa2e844fb87f109fa42d436e86d91d222ddc6168c2b14ae0f3c2e093f6890711642fb82010ec61d9425586b90bf2307c11d84b517e61864604855b132e03e43f88511001e127222cc4ab0d7208043b2876109e213e463592c50bb234ec12684ab0dba1aec3b185f92852309c6028a5516ea2ef42f384491a9236041928459173e120c1d444f18a8a15ec3f8423b8b72152a100cc6b040212ac2fb85f5047624fc2788503097e150426095448a07080425585030d7215da281c5f7047624fc1008a4d0a96095427895372a8913c62fb823b127e080425584f1110a151435c8a4c89e308ec27885f7040212ac364875b0bea08d411f8751096a2fcc28186dd0db21ae435a871516ee30b461589f70b824a4c1e78bd321b211ac26f8bfd0ef9140e11d85f7127e293411d85f7040212d45f984bf127e1fc407c89970ab6157c6048c6f185113c62fb823b127e0804255876d0d6e151425f887484770804620857910f908062fc8c27040217e449e85f7183e08ec611885d09e2509c27c8a4d248a220a278c5f90476308c602855d132a03e427885f9047617dc60f85030ce121762fb85f9183e1a4442e84f9180a15642ae8bef132a12dc2b3485d8bee17e460f88d7095508ee10085f9127a17dc60f823b14aa4f3c0f0888318ea21749924c758d1217dc2fc8c1f048e09bc2a590ab132a12dc602855b17dd30ee1f187fa91071ccc30f85030bb5217674891fa847712ac10085f903de08ec42e8c3b1106117261dc5f90bee307c2558d810bce301427c88d78b1a21f2441c1ef0bf20ddc593845b1106301418a85e7017e037465348838bf22c9c5de85f7183e46f485584f9169603f444182cd05c62e546748ac3056a347a42ec5f9095617dc60f868903de30ec100893d0e9e46ec2818747a64a187a100c5f90bee307c2f68c2714aa080411dc44b164d080625585f90bee307c2f68c7514aa17ac6028c270bbe1b243ab823b0ea21d1c46b87d30402265407c885c987717e452a8c270bee307c2fa86dd0d6a54c45ba910b08d6112422c8c3a98eb17e42fb8c1f0bd63014611855d132a03e488a84f098d7164c2554c6587da09d424648d991b220dc23d485d8d121fc42929358909b2f8c4c4855d17e9142e4af855d159513c63f88689283113be34884bf0a951306a9886b90d6a095c2da44b98eca1d8ca9044ab909a130427885f9095613bc25a84b9127a16042bf84990042293428280fd0fe113be2fc8579127a16042bf84990b0e2934441854b0a0a21e2255c84d098213c4277850b095613342fc8df509ce31d46f28d89096a12e425b8cdd127a1ccc2ca803b10fa176428292a0895713342fd85f909ca4a1c6d18de50ade218c41e84ab2206189c8ea8d14909b130427884ef0bf617e4609893b109a217426685790932142425d87331bea31d46f285d51b1237a242ec84d0bf624ec2fc8c130982133427884ef0af2126428484bd09761ccc6fa8c751bca362466e85950bb202a4950484d898213c42fd893b0bf2304c27280350a1315e4a0092970b661dac37b824d216a187c28485dc898313c42fd85f90982304c49d8beb109a2174622931b0bd615e462cc6f70b071ccc2c1861f09fe1752622cc45099e137462c4c459b36134c635485d8bf6130442685f918264a5c27845838b063192426c5fb09822fac49d85f918263114426885d18cb1bcc9974c4589e213bc37b8df509ba31d498d80350bd649d4126925090bb17ec260893b0bf2304c27884c70e66187c006884d093a216e27f9432909b15e427844c189e221342bc84c08ac754dc30f44c189de37d4278856309f217e45f7884d09ba13042c38882898313c42b184f90bf22fbc49e884d09de1304264805510b9130634884c10fe231d407e803523f1158e2b1932510b52136278884d188313e4432c5030ced216e68984c8909b17e44268bef09e2216c2ee824f10bb21743f8485b89e221f42fc884d17de1db43f880f9132a156c42d484d89e215dc42687730eda150496685b4909b15dc25f84f1188a09543f884f910ca2134399486589e2311412a87f109f213bc6fa849d2636004c63a84dd09f22f8c0c889eb10ca437c98d8d6d291a290c4c480bb194632040d28c40988b15dc25f84f10b6a1dac379857b0fe2140c27c861f109b004c24e457b849e150c2ee45778b6616c412a87730a9513c62fb893f0bf6305c2fc8c1f0af613c499594152a3e16ca278c50b0af617dc61685f9183e43945d085fb182e13bc5f984f118561b345bb85770b36213498d80350a3e22145fe87f101f251f25fec5f718562fcc2fc8c1f0ee6454c4fb85c11be92136285857b0bee30b427785f9183e43945d08bf309e230ac3668b770aee166c2fd8c17109a30242f990df0ab6265c49cc26f039d21362bd859b0a3e21322bbc5f7029605c44fb83c30aed) (ReplayFast.packedGroup 6 0x235e19180ed04ae096c124825108de14bc61c8dc71bda235c2c6935b175e0ddc6ed8db31ac6172c28b8b9691af1fe446c87690eee0e0c38d88d691b311c4235885d01020c5a46bc46f08d60fda469cd6303921c7c461429da60e349a116c80b0d5e04ac3ee8793053a08b245fc5ff243d22ce35f834491531ab4096930483cb07942c085d691070c1488e48818b5e132a43ec409068921d63129386846709bc113411580663542087c10f04660452432c9f913de153c4f9485d8492095c0e34851849a1072199c6f507560eb419983f8909b0aec15f87128fc70a4c3f1481b855e0ab430989688ab310c42ac48058f1a30ea3f1c4350e560b343f18239047a100c9598390900714a465747ed85c6028ca2047e3886a0b3439582f9100e201440b882324d20e423ebc3e30f671bc4391477f8efe0a4c469479f86d60fe2359c1b104d248e209ac1350d651e763b994e107551e6e9eb825e8f2f186c33b428f851e2c842158b02851f11042138bb881df03bc72740c1805a0a3c3f180c08ebb13ac4cf475784fa200a3a8d0e5215919c66ba8b9525c5171e37883a886630cc41d245b9a452088a2c1c7ed054113b615c8cf0891f0a4c53344738c5e19420bfc46d08de0dac19e40ef88e64af2022c26904d62532021c18f08de1df48eb83ad07ba105c62640019b9e031c07780451b42053c63881330c4605fc021860109be000447085570aba14bc5ff40458086480c6dd80ef0c0201146e7432d8bfe180460941f18a6a2ac2000c043240636ec07780030ca2226445087950fd20a2c73d800118e2053c6d088510a6a373a0bfc0ef018e19c416282b9058600bc6388d110b8e35a2021c0ef195200b43388042808b14d4591404389da010c31180c6808732a404a832d18e2053c6d0802d01de0a2c258817f1c0a16e4077802d05161f9444b87e70f921f7c43087f7012a123c61f85f50c02160c1b3879f158a4bc40ab86d525da011c02280431b0609840f887d70482208c40d92ab216e352c72991ad229e378c6968573080e129c5dd417f8fce053c6d0848f02fe160c3cf804702a10cb619684eda27236ea196c32d1c0a1894654802d01de19c404a849109da00b4077828b0fbe1e4c2c184b0865b0cb4276c5ff0c0200fc0208d4c865b32a419684ed1b7614646e744ed8a2a2f92196cca909da36ec9008d2d012616346f18493065913b66548491012a0cb6196858302fd0cb601680ef0f361ecc06281091b9d03be0778dcf1be213742678de681df03bc6e7417f8b323362077c0ef0b1a378c249817f195200b41778d2d240219943398dbb0d32031c0a884b1012a188c00182b90ca2160c44c87510f2505fe077858d1bc614bc6f8817f264a31c46c38da10b3e30ba0bfc0ef0b32336401785830bfa11546dd852f0b1a378c249867926fe1a646968099018e054431180030572194401f879681df38140778d2d05da0bbc6c18ca91b9e05fc1a3836706aa0d7466c8d4b1ad2086c09d9425038231c46f884dd025d05fe69685fd08aa36ec04c8dcf1c0a17fc300832d1a22464c6d084ed0062047c02780870a5e05fa276cc711b9e134c02085fd08aa36ec24886250a5e13b435cc2c5018d13b6014828d0f561f7c083879301ba160c10d8cd8865b34b42fe84551b7619742488dcf1c0a16e4312875b0ff214bc0bf8c7100520a343ef87570fb905fe70287670eea180408f84e51b42031c6f8871b0a6a1c149488c0081df38149008dbb0d7213b40778ca9012a19941b3802f0b0616e419688b1018e05fc6f8475b8572031a196d2011b7612444058793065a232c6888751808e00fc6f3432d87f6101c1968d4a81df381427683670b061ae49008dbb092216e4312809f0ea2352c3ad875701dd1d6e04f8367005e18943e187df051a1d743ad88811a211d763128367005e1f7c14687c3013e160c309875b1a220bfc8ea8c7111ba37c23adc02f0b060adc63890f720ad1d4604f8367005e48046dd84910b7218948d684071bc60ba4171865905fe34443ab87dd0f861f7c874828d03de0adc3a847578006031a276c6b919b212c4654809f006e13b23a8d05718e11ae670286250ede094c6c182f306c632a404f92810cca4dec17482f71a221074063800305721ae465b812f1ad21c1c85f8cfc8d730d8c2dc86250b0600bc1468bdb0fca112c3ce4583825a04ac2c14671818e0b0c16282b91ad231c40a882d71c0a16e42e3836725da1c146f845c799b212c46418ca88b731abc35685839a9646b46f145758d5a15d22bdc1e5029115de9a5828a8ab30edc192872b0efe1b342ac88cf0e891566409882128fd12e636c861e89570dec1bb81c889070dc48764201840217ec2fb8c17127617e46098483097212ec39984bd095615e42c984990a831764281c1e9254113be01885c6897308042fd8beb127617e460985f7182e12ac2bc8593097233e498d90df291a0a6490644b98af2126c2c192510dee093493a44838bf6080449d85f9182617dc60b84ab09062fac622858d2636164c62c9296890708042fd893b0bf2304c2fb8c1708b31264284423f84da071a11dc8d90e8908d667b884c840308d4100823b040231ac11a8865249108ee2f591f6846b17dc100823b046a17e460f8763095608fc4fb858d22a508fe2fb83d7158d08d610085f70bf2307c11a84b917e5)) (q (ReplayFast.packedGroup 6 0x1a2c1868255048e093c07183130032004c02f80831bca17c40b593c5044e07240578423075e339c0864de5922e09ec13e8311125a2454345830d01c623dc4688de38f7a20cc6f0c9451bbb1e0ca974ddb9bb609ec7bd827b29ed376e13d82c31ef5373e075951c9b8f186c3394dbf82ee0892492c5850b35244e4898931086a24926ddc2ef1f7936e613d8db59872396a6d9c42b0d451d5e08186950ead36be13d8da31d5a0ae47714da384f609f41778da19eca367e15c8fb49b37537c76e4d99a0a60d547f04d9585de3c426c6c3150ce5360e13f816908a60df26c0c27f1af705c41c14d1183d6344227cc4f9248d1a3e347830c9af31e1ca8e4d6984e6059c8fe8d65a58603240924d5199d21c8437883ee9a9b0f6ca8d469d859a19fc8d4869c985f1dac3b1844d185e10726a5c3390841209e14c80cf2451200608f944e835f1b9c0c087cf102e23040d793e30e1e052c957450f8d2a143a398c1d90e62100c17a8801104d352620e84190cd64f0a6a1cbf9148617945f94d418c5e188c15c86529a6f1bb431f4d2d848e093c9304d29806a021a693c45f0831347e68f84d709ba416a68fce8b099e3a0268acedd207e07e479d4d1184fe09f439d842099ef040c67b4cff82060fb467bc0f9062d339e3de8ce699d31e2c38d4ce7906611d2671c6f10b91207e40f87e099bb1e343c5831c99b31bc41d54cd7889e1fea668c6e7077a1c3a667c269293d332e94d90d51add330e78783551e2d32fe2278c40995f0bbc7684ca988fe3d12653c3cb07ae2df2651c47f1c7932863c7951a993b114492a4c9581d6477a648c26d0446320e12681c899031e0ca8e4c7582e20f9c1be4365805a0d92638c6f10e3d31ae7d582ef1dad31a63c1847698cb02e49154c5984a61df2626c37b08bd311637883a69883077c20c4c3f86c60d847ad4c3da1d61752428c32f074e0e943b5885086a31dac3b0871e853b0d4414e4c3b87360aca61cc2c5298530be121848c9853384470a4c01832216ca5fec24d048a089a5f2c6890a892efe1368169044d2ee679c8f410b963cf25d0c27108a6089a5cbc3e5246106d60da8386971b07dc50b4b8584da4a325a7d01f06b2410a5a3cb690b82274a59cd38108224512590c1bd04492c0e54d8559156d2bf631c86ef0b112bce3448cfe95e3197c330877c95ab51149ff4a8d879e2a12515c6fb282128967ad83551e41288e1ae8359209d10962a48424932715742a78992933f128c4b5c14721c925a6377906292cb1dcc3b287228a0f03f428347d78f1a1f5a4a3c26d151a0722470c47101f602a412f48dd8dde1bec1fa48d985ce0b8c46bc66b0839234e3cc847290eb18e437784ca9083086ca1247d58a524c4a062c09501891f1e2a88bce8ed3154455f4751968e25aa283c5070fe11d062df818321fe4f8239fc68928ad1c0607c883e8dab1bbc2da466d897254922e9c18f2769173e2e785d312ae01ac4a345d380d2019c4d145cf94d6259403289c289471bec9f8448f896a159a230c73908410c962188325221e4acc92944298c5e128a212c751232502ce15c80b287fb02ac33682e686e73a3c42043658d5a4bb21a8c35506c60d9c78d429d853a0d4c1b08fe4853b3d141a78f2485131bc4a9342638bca1f5212dc78d18c9074e17180fd1c0d03be16293d0812f11ac0778d79012e11b422b40ef8492094421180ef199e074c131825b03f6164c6f642638b26089a12dc25b012e11b42358a23144a109c9ae425b81de0d84667422da5fe1094a318a2c83a703bc6678df906ca00bc31281d30b9e1f9c3e4809708da11ac9888d2705da08b43a18ded0b0e376c8748443086e2d5a116c09715dd074e0778ccf0846025c236824904a211ac9808ca081df1654236809708de49746a085991bf20d44211824904a211ac6f6874316ba2d941fe84291a4e28ac9888228812f03b412b825b049209441a380ef1a824c7c6ed80971bda074c6bc8263199e0dac1b98d631bf20ad42e9862511721fa4116828884c703bc6a0931f1bb6025c6f681d31af207ec096834701da095c12d824904a200bc0ab87c70f921f9445b85d31bf231cc6b182b5045a098a0e9c0ef1a824c7c04b837106de166a04bc0ef1a82095c12d876904920944237877708d6164c04b8d7906de0da446940978b261b5414e842301de350498f8ddb1bf21ab41a38c3d01da11b4230847108d6165498887f9199e349c266812d070e1894017848f111a0bb41d787410e7e1f9c3f287e1012e4bb48a587c9112e1e6431782b90e024f8c0ab93650ca2205c22181d316711b562c98df901de350498f8ddb19421654667802b1f1a1f1c3f28874891f189401786d5169e173a14ec29d08da11bc235848f170210d4579448f88da11bc215844115e10a76236846f08d62e345c2842715f903be14e80ef1af208b4076846d08de11c41fe8ad5091e2bc2116c2ed053903be124825104ae096c11683751ac60dec6fc8625068e03bc9838d2701da0bbc650821b0ff24d7c2668107023e397463440ef8eee1da438f846f08d605c4077422d845a12446d988ab8a424d62116c8d719424c1c69382ef0126333c095802f068e03b41438c69006a23641bb8df9115618943ef8793045a011c32e8d991b661394290849c91b30c8c12b825b04920944237846b1ac607241c186df01dd) (q (ReplayFast.packedGroup 6 0x23c43ab82f708f623f423f83190fc6007400983ff0eae23f400c88e507ba24843ab82f708f623f423f831911ca23c43f1837706ea00640cf828321f609fc13d827d12220bbc7b08f05094a3dd2488c27f04f63a6c75484a51d7523f6478827b18b2047c71d48f1803a004c47280190eae0bdc18b8d8301ae11ec23f8c5891cb1d5c17b847b11ca11fc18c83170fc6117a472c01908f61d5c17b827f003a09ec8c388e5062e38ec62c9057089e23c4140891891e31d5c13d827d05260a0447e8f7305863d8a472c47b1b8e1f8c18a845e803f1d5c17b827f04f6185c13e8dd68033004c00c88e505de24444788de5122a36e4044875705ee11ec23f831706321f8c1bb83750c3a007c22d8d110b0a166c48fc4950be524563ab82f708f611fc18b83190fc6007400983fe91e3006413d8013123e1d5c17b847b08fe23c418b48e58032004c6f78083023e239462c88f18eae0bdc23d847f1bd20c6448a83f891cb004c00c8def0106248c6f7811f0eae0bdc23d827b04fa37c462c847f06ea0c643f188e51d4e3c140fc88f691cb1d5c13e829305723f2c78a8ec511ca07e44784df184f609f47e682b91ee137be13d827d1bdb52ac71c4de9a2de11ea0d9c2690365244623d827f04f6128c4888de51bcf11fc1f74de584f60064009891e922309ec00c80131222247e71d891f010524861498920922309ec13f84a30eae0bdc23d837708fe244418c4dd7874a4d8c126876b084136ce040931a9223380c1fb47e38032004c48887e31b660222492c4a307ed2456488811f062a249448a89110fc6247c3c5826f08f6375c112837507de1bc42cc871a9baf17c43cb4925922a244448f847b0c3a007c30d820503be08340f0873d062a375c1bb8e031249247e08f8c5892271bbc2e447e39222047c3f18915050231641f5891c8fc724440408915122609fc13d83150fc6461c08f8de5123d316613d827d18b2378e1618de29bcb09ec08f827d18b253e426d8de3856a3ae41778f7298b309ec13e894505de3d8c15c8fa8928b3aac15c8ed4923f1d5c13d827d1546247c14994c08fc71e5c23d8315122206ec48b845107ba0ebc30e861b01a64f140f087e30e7a24a635386a912351f8e48a86e312521d5c4a287e31241246e1288c58922f09fc13d83f11236375a488c911122e3786a4690dc922f245c6d9c4950f2d245e489847b084609fc00c827b0c2e36cc71d891707ee128c26492a71cfe24d26d9c26f08f6108c13d878b1c76245c48882990f2e14ac112859906ea1c6c3b58dd69ae31e0c6d94c69888231a2260c5ff098133e63118d70990b33e46424ddb81d647326ebcdf308f5360e1f38d829a97078c6a548818c72220243ec14310f9374e311954286630634aa0419383260cc26e6c52122293726298922c8d1b17aca1345078d1a141a0bfc13b02fd331e1008cc698c308046304dc38402374a6d7c2011b99340e1008d029abb08046ae4d258402349264cc201193136ae1008daa9b4708046e14d9f8402375a6c8c2011b2131161008dc898830bdc3ab9190818700ac06149418bd647ea2a6c54d212924fe162941692771364979493187aa47ba496c46721ad24ae16294ce924f1e1c8f0491b8ed60eb2489c91508f6108c13d8ddb1c860c541d7811f188a1e5c4a2892d18d220d44898857092a09ec3ab893529de13548f4893b0a421c02489c27d05de3f0a488c0d30f2d23f63ab891b059a244247cc0f90fe123d613f827b0302060c47e84a3120523ce1aa86af25d923a617b831c88f71d5c17b8941062e23e448a89410eae24b449482cd1b8e23a4498892b12261e5c47c88f3122a1d5c3c1847b105a448c41082fb235e249c90488f4926323cc48a875704fa24c41668797127e034c75e8da3120d24fe3ab89411bc124c647c8928925723e449488f3122a1d5c13e82cd1f66248e29587969227244c47b48f991f223a413f827d0832106c39381df1a2223cc3c1847b105e228c47b87491227179449f48f9928224b2479c8e9122a250413f827d0882112c4898c4111e523a648a894104fe09f449888e9084e10fc4958c4111f123a648a875704fa243c4748293124636bc49582cd1b3d23a64878de311d2245413d827d1eca0bbc756811f1c79378e3ab894105ee4ac2143c029050d378617b83169b1b07842f691c2988b09ec673447b84fe09ec23d847704d20ebc4838c4511d9250630d8d8d128136be13f827b04fa106c20c876b27c932fe122848c994709c49124941928a250448a827f04fa112c21a8929197e23da4a0c915120e00740098ca312821e3c6f080d71b5d37863ab827f04f609f465f8929059a3d9414982811242353448e4ca38eae0bdc8784c458772461c4904937a9f253f248bc27b194638ea472c27f04f6128c47283dd07be529a472c27f04f6128c8c38c45294d1d5e48389170eae371c188893711ca24ec48a892d04d6378c13d94a92195339ea798eb291cb245c6e3831311c924de48b8dc70626239448b8dc7062224544968de1122e1d5c6e3827b0d1609f4188830d01c624ec2a8893719ce24b41358915106a1efc6f288ed00ca52f40864de5922e1d5c6e383131276154449b8ce7122a00740098de501ae23dc05c8db89bcb245c3ab8dc704f61a2c13e830d04aa24ec2a8893721ba339e6e3891704f609f4188892d04d6) (ReplayFast.packedGroup 6 0x31b2496c03d092a1fe465848b7844a357c06384d11259009e01380c7111e16640e2805f000e096412581cd271227ea0e2c0070ece1dd43914027800e1d9c3ba8c430e46052c6bb8e05235a092c12c805f000e071401380c704ba17fc12992a71a8a358c095834b02aa1f2445b858d1bfa1abc85d4e058496096402f8007038a00f43b385ff0eea125439192a71bbd35de125825900be001c0a581c5018e15a40618151057e35dc89c8007007a1d9c2ff8775092a1c8c9538f709aef001c12c824b029607142fe89b2853720ec430829a9a032dcc0938bf106e20d02666cb7302a604b46bb41a38b3e30dc68092ee82670ed45c4412f84ba096412582530345001e0038291025e04cc0634c51806605ea5edc00d056504be01e8495025d28365ed8d8b069e354a097cccd000e1d9c2ff8775141a052c7138f8d018e1c6c7028b691d7a04bc62882c529fd3af60a580071f1a04bc78c4c5198fe0d546284a0d999a001c14885df02a2166c75e8569141a2da275ecf0f018d3336003827b007a310c24d80c71d7a33340278d291bde24b4787c4d109aa372a666c03d0bbe092c1298e0519993af66218007018e05dc713892d1c0b135426c8c6c9a6b184c8ea4007800e031a631d139266d001e62180070ad6136c26a84e118c64eec6c9456b9b96137c268856a800f001c621814b007a177c1258253199b24b42978224991344e47b84007998a001a2b5c56b18d9310e24a803c986f167c8814bdb86aa0d8c69a4bb790a60c32509c1c1011528362fe85ff197244b475e8ccc941714d42678bea925b17f46a140079a2e001c394c03d092a1fe2003c0c70c46031c2ef85ff0496094c30082b9000e32c425881f902960894496872918fe053c6d48a0b09422832496c03d092a281a394c4df1bb1001e06382b9007a12541d787670bfe1dd40038129111e1c6c65292a70e0a07045fb84e1188504a60a58367005e0a343f28897018646b46448ced1949030e2ef859a800f031c15c8003007a14542ef85ff0496094c25881f9005a052c1b3822517b60a34003812b02521f7c3f3880d0f921ed486082a302a6030c0748267125a29522facd3f1b9516863228649142515ae9dd8d9c8347358c63681a319a514ee148856a8a7300bca44450d84d2381201ec03d1eea2dbc7da84230a1a46b42b485fd181218045ff8b1d0bfe301433c8259049617d47878c0f02ee114c228872917962edc3c181d9186e14ec4f792df181a1b942d08f7307ba2e646348189106220d4416886f10564b5c2d385390ba13dce12c824b0391168612c8775075e0ef42d0453b88c617f460487290c022ffc2ff8c0504b217d43ba81831ee609a429d88bb075e0eec2d0c3a9173114ee418883510de20ac12085a10a76174261bd1ad04ba09642ff824b04a61dd436f8377181a0ea42558c372932358a7dac5df0496094c8b08f0e8a1b00f47ba8b6f0bfa30242ef82590496094c3ba86011e1e05dc5d08227044a2f2c286859b06e21b7c1bb8c0d07522e641de93ab1ac13eae9bf84209f1b0a440a84f75807a3dd455d4f199e3237f27bac03d05022c727b9c19f0bfe1dd46748d0a9ee336dc2e58dde9ecb05dc5d04f63823e3d860189347010d3c8600a80869e330d546a24f0f807a17f46078c090bca293a75ec3671bd532e66c78ce506aa32e26c7c36706a6354a33ac6190ce935de0fd8d76807b00f433c4c9b8bfe17f464d4d8789ce1fe264dc5cb2745219612c824b0c02052c0d281c710c9325e01f8041026500f601e867698bf38e45bf403d98be145c28d8c9b0ff2133401c86130c3217fc2fe803d2692036c2c280151b8a44dc6c98ebd1b9500f606380030d32041c189811f18c60b1431180290ca2227c3d6806d007a00fc88e8d1698bf198c30986190bfa36b428e8c970ff2031c7878d8f0266361c62f82bf159e17845634f0f9b5a127c7878f15823e139a366cacf0d9a2b32787c5ff0bfa39bc9a485851b62167c6db4f05801a4d1a75ec5ff0bfa172c2cf8c1e9d5b052c2cd4d8581da0ae46c24cbfa98a3d941778eac89070ddc2414c2f87b630bca1e83a90ec232fa75dc6a926693a9e0078015014e020c0e194ec9d3700c491d4e8f8db6187a740c315118528ae5158e7f972a35d272dc0fd020249e2420c13b1081394e1a2834106d21ff249ec93d032a16ca727d10710ed38fe5b785e116ed38e651485e516ed388676b83551d8d38461b38f189c0f09fc13e83491f4138160c193a89bf309b48e1816b190507562f281d491d31a644744df58c36241a47dc61b11f5379685881c68bdf17bc0f08de499f7016467d4df38172477a6f8d23d044937be13780d30be237a691482249bcb09bc8a04dd787361bf26dcc7850d41360e1ee923090ff09b412682230b9b032406790b083ab07542e6887f279135a65ca85492a7134462ab895e98b3027c94093b726f924f62d88d750de60d0249ac62d09b6193444f887b0b8508ce0f082329247148c88d850d0e6e028401c8da501b644a4119c5ed0466163c69d4843908612ba490c61b11fd246604e943e8caf056c6b4465581960492301c6570c06195231ac6352a2124569878281122338845be48fd8a4a2d9a479c02f11e523c62df81b28c37004c30bc61d0c36185ca0748e5926a250c2dd893c87ff0ae4799401984fe09ec1ee91868027)))) (q (q (ReplayFast.packedGroup 6 0x4590479b80022bc23bec00117091dd600089468edf00043cd476980021fb23b3c0011165010e00080428ebf00044f3475b8002312a394c00128891c7e00095328e070004a9846bf8002512235cc001234d182e000953c837b00040de46018002313a2ffc001196917f600086be8beb0004942456b80024a320a0c001028114ee000923c8a5b000490d44eb800244c2258c00122e912a600088e287170004886432d80024322195c001214d097e000877c84b3000412f41a384da34240e44155800254cc8f9414f80664e32094d52b0e3d031e0008cfb098d009e30484f2800f167c5fd40038ed2257a000c003000e00043b385ff0eea17f43008129029e23f42958587018e1c6c0138dd91b2636b46e58dc50e0a167c6038c2109d63052013c76702521dd4003800100061c6c2958035093a017c2ff85fd034609640408d0b004e0cb460f815509d6318a0aac007000214ac0d185ff0ece04a43ba80030e3600d424e82590102342c013832d0a9e031c31186010bfa23f429a89350e0a3702013c007000214ac0d185ff0ece04a43ba80030e3600d424e82590102342c01385870c0217f447e814f02aa146464f859f192509660d1876702521dd400380010e36031c29586011cde0964129c70504974a44606402783461d9c0948775000e0004001871b018e00d42ca852b004e1dbc2ff824b04a6180408f8e6f1b9247449a4841f268a09643828b7d25220e146858d830689096600380010006161c0a7812904b236a20d1c1a3000e000400180350b0e377c0948dfd0a5616544478027005e047c9af8dc923a207bc6be8d2b21d2438444641a3800e0004001814f1b3a18042fe88fd1b6e14d42958ca503462ffa143cc230aa6304a12cc59f1bd50556001805f266e167c6d840c3a62a337a060c1f705e60302001c027000e00042ff8601018631b40aa800304b2041c2c98dfd0c4a3974686919309cd09666e5815518da001c0008259194a0a1c8a38db6850f04241438027000e0004300852b0b26263c6fe85350c4a397472642599b9631b40038001007214b490185931cde1d7c6db85951bfa377c66986ad025a18942488029004e001c12c8000850f00a401380070002145473785930ebe37f46ef862509261ab40d18ca50072480c6db859519a604b412ccdc923a235f4695865d0132223417687df050e1f743c984a91c99068e00380010bfa180428c88fd1b6d000e6368155018e009c3008003192e0b143d386230f561f8408387990ca21a642fa4155899a15ac06340c38186068c36482590c4a009c00380010b2a161c6238c67005e1ab409681550ae6167c38180c700061c1429d8cfc82ab04b43568027000e00042fe886b10c21f2c458815521d21b4c0f7891f1c590966003800104b21d9c2ff824b0eea13342ca81c70e364a9a0d1c0070002164c63f40c38186068c2ff82590496071c35c94ea85af1b2438d42bd8be219e212ec59f0b85068e3b3877502521c6a037c02919f900f601482b7258d009e0d180c3057a00a4013803d02521d9c2ff8775018e1c6c44780030c460b142708c97254e069403787af092a228412e931910c90af60948c7f06ce311a12ec25d1991009e0d182590496009c0e3403d857a334c013c03d000e000410f9331004d068e00380010b2a223c15e8129007a009c1a387670bfe1dd4300871b034611fc1fc94ff010212544af825d0ed22aea12ec12904b90af609483671bf909761b38dd883471d9c09487750e36363c01e8027068e1d6c3058d16807b04a401e8d8b06c2030c672403d86c600f20a8c029007e0adc037403d86ce030c65e4027807a009c6b9815106c6355a0a8c03d004e35cc003800106ce32ec258821f02a23232013c03d004e34cc1a39398804f0d3c013814b0646001c0008593197104be26a81a2804f0c8c013812f111d0716006924c825f001c0008597007a04bc1aa8d7282a3001c3e28000825f001c9c58000804f28340138cbc8253001c2c980008187001c2ca8000807b00f41ad888e807b0ebc0138349000e00040a5834709620d741ac8cb11aa6362c7438840804f001c2cb8000800f030c2cc8007018e4e240e28027033e031c01e85ff092a4a9c2b58bf68187009c0cf80c7000e00f44478129034e054406191ad1bfa04bc24a8d4509360d7c09586af1c1222c4405832b0716382c16b4151800e009c4478129034e1dd412c815105220eac06382bd000600f42fe862314821f843cc84950b1a15ac644865307862e42094c03d092a009c0cf800704ba09643b385ff0496094c3ba87230e51009e003803d04ba09643b385ff0496094c3ba8129004e052c24a872303921ca69538d62804f33140134129804e3314003877504b2009c0a882910756031c15c862314820d6c97887e7024e1f245f38bf1199a1aec6804027800e00f42ef824b04a61254013814f188604a46ac8729116d04a6621888f007a1254063862305860d6c6e987e70f92054c0fc892d0ff204a2621c03d092a009c0a78775000e1d9c38e80c70bfe4e246218b7d02e24a9c2b589ec98871dd400387670e3a163c0a584b1018e4e24621835d1259310e003803d04ba096412582531ab232346b08d630a46326c6ad40278eea001c3b3871d004e031c62a8c7f06ba1c1c5be8c4302e245f2621c0070ece17fc3ba8723254e) (q (ReplayFast.packedGroup 6 0x26ac1e489b6a4bb344c1564bcd9c76315c25882ae845b49541164bab84e648048c54a35884e110451a428f851e2eac21a8bcca4ab10fc225843317612ea692a8bc9086a2ea292ac441084e2ed2928c7030bfa0e12926c439088a111c51e52498cc219da923c35b06ba3d521d4d0bf0751491685f91e2a4830f7422b50cd84aa091c0e44e0d9c1a433291ec16b02e2117a91dc0a7257148e61ba920aa46b1ccc2ee85a904bd478622f91e108b548c605382e8a45753ac913c57d0b6548961d6876b2271487e54f872b159d486e01b81caa42747ec22f520d8f0a1c4a904c0d1019652ea901d0e9084148060b6942e923300dc48c51fb865e116a8fcc0f3251147de1b48375029125ae4b590eca1b311b412f838b21b147ce3bb82570b6d47be0b280209be342c46f84fad9f5a1da28f4d27f1f5e4c1c0798258a3cf54ac38d51e186d21082774c4d11dd1473633b937f0cc602b28d7c0d301921e5c893500d9e5a405c767900d0056406a8a0c66b228146b609f8cc8a3531cec9cb51a78f361cf28c8d27f0cca4ff4446517d80624c2c4475175a21e182a06fc72901bd458638186e0a2b31a1484b4fcd802a3f328a7c25922970e7412f51478002132a8a0c40f05c944e6210845aa26f13f43f8455997662e4c2ac8b6898c7318c2a18258a26717bc39e491f8f1a247a898cad5055944a61378224a2371dac20583aca22b42fc12f510f8ed6102c1d44a8987be3a3c38e4a09935e28240a68a88a21b11c412f86fb21a5442e1d583ad06d20fe27c0c2f70eae08240678f80a2074fbc4b28e8f07dd43fe34582f70eae11c43c5952b04bd43ee1ee91e2a1ef12c415950f384be12c485f82b2a1e30e6c12f493da20e24f2875c149004104ce5b1813313c543a633090d98e6a187a45fc8bf0dee187a86bc4bb0c7d4356a348e1a8ab315645fb50d388e218d48954e0da2b238340d38e1aa19b456470950c99da21c1476a44c78c6a131a85fc6f90dea187a85dc2f70eae11c416d840d216209620fac1f5129942de39985030bb5144e01c8512a14f18641a2509f842213aa84bc4b927dd425612c88bf0339418e38b871904bd1eae13687aaa0b7138426a8e16a0af1bf412f50378cca187a803c4950cf13f3600d819c9a67045469945f58bea08441028dc49f6b17f48544faf881a029c9684fad881a09627c6cd4504b13e0623890b11829318e02c8c629eeb1e6c3394ea79d4e3dd482a870920993dd6383870b209d3dce13682229ee33dcc76e4ed99db239e47b88e729db33b6481a84d320813b667b88ed89ee740fc81b8f3b005640ea7b8c4d109be39c278cd0051cca137c7ff4f0f817228da76cc4d9205d3af69f48ece9d7705849614ea7a00e4014382900092f325e421a89829d371e6c33b4e87813e35241714e6f813a035a726c6fd0f3530ee31d8c3a9c5b3ebc28c8fac9c4f0a4407685fd07421e6c30f4e0990be464a702c09d281937f637d819b0e524ab25dccbb9181137c60f182589bd7093c12382269b6f37ac6db8a369bd7110421f8a489bbf13648b44dd9a26610fc2208a149b971a6499c4c03980615926e2c19d04b137068038dbf86ce3c9a6dec6dd070d334e6699042859f00e41674db788962f226d8c1c303761ca26d6c1bb04b136a601f862f2679367676d8ed90a6a3b726c9c72901b5363ea9585c89b1748a412c4d7d827600826bbc1210232096242ac04b10a935ce26a84d129d1358e0698d5a9ac309bc0ef822494173cbc7948a0b1e55357e12782550291356e36f845e866b11b419a87290041356685890f295c316342d943bda4f62b7457083bd16f934ae6958966968f2d1c5be4d57a4b232226a9c7330ba932c6658931c9a8b04fc0ce4d33a63a0e0a695d39516291dc63b885da98f318940178c7896c33cb42cc901e93a32d844e883bb16a5345e85a85b2818b00b40624d0d8d5a4b925bacb7516f9340625c812899f702a405281bc99cb41f41aa8fea99a70d9c79d4ccd86ce413a664c5fd0681331622b8dbf08b530ce2a98c32997b154c5294cbb96d22dc42a98b7a96174cb435c47c3961611f214dcc1d0aaa26720abc7330bb500ae09681f900560a6c3e1815699731854027804d002e0fbc23792b70c1613ac20b8342996b06f42cd4cb18e9e44b25bacb690b762dd2652c1550b35327e96180210b0a032c28185010159326e0b58dee944b28941b383531fe9325e64b835b06923c7a64bcf2d06a63f4a649c5010bad3236a6c94d699131ba458a4c7f83ce31b60f1802098cf257c2aa8abe98c716bc91a45118152144262ac5ff2875313e0b3815b18974b0c0924c4784de071c43f82212919310e237818f04b130be6de841a984309bc2b54c1584e603dc12c4bfb8ace541a5f8cacb1566154c4af8567157d2f9e1ee946c97230cbc2268c2e90b715e442d4b8583220722590cc4106192bc617f83fc95ab015c0298258941b16342c78f8093cf048c12c499f8a9e2c8a4c7c0330fb9251e34487f10a924ff2496c0a704b1247e37893ec8e23191c1eb871091fb09941e393be91c709c40ef844f0445238637d819b02b2267c01092c303ce096245bc7730c7223e42634001800233ea459c0012475223e0008e9a8c6b000431a488d80023a9a432c0011be121060008eba8fdb0004a9a47dd8002489a3e5c00111c11f160008ad48f57) (ReplayFast.packedGroup 6 0x282c000475f8ebe2d0c6b38bdc86772b1c2f18a0e8443444ca7f401f89820884490801f062a0fe41ba866f08de14bc29586a7291a0a6418986a9002642fc475825f2216185431e85ef092a416419d45ef89ce512a19dc4230e4e0cec228873b15910cee899845a803f19bc2378315003e42fc4d9833b07522104205914508b6115c1b785ee803f09ec13f801f074a116c069948c8677187c4d9833b075126cea48948c8677502c19d845693632a944d78269153926a654e8269136626c478e89a8953b4814358872b153934ce88e800d14162b52490c221098234cc1898921198b2e5427349218cee198c380937f08de492442086fb0df20c5427384cb198a0e5c4904d33a492088423784c10ff21274006800f0626210493f86f90df6447495384c915824164559492188de00340cb8920998b4c943cb8313172a4b8c5698cc5099603e43808d3304de24e406480cf265d34ce22f845b065e46a41d2845529193316237800d032e282c1d285ff24252b4e89a927f002a132a564cbc51a863f1a560cb8f120128f6992846f1c764474006801500ae282c93f85ff08be116c88792f29243282c2ff92248443088424a8221098214bca468521062a0fdc35483130a2a3a0434c8107147a38ec5e68b950ed645042db92a728ba248251ec3f7295a51745594221862a088243bc5e7141d088626083f7264a0c4c1578e3b0d521a9c7408699020e28f426686770cc61c0411080ed25fa314c6b5803f068e511a110d24904be088443b80391416245e94d84e690ef19dc331924926fe108c08382990bb621dc98483710842116c1378cc490ef0fdc48b89e484434c949a2924904be1bf433b866326fe1e5c2118ac10442116c2f9858710ed2b06083829907ee279427392350b26245e63589170e0a2aec5608ac915561d7456947db8fb600043b74aa38822116a51ecab3295a1304a2e4a0ba5c20a6248bc4cd09ce39a48139025215a18840148da91ef91f6e48c829889830c54091811b098201ec3ed818f18864acc13d827f0032245c8c347db802628f418984c100ea0ab4040807b0236047c09186a90d4e0c5495985210a5648f43809129198a117c236874f068e096485c81550376346c6468aa3156640347bf89450fb6282a646cbe1191a403481284d120113236a7c94c697c3392c646900d099e136c80544fd89fa1c0251ecdb309811d7e5578a3d1685158e3af856289831aa418984c125ba475425892490a422f824f2cfa905de3b524e6cca7139a0f141e689e4939b27345be4be186260c5426092dd0246046c35491d50962013c156827b0d4e047c9248fc9006a4cba490cfa7201e40242b290188983248429084c0971f0ae47b782ef1d6d24067e582ef1dfd23ae85f928521b20fe422d837522511306490866f0236047c09186a90d4e0c54189805f08463f2401a84c111d642fc5c744c19206248428a84c1120253c2481c03517c11306740831507ee248418986a70d52048c08f811b1f9249fc28a8699020e130469984cd1096240a699c3150d4e1aa449083130246047c08d8fc907ee1304740927f0a2a041c69992a7201235cc8124caf995e3e9a913c6a90d4e435c63786f321b134ce740831507ee0c4c35386a90246047c08d89211f9249fc34c810709824a9c481d00f20123e9c48190188983425400690d718de1bcc86c85b1098234cc22b50d78dee18fa84ad0b5280654dc3798c6e9f9319bc0078015003600749909307247645048f4825f217e42547e686f718dd24869ac83152636048c03e84e5002601dc08d811f0d524c949bf867726421864997802112161bf43cd82572a2e48ac04b490b832a489a009c013120d240e9638ed091eb1bdc86b48f19f920bbc77e48eb84fe2484009932d094623ac47a890b11e2240a997c46f004242cc9958258a65b248400988eb07aa242a7cec2b51f3927361eb83d313994cae91481e308b54c86056922903ce116a98cc2b915654c569598c428fc71f8c4834baba3c22eaa989c46d04b144e610d913908bd4c4602c819109954c161bb8de6a603188c72e52bda91a0fdc1f88273038e4af409252ff88b6117c979c32f08414bbe14c8125018e184c8cb52e585ce029c85c9352a55f4abc77b51698c4645a296bc24d07324b5a96fcdb703be2ea28b4c02922d14b6685990b107ed36a615f8da8a5af0fdc1399130a59b0dc492b52c78a32159295ec15d00764b0a89cc36f22714ae613e8075037609643b480a718d94ace03a92c1256331fc22d52af9d72300c77752ad954602044615169858a45a270bc4d11c2d3ba67748eeb099e3bfa774c4db1dd1486e90d9316a5573d9c29a8f689097125468545658a6a15944258d0ea54309cc86e80de9203004c24a8900a52703449494c03a72214d4601529b824235dc0008880a527032c858949107ed2f1e1eb83d1178d42f632e90bca51b117c22d8369235142f604c8535217a4e4292ac4eb04b206ec3ec4b8fa166442a51ec293171d28d68588021065a0722516d255146a28b421a8a3c94571bec515838b02b14a16237861f217e17f49b1527ba9b6278a8a5c27d229e0fe48a5832f21b21dac85f841d05c231b27e3d4a3240a2fe277dcefb05de3f1a8a7d14b08de4504206914ea4d3128ca9c8d74a4c34a9ca2595390945452e23782e50ed219ac8a549a5934a))) (q (ReplayFast.packedGroup 6 0xfe400f811f06264c948ea92e30cee199449a8915922a53aa094c01f0d5204a2483c1e903ce1cf21d6c46f2166008412c81430759007e98d937f024601f4009811b120e001c08f8929003e1f74740831507de24d44f293450dc231ac3828b7d249a36fa494c07d00ee133418992db000e0c5400983ef120e046c08f812308f6041c2e487211b1e45543bb86eb0dda551433287dd0e0221d42c9858d1aa624a4867913b083d24a634c8a2d12522ee45ee8a08926b3ec417982ed1d8121464288edd1db6145c770485185de38b200fd307062a3a041fb8c8b1aaa0bc468e4013a636001c23d86a9264a0c5408f8907171e007c00988510236048c19680330626475403b802126b24dfc05681e7145a3ec449a867106d6128a544c2b929cd007e98d890710a2046c0918007062a047c5c7832d00660c4c353847b00ee008454483f7003e2a762cc837e803f4d141a281e7003e123c54e937f01592a761fe87fd16cd2a2642880330236048c0038315023e241c5c7832d08f601dc01084cd06264c948ea8699020e1b7c701876f015207a40f380a70e02132c4948bdd157524a665f8a2d237224a45678aa906762a72428d31b000e0c5408f8907171e0c4c99291d5268a046c09186a908f601dc03e8a8900262eac5f3885125c6481c5168fb1126b24d465f4be7a64a4d145c78bab08f61aa400991d50d4e2f9c251914b0cee32fc8678a2d1f6224d668594eb125324d415c89291dc52f7649a8bdd197d2f9e3548395072e0cbc12c879b1082140c39e4bab88f65512544c07d00ee001c18a811f120e2e3c9a2932502361aa423d8a8907ee0e1caa286770cca1e6c37e89030b1a242c2d9949300412a2603e8077000e0c5408f8907171e4c9408d812308f62a249ac8abc971f11b49838a2d1583323c1778d20957b1aa435390b70dbe166c7018154951311ec2f987790dbe33d42818e031f1a0e12483d31b023e048c003847b00ee01f46cb85950b711f8e0bb85b8825311bc3788e9a80330e1494a834480271bc43cd8a88800f0c5400c8013000e04a41f587e31ab63602094c7e308bd001e00980070cde00640948d8e8f2f4824a46918a82530fac22f845701a6077c9e2401380261e5c094827b1c76241a094c0130f2e001c33780190f1604a42b28d5a936339ac162902880271e5c00c8013000d1596069826f2242523414c81250bfe47e2009c66f0aca0ddc22f84571ac609bc0ef85f1024a3a4492f8013258526a622f845701a609bc0ef846d09d64a223cbc0070cde00643c586a7120600d424a94f11c1654ac8f3863f097115963c5801323cd001e00c8565000e0c4c940811f0f2e45348aa913903951e5e00c8797000e15941f592fd08be08242e68d7689834d8426045658aca001c00c87f90072492433b8a0b0cc6139c38088430eee33d42e44843a53621023afc86f23c9159608f8007800e09cc3cb8565291a049407a827322ce071c32b93308acb00640039345264a1e5c03d92b3009301ec139878b023601246c787232a8a19943bb948104b101261f581bb25fa0962003c0190f16001c35392490c164dfc9a2912104be01242b2849d00221de432cc3411ba9159699284e70dde1044390826f1ab5012600c878b2492001c353912104be1bbc14c86770cc61c04305932526fe0c4c15786590dfe108c1d791e120c6379c137845106d20dd4208912909ce177c2c3849d26e601242b28843155101262738e4315825194a1c826908ea20b4891875f1dd213740248d228ebf2eac3af49018f363a3a319c9b515520eec54a4411853244840e79146800f4d143cb80190f16041c18986a70246046c98d807700fa240c9bf92490cee380430586590cc64c84010890b000e1c8c3bc877700ba3752003c79726420084485932b0f161a9c30584cd264a475402f93450dfe108c1d7841119ea379c8f0906300ba050412c84511bd217b40be85df000e24043198b8f157518ce5608aa9036626a44dc40078d32001c55486331795001e34c8bab0aca001c49a456593622af2003cbdd000e0bbc75785651d61001e7b392ab000e3db25eec2b917ba0bbc9578eea97bb3ef46018fb897571a6442186338c6624d649a82b91ed60bbc75949359f860bbc77b484393522b3a319c2850c66210c7578eb91d6a167c49a48438a320bbc7b4463385720a1477d849312523c0c7758ec90d5e011c31988430a6a3bba494c5191b751306924906288230dd422b8de721d2182a02ec87d1f19007e2758dc480330c545d5866f003e01745ee80d308be034400c90be81a3117c22d832f21f501765d58495175619bc00f84c117ba14a406980cb01a21c0422d846d17ce35ac12784111252078c18986a70d52004c45f80210d7e017431d82ae9ad7034c22d846d1aed2f9e00990b097bb007c13984c1291a48f40e34bab862a007c2608d6b1756063c237932504e61dac1898d33223649048eb4bab803e35ac3cb827309822eac5f3820917b92f9e260801f0f2e35ac5d5818f08de35da5d5c18f08de09cc14c81250626210407980f523d22eac32b917317ce0e5c6ea4bab9756117a6b5d2490982007c3cb9325268a35ac7b7846d04ae437422d4f6f9e3a2d0a6b5d48d1ad53c760c886fd108135ae95e916697bb117c48c90c6968700e49504ac984e62a96a4681c692430bbc7e048eb801a) (q (ReplayFast.packedGroup 6 0xddc4d44abd8fb24c6a518d32523a9231e02893250991207656c8b230d062072413ce7f09451f6624a88c7264a19dc33187010fb209cc4138a2d89ce4c440e3482782d64cc23ecc6770cc61c049bf9249264a1aa435388c70fb20c541fb846f04be1bec273882709952786003930e918f1f640038617062a0c4c091811f0236020403b807d07ee1a9c354932f229e22ac990481d965e2c3456c8a73164e2bdc5828783052620723ecc7d90d4e231c24a84c0918f139c3c580070c2e0c5467491e70ed61ddc332866f0cc61c0443a8827801a23ac505826f23c11f6600383150246047c08d808100ee01f44818e010c2e1f6422f84571aa215ac2cc85931a111f663c5837506ee33a48f3876b0eee1bb4332866f0cc62af4990858700424cac2ee8b1d165e2c34591875d1651134e1fb8299291a24e4885876b23c110463439158851f2f1c4f083d313d904a63108da8802700c43ec8df10041001e009852f1462004c0038315051e04a414c948d0822209c29592c91bb20bcc4638eeb1dee134c70f48c7858a385c70c482788f636dc5d4950904de45b42b581731d751046094948d053244841478a3100261aa43538313000e0c5423d8b950a4214ac38092c91bb228b45528e3b0a5a49fc9778c6f002a09cc31a84c5104e300c4924129851e28c4009866f0d521a9c1898007062a11ec091811b118e148429580350e022ee45c7930724fe481c05392e517ce4d4c8b290871886055409481bd1bb2493400f8be108212e3e01a847b17ba3764a6e8b8f17cd2f7623d8b430456428c03a858f0b3216cc49a91e7254d2ee623d805117722d0c5c748c788f64b7c6db8ba92a1245b4236944f02e613ac044428f9462004c33786a90d4e0c4c003831508f60a3c290852b0e022f7414c948d2592231c90393fd0e9e14b40928c6f04e630e45ca8ed91566350c48b4c39a4fe005471e8ab31db2131c2628827256e300c1fb88c31e31300ea92858d0da9231ea738c0315660b144634c03918e137c6cd4bdd802614ac2908701000e0a3c518866f0d521a9c189831508f6048c08d803517722f9c5ee927f240e029c97293530e9e459429681bd18860554094859b003e1b841a38c8d255a350c8014be7809e475496d8e0b0c2a12c462189070a0600840f1873c97bb001c00994e708f61aa43378a31051e1484380812302362ee428a8107197e4c64a7389351ae6136c8174bb980a2240c89e88df116e131c30a91532172051448392be97573de415c9004968711ec114822b006648a2560c4bb097a42da553c5030bad1dc612887709463125400949179cee0b1482848c79c2a21c61778e5090870bcc1768ec2904f105490347db849a02b4859441185e63bfc15c8eb6851f4c1c5604233a4521dba009c4110ff2048401c811906264a043ed846f00261aa43538007062a11ec99286770cc2198c3cd860b22f21c0437186fb122e08cc0aa8843145a0a3c06490b31aee2d0c48c8827198a513424f859b0d9228c4a758acd10e2231c5544a319c86391c28b89ab85da52ac72a48438822004c3fc8313198a004c20887f909ce001c0098e3d0fb611bc20881210d4e1aa433b879b0df6046499286610cc61fe43808917046605543059345099a00e423d81070996210c00a89191bca166ca7586e1209a3e1c73a8347260108ce01c847b046650ec85b49178072381448b44118626104424e800f24fe00340098299000e44248b687db08de1aa418a93250cee4474331879b154a1c0445b8dd91db22abc4d58ab0882319dc33280130626001c2088cc5154910463ed846f0d5219dc3cd86fb000e199400986610d4e182c99284e7082224d413994ea9373109c21f8a30875b032406783ac9357281c05f8d9c918f0f5422089b890e3206438788c710e22eac4d593e1154d2eae2208ace954b38f4178d4bf29560bc461c47db8fb6004c5528bab0ff252348b34bab80260c4c99282af154a38ec3ed86a9000e0c543fc9109093a19dc890829922da003433286630f36376445b88511db245c2552c7db00262eac13987f922122a925d5c7db00262eac3fc91209757001c18a83ef07ee4c943ed80130d521a9c23d89010ff2442424e867705320e1400886650cc2107c3b349018e2e24023edc0130fb6095c5d59167000e1f6c983831500262eac5dc87770d521c8c4614bb99aaa0bb468e4bab99ea21742cc817125e91f6e3ed80130d524c949a28bb922ce19dc33086630f363c743808baa97734d1499287db00261aa4003831508f619dc33086630f361c045d58f1d16864af25d5c2730dde139c20893111685214676682ef1f451f6e00984e70cee198c38086a90f36004c3ed8313264a0abc71d93450d4e001c18a8bab1d021bf425e85af10a2048408c8039235e037a428c6770cc619949a2893513ca2aec566870518d61b842c9947b1bb221425d5c72110ea166400b877919922a2c5d586331f9d2eae21c8aa89413107c0f18cc9083524a67d982ef1dc11f6e9bf8313000e0c541f783f7264a32b49a280130d521a9c33b86610cc61e6c83187010dde139c265800d002e03d4494812122f21f6ca434929a64a19dc33187010996016400b8661268a004c00383150532107c2ff8a2d068a38f41c2859510a22aea094c07b260e4ae2009cdb30025007e3328d8e8027004c00383150252) (ReplayFast.packedGroup 6 0x30c9fd88c71c01048634286872205030e03e8077062a0fbc08d81230f160ebc00f80070c2e0c4c3538d85264a24047018ce9018654ac332812104b248a428181550be6166c1b590cf103904861268d450ede0e12061c9031c01015e8898c88803f007c433404998864de48c3401f818604840038617062a012400f8c571c7606cc02b8797031e117c22b865701ea1df20d9ce3b18ae09cc0038617062a0c4c5058d332a1a0aac32b845e803f012400f80c3024206cc08d8273000e185c18a893083670c4c96d8315000e0ef462b807b00ea020408d82730c2e299485c8c8929f9012606181b3009213f202bc31506260ab402b845f08ae077c2ff44fd86260c5409080c3036628f4505826f08bd06ce0038315003e270427e85f50236047c091805f0186001c18a845f08ae15ac0be819b13c206cc2f888191ac2052c5758b0d138e143459345f58186048427e8007023e0c5418992db08be048c62b845703be13ac08d8617120614ac91385f5225113f609080c30236047c0918007062a185c22f845703be15ac27e8035239a42ca27ec45f08ae077c62b86a70d5246b474d876b1f55017607682b509f901260038617062a159422f401f8186048400f804928120172024c0070c2e0c5408f807b00924acc9e2845e809301ec08f80070c2e0c549a292b3264a012200fc12101861e2c00f87b300b90d465848ad715c6270c58983c504d2359c892847480bb38ec62b878b062a0c4c5e682ad055e0d4402b8b390bfe356a00fc05d0242030c62b935329ea007c39c878b0de2001c30b93450f361d1a00fc315000e007c39cc0070c2e0c544d4401f8c2e007c9a284570cb21ce433b405d82420c4c02e8cc51c75017609089130f16030c0038617062a048c08d807718ae1c8c3b586eb0de2363c02e86651ba9219e0038a728fb3310c05492be877352e458783b915f513f607682b718a5030e3ec8121000e185c18a84fd018629f45348a7714d62f1c5c78bdd14e2219c55e89a297bb4fcc2b2845a978f001c53e80c309fa048498d8bc7134609cc0c79332978f1f640618007062a048453e8a77263629ac53485c107aa517253ec0c309fa1f6409080070c2e29f45c78abd062a001c4e092a5175340941628e68971f001c30b83150626048c08d80351262382c4818b8e94fb030c27e8121062a0c4c98d8a3c926301ec98a40c3800e29cc06181211c760c4c66240c389fa11bc3ec83470242001c30b8315020e017c091811f0236020403b807d14fa1454532825902fa066c85989e1011e24c44e090251da200b4061493194d229dc49889a283672c3c0d989ca971f1a9c354866f250a42fc31f4a7d8626048427e8081023e1f641a38315000e1a64272867113c229cc4e08a31175127064e08b0f07a2272a4e0c3d307ae2702505ce3b18ae0ab4898800d1415299691492b089fb1f6409080070c2e0c4c5c784fd157a2f7474092a528ba409473482c514d513f61a380070c2e0c5418986990246047c08d92db006a12545e38331256629f46448097146a13f446f8ba929f229925e3c31325b6047c00386991d024a944818ba9a0122ea480c84d120492e3e3ec81210626001c5c78bdd24ba2f1a5eec4e7172a2f1e71d8a72971f0d1c01a849d006a0c4c96d811b023e001c18a8699099a020403b84e5255a2e3c5d4d0251da23df43118cdf0c5e0ae468c4b8f800e185c9878509000e185c48580211c020c549bf8b67264129f685c81910956315c53e8a76957b0cc4139916703965234065920093670b0415a8e4490130a4c1c888091acd1f6609087788c530a4415784b181da12c22e6c0f301ea49e2269c4a3172a4a72169c6130c321bf41c54121824209cc1699331062a001c30b845b08da134c0e3845f07d65234949812104e60b4c9988315000e185c22d846d09a6071ca4687d908be0fac18992d71b4a1c045d444d384e6046c03d92b31b590b4e09080070c2e0b4c31484d30b9923ae2b5845689a7064413980070c2e047c03a807b0382134c6f487770b0e16d2314c1210fb2001c30b8c89012e134c2e6c2730b9a4ef462745cd84e6071c62385cd1a11134e139811b258236b2169c121000e185c18a83eb08ae0b4c86e85cd29190b4e139811b037615aa090cabd000e185c1698315171e0fdc4d988eb08be0da41bb93310fb20c4c41389e1178e2c540909059172a4adc2614121800e185c18a83f713660c4c07c87011c021a241fe8b9509a6442c09085270ec618a25c7c8eb062a0b4c0038617171d2f1e22d928d03d61cec2f583fd0bb52e3e3c5845f06ee24e638d866f2a5523ae1698abd000e185c2b2462988de209c65242d391d62e3c55e87d9062a0fdc1c483f906d20dd41a386290626001c41392a705a60c5418987011c020ff45ca928d09a64464a1d8613099123ae18a8b8f07f20da41ba83470c520fdc55e87d90626209c9538389000e23ac169d3fb20fa3a247a78feb0c4a440401482d291d709bc23780070c2e0c4c07c87011c0224e45ca88eb0412318c1d64bb99ac2115a5d4d3fb1c8629ca5c7c78b157a1f6418a8313000e1a9c9bf84c10ff2492433b95250532182c33191e11bce1c041d783df08a2207255ec7d9000e185c18a9353157a2e3c1fc83f706d200d470592d9256e0ccc6374b8f957a1f649a9878b000e185c18a866f23ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a2a4d4c9c113510ea61d4827b074927862ee85870bb5270e30980152239270693d83d107ae2f5a4d4caa9159a0f544da494396c6112451d493194be2f6421d8b7e920f506c8f548ed8bba161c0ab43b19286518447641338266241c4e983b113b5241e1dd83c716a924060a1825891c3006c0f393ac918f1aec20e415d82ba072245fc19124b21ddc2b148679da61464808484d99d63cfc1a98fde904f413473a892b2061202e3c191c7117515662ac8bf89003278c2de8bd08fc726842de8a548f6716f46024415882a0e123cbcf4f19e23faa3bfca2716be110c5b64739887a29e2380c9c7165a0f5458646b5917e097a341caff26ad0bf638082fc8caf174c1398ad5182a447230bc657161917fe6448d570ed622fa250cad52239033e06480cf00410ee60f08738865f117c6108456862b2cb44e38af7165e2c543bf8ad886272bdc1498ad882432c5409089c6800f001c433401f84060a62003c315000e007c58642fd94321124588407783ce42e2021cc43217e010a00fc01f000e195c00f80070772001c03b801f0846185c139880102d221fc0e341e387d61de2090c5bd164d01de0038315161a01dc0038657003d01de13781e302421ad40038315138201dc00f89c7165a2c54597806b0c96202c08f8e6c83c70c540038b0d065e01dc003831513820c4c5968ad9138e078c3c382691b4e11f4591882d0d0603c489182fd05220a4c9718af6865f001c18a8b0d024301dc003812107a20f143bc89bc824301dc3c587b300ee244c189800715b2271c5938b2f15ee09a43c1829325a611f203bc315000e2c3409080770d6a0c54250801f000e0c4c1d7832f0bfd195e9fc8b2e8bff17fc1fb432f80be048c19745ff9aea2e5415b432f823e271c4058b2e80ef0c5409084a100ee0fdc1fc801f0626209c1978a3280ef0c541fb819b08de0fe400f8423000e185c13780770bfe365c08c80c9224e12f4273407784de046c03b807d1b1517fe32b948d0532049411185ff01e605860b081730041195e06480cf04164b646bb44a182420ebc0f1c9e10626001c5968ad9138e2c9c0f1878704d21b9423e8831105a21bc460912327c2213424f8d671c022c8a15bd4cb058a0adc7cc41e3965a271c593878704d2060c8f6412182420c540038b0c8243195c0f187970fc612843cb80070c2e0c541898120903b013c69b480b887a110c3c1842b15d6287c359880b160912863cb8e010cae078c00f800709411f8e003905916291ce6128891b03be469a250cb15138e2c9c591826909421ce23cbc65703c60c4c5ca87e30f2d202e0a592948fc7078c091811f00a20224019801f000e2cbc21e844308562bac50f929516091e5e0038b15138e01aca6547398e722cba3b7c26f01a604923afcb1b0886286a3a3c00f14951c0621e843b1441195e0f1878b003e0c540038b15161a271c2de8b272a4a1b7c1dccb2f087a2baa090ce0300e635d412b812083c71e2c0038617062a0c4c56c83b903c6380c3808e03000e185c18a83130cad1ce61d7843d0f062bac23e83df10621d7c57b41e3800e078c18a8b0d003e108c18984e7092a2cbc9928677088610ac5698661143e4a2c58247018e02139a32bc9031aea048696d812121ae195a380c4bb0cae0f7c51546578f1624041f743b988de03b41498af683c701f403b811f02460c540038b0d003e108c30b8b2f087a110c57587e3143d051673a904d09be40f2061c519227d007e43381e30e0201ec040811b02460514061801f000e185c18a83130cae0ee4237813523aa184c3548be68caf1c0404080c3003e001c1898fff200a04d45ca86571ff91c0600f80c3000e0c540a289c10626240c09a92db1aea278480041458186007c0a284fd89fa0b0c1608e7889fb40141628e64828b030c3c5801f062604d48ea86ed0e4504d65d582c3056a3e2a061c4fd026a030c1d7801f062a0c4c003870105222e547008ed902891c0609a801f1c791ad600392a48beb1e1c23b416d82da057401044fd826a007c18984fc828b2c645848ad716261e1c6b3912508ed04d60a280c3003e001c18981350bea35d4644904d207a40c432bc4d1162917d696d8b1529c60d4484c4135828a047c061801f000e0c5404083f707f20e246ba834713c2413484c8edf19be0e4c3ef8fdf101604d45069044828b01441898b950246030c00f80070c2e0c540a283f907e2020403d846f21322384644414589ca0c4c5ca811b0246030c00f80070c2e361484c92a519120f740e090b9028a44f430a863922a605042c692bf070a079c1a241458e0212fc05492bf028605141c291530d6a5512286ce7909aa39c2061c0c303c7007c189800709fa38f45ca8ed91629030e06183e503760c4c96d8081023609cc00f80070c2e361484c94e313d209640f18b1506a3136c267903483c702043c58af315fa097c38d879b0d6e1cf448381b383c64afa061c01f000e185c18a8313018613f40d983df1c7a007c18a8313000e0a445ca8e011db20d420d9c78b07de38f46568613036513f62738b951c79030e06184fd08de1bc41ef83bd0f161c6c09180070c2e0c54353870318de32e401a808889fb11bc3788495077b1e2c74d40c38f16001c30b831507de030c155c66f03671b7c8f340c3803e0c4c96d878b062a001c30b94e31b0a0fbc99289011c06) (ReplayFast.packedGroup 6 0x257ca75890b092a2afc55d8551203a399c38281a516c1269e1da8b7d05020ed456649a586c63ffa489c9a5194e53ac5458913062219c2485cdf5245e1a2425a854b121603f424c8020865704641954913922626dc1db89a692270f3c54b46038c0648543d343b593da2a2c4f68a7313da27542e486f1076a27b44ea8913159e111c0038df50b921bb43c58d010de245545a88aa9008a11d44188817152a2b0c92992d506462a7c6178b5385ba0c5a5a8c9ed136a275400389ed12be1c846fa85c90dda1e2c68086eb12d2199455d80bd0b32455c706831101ba2a0466b82cd153d2d1e1a4835d1fe90ed64da83b515292aae1aa901e93db0f1471d9233078a1bc42e4900693af293447c49d5a00e0f124e8d0ad276a01ca4e7d2331c750f362f2899687672d446c283b30796275a1e2c3c5079a4a944de8e691752369a1e6c3c5079a27546e28a8b155626d21e6c3cd078a2754a2e43cd878a27446468ca713da0f344e749d1878a27444eacb472959270687290ad0b6216cc31d93b4878b0f144e08b1493a32ea455949c1878a2acc1e2828116d10f161e2945d078a270427084dd2039270673684db1ccd1c8e2358cac878b36ec6e283c51b762da41e589ea878b36ec4e0896522aa0f1439183210f1627442e447238f1a1f5c39186ef16a50f161d983cb078a35cc1908ce313a935ce3eb8d729b8b0b041618e94938337c471d91551b8a27026f8c3cb078a38ec8aa89e31b8b1e343eb830f0c5136ee6dd8a8a9b7f1e2c3054dbb936a0ed46dd87d7152936ee1e38aa89b5b19c41568b95055e0664a9b4b4785022d1a6d3c5cf14ee29ac003940520492aae1e78acc937b2aac65389cb079a26f2646cc8d1569365e3c68d6a9b0b26b41da8a9296a7274c2de83bf16a535ce1e583b313b5050e0a1841e96a32d444e783bf150d274630586ef13a135ae3c583209ac71e3c3fd4d57a0020d8c8134d558ff61e3c33c4d51827e0d0a6a2cd331a8a03724e8c9d10b7a274a6a2c78d0ff534ce13b878d09191ece3d98be29a4722ac2a44c6d8aba25ca5e4ca4d0a8928de20d841d05b631b240ec81d1792112451b4319863232b62388317995a0c5a661ccc306a60d9c7d043339fe20d4c7ab43198666022c0038319023600d47058b11176d2c268b1854895e7077c968481d887a10ec52447c78f460534508466b99763dc2199c3331206348c00383170cd60fdc3458c771bea1aa4381879f1d360e6c85f86650d1e00d4620479f8d1637d43378969217e0a9c31f46db9fba0d4c79d466b8e2e00d4041866b0db61aec584466b8106013c63b8c411bea1a4c831830d0cd62072199c33307f2354469145bf86c651d220ac7c7130107d62df81f4866732e44818d331a460c5c3538c77066600d40418c41009e4dfc18643338d521a9c1fb8a191bea19bc57990bf189e1e7c20a8333009e00d40414333861a18fc1994d3387be32e463b8df51a461e2c4458ce922ee00d4a9583170cca310434745398a723e12691ccb90641348683f82b91f21347630991770d1d3446207845699eb103c22d4ceb94ca4782668ce9f0a323ce265ec2b920a132e624a8c92995b001c18c432f87320cba652c62501812ffe5c39456978f19bc39e8840932709345e3421593262ffa104c21504120962212c425172924061a1942d0eb504fe09f89009927001c33c4b0395262c0c55a4c8f8de21c6a646ca87079e26b258cca6b1632191c58b4c8b9e660d4c7ec4c6f8c46485c1454c658e9e42ba631d4530d762dae0a1813f26260cfa456cb7d115a2a1c3238b6a915b192c4564a97994e0ed454b4aab94ee4cfc4d149c193822d8a3d1c7a313f106c60a681b0951b2deca9f8972939b35043119374934b27344d28a8d07aa50aa546ca8d1555315e30590f6987330e40904bcd8a923082584d34307dd266623786f10f351a9638c8bcc8ac71a942b14993932651dc4cc475f8ebe2c22629d1f30d69313e237911493df40fc77a81f71ea1104e77e81f71ead0bae20982eb06891ece3d989ee98170e1c8fd8382882b19ac935841505d12ffe4c88bff0aae302a623c76d23c130e624a8b1c94c31dac3b0871a94b73d3c77981f720791b1e3b9876d0d8e2932508ca43197a296a40ecdf50106207430f45a18b4229843258a1098432b2c6888abe982b3d3c779906720f200ac8384c11808e15da147c28f29a1300e290931a97cf134485e4be1a17e241a5eecbdd06c20d3c7914bdd9fc60d4c7a1479fa30a1e7a5e6c7170f3612e256fca1715de10dc56f433384aa0ccc4b4479f943200cc04189070f3e4d0a5e3c245044503061b080c080df0b140374bab887e37ca2dcc47b0b7125066fa894085fb493417e4b8f8c72430a5b6c4d922d12d7e12b91ac96ab03247c04b11800e508a587c78719a121fe23d887e95fb03cc32a45a58aa6169242dc73710b52bee35d8c1083d307a464949699bea31ba0cac19512d1220602c888089630a442584af3800e0c5a569c3b128f12af63c291a294fb10fc63241598df6056251ec26d2a1d1fae15f87ea945711ec6cb4a278a922e5229cc62f0a7116fe2a8929113e616fc6094a2186c20d8c79a4a19801e439a446c0a31119283605180a70379282e92392ce93d30e0c43e83869287003c79049319262250c21e8443145127064e083c7078a26d24e0c9d307a2)) (q (ReplayFast.packedGroup 6 0x12ec02b8171091f0a045ba44839c761c8c02e914d0906195c31e84e68907123c18b8e3b060e0c84354848285bf0b7c186448f80ba44444e742bb91c21172122d4cd00bb091453984bb00ba1de424b82bb048a4a949878a7316560c8424a8b1d062e09143808e3b060e123c4cf85aa892f01743bc824514e6125c122930f14e638ec6d6830f12ce0aec59592a5092a2c742ae85aa85770aec12284bb14e50aee02e8779048a4a9453982bb062e1a2c35484831c750aee12292a5092a2c74003896714e64c3c02e878f0622546c6d680dd057613e605d8a1e892f2cb41eb89c6848b13e4122433ba50e3082147c21b01b9091619d824516c20a3c33c84cd0a4235a482c428f867619e412289b100ba2d843388caf067612ec4fd8b1104f6148447c8299135a0c5c461828f01ee0a9424b84e7015a00844b5919296c3091425d89b1067627ec08388530cf21454a748b99092a2aca4fdcdcd10a62e6c5e6831a938749fc49a49b38a2a19e24d8c33b278d26b61878b9509ce2aca485c69513650cee27c833a878b39a47be9025057e242a1d5c3c513590cee003824500ba0cec33883ab0d4e1aa424184bb121626c45e3828e9363091402e833b075612ec35386a909062d84559490b9cd2517480c8ed10212256a25dcdc51751120e6fa84e7172a12ec691919287571fe419d80071bea0eac18b868b0d520b3c25d848287570c44662433b8d32091402e833b138626c418b82f71216517446190590d1627ec18692e31bea199485f88ab0756152468d490b851e242a4d8c3470f1e546c15b89b116c30c445b0844d240e2f1e5cc8b9b9de60bbc7df4b9997220bbc72c84df1f952e46a478efe96c3001c49a8145226a319c4fcc2f31de526c615b80070d32256c50380b91dfe3adc4d88e1a93870cec3fc49b382060c32485ce691efa517481286230fd50f1654983c315690cee02e8347048a270c19d88c3062e1a2c27389fb16c20c3219dc78f00ba27e412283471386025c3538b91092a19dc9249325268a198c3cd84e70f1e546c4d984cd1bea025c1a38499121626d444083c50b1e16542cc836f1aa62e6c1d2926706760f0c5cc490b9bea48bc4858507191a064c01043c5936a38341e28aba9737422c8448e931f2e18bc383806e972324d45b0c665152f125433b49f9848a01741a389c3000e00e44fc831711861a2c0c98c41061a027c16749f9800e01743c7951b13f127ee971825522561be41d549f9892a03724f2d2110c3d270e26686991cd23df4a5a90251363188c3d3862f1a311cfe9c8900e858f262405c8a42857727e470782c705763ae2368c3bf1735091627c824529d64a9c71d849509ce2e548c993590a9119c617f881b062e2e4417289c305c5120e00a84e70e7e3822122c4f9090637d402e89b113821a9c35484bb0b1a163c1c18671048a52b2338c671054e389a122c9b1138213e42418df50da227ec35386a90976163c02e858d070e15e42be85870e461c7c8568b61062e230c94385ab13ca136c12244bb89ce12ec8568e2721d927ee17f8671103526c636884f900ba38eca568495157626c42c7859502ee19dc4da86650cc62fa419d886703523872433c867203526c671d84f9295a125436886770cca26c44da81a9034e27ea4d8ca9713691b4627c84830da227042c7848309f21b444e080390e46001c6fa805d136219c41528dfd062251bc2c68386936301743918483000e16341c38383195a4c7431d840b10811b4601c800700ba38ec97194ad092a144c06e91d1013602740bb89b1070e0e0c228922d0da126c60bb8df50dba164c8c48ba1061a0c5a122c0070b5632144b4863b2a6e2f1c1228c9d1a8626c20fac1f51a1532b615993b5055e0c141048d2e994f2acc4da85bd15852d86226845316c1206e17f881a991b097c31a86fc96c3121c2428b61002a07b456a4b618566451487b4b5186020962513c317064203dc18649fb9c4638324fcced51c260afc75549a7884a139a36bc13f0689120e27c89a700ba289c4d48b610dae27e44fd83c10e12191c4ed8c8d1722277c4fe8679086a13f42418b508daf06a40d386d696c32d844fc89fb07821c2432389db172232344ef837b09fa10cc0bb89a0991b0b0474c4b6187ae0efc5d28b91178219e461a843509fa0dbc8768b51892a4a9a513c9a7144e27e427c89fb0c8e19e4297885313c9289e5a88a27134e38ec27c85911382401c9534b518cf214bc4298a979c1a0bbc8ab4a278cf2269c27c852f10a616ac4f28c6b09b61c1424a8bf693db4ed42db46d7858638d2368d31d0b35181e36b86070da127565139192934f13e480394ac89f31de402e43c5817e283a1dac5eb09f105e60bc91ee80bb0ed402e89bd078a2ea402e8a72878b0ed402e8a73261e26f44ea8007078a242c24a85ab122b2c744b385511645244e1888b94879f432476b405d80ba0f3c4da45aba03a0b1473343cf8502274a02ec3b500ba329c2d583cf151516ae1da805d194e2b3202ec3c5076a275402e85ab1cd2409416280072032139c24f895f1516244c56184b5157e154424a8aba92271b949f0886d117a4da456745ab9cd240941628acc80bb27541da8913134e27541da83c509ce245402e8e3b13822e542b083050b1e16ac188915705de0bb470684fd136f082422f49a7934e27541da83c5000e) (q (ReplayFast.packedGroup 6 0x4a2a50ec24d04aa2f320fdca1d03fa07ec74e4a678892111453c442f885e299a6cdd22904513456007939e976310e4216844717612a260ba816300410cfe315942482870d040a1833e93df34544f74a838cca465a50ecf27200607e476649b993722872525d4dd151116be2d7825880334a6400c44339402298c2198a82944324a47218a62925328846cd430b86164ff2052c511014a292a421c8431251288617982ed1d7d0d5e1ab8a211b81386e03f8b4f80f200824fbc76313ed26964d2835d169d0d968408ef506ca41ca70bd4711c2e51ca4d2c9a5169d385e384870b2105384e874841e86af0d6c1ac835d1e890d365be834d06ad125e24b900e9c1f40ac811870520513836620831e999b3d2c28c8ea4987f04fc19e4b07987e3332333c647160d178e33385e29bfb37f40a24ac5958a3d3a704d12b23260c32562d071025a3bcc562907a9c0334545144dfd89b6137473c4df39d1641fc2709078896f12dc34885449be307740564dd788de0cfa6e2c66108da433c504846f88de0e5c3cd4ccd999a3cfa362c7f10a8e1a4426441478d8a051c6cc4cd399a62da26ddc8550109140e28185f29b6f013c6944dada07a410438290429b4f4204382907e8c6f15245ca86369b3321e46c2ca4d0fe135ce9bc822492a325445228557147d3546017802d1d41345636d8d1487e741a47e0908107e63d4268dc46f25d50846108820509d5342e00893cc9a031b042d84ce5872e102c12f4ce390f2152a669cb7b0abe25ca2eec46d0679140e28185dc995f008443c9136958b188c56244ef90f213bc2a3404387f2010c1f84cad821244fa4b5c20f12d5178e60785e3185931b6727833e8d870cf4361841e989f11bc2fe926f0fe11b6e0fd81fd1d410d3e36d8361069e3c7a40fc2710b7108ce40f8c3482e705cc11942a5854a0fc25dac17924a118de2a38545020218da48dc24f048e088a20bc395072e105c48d825896b32d645da946b14912ed6224842f17693136235846d045930ae4e08dd69843142c55d487981fa21e2602c54b01fa292a2e6d48d04e604942e681c697ff52040e34bdb9a86391a5e3cbc71c7916d64fb85b4952706e412c421395265162103c213040e0962583c785160e48325e6c0ad21690ac685682b1189d15de3178576882f096420b8d50978f0d3c1b18e63058a3fea5e1ce3d1c8e07f46da4bb7858a39ca568d29f15a12ea635590e507e12e660c885b516c31d8c5b0469f8c8e1a7a5b5ce3f16fd2d863b587730d692d7e85483410316071a580c22b22ca15b257ed24b16be071a51dca3b1b312aae1f483eb06312a4e1b1945a94770d8c1a78ff893fb27f41b1834f1fe927f682783551fbd27de3b587730eee1ad2288c6630a2127d65b5834093bf4a1c856890a8f970f741ed83188a1f198c82e87cb0a1d276e51d8b6e8b7f16fc669432593b627d44fe89df064a27da51dcc6d16f528e61078d928f8b085c10587c4944710cc2258bb4943708148c045dd8e6617724dcc9b9294a28e236ac03f0c5e1b524f2c9ad1575185e4f2861689f313e44b349fb932202e452749e593ca2f642258a3a93cb110421f8a5e85770aec535435f981a16ec602434d93ca0d7c1a68f1a93cb3d141a58fe4925b42fc8eb40a3814624b2296c52d13c927b606a80cd216127663949242939f04ec3ad495b88120e923afcdb70ebd08b611686828e73256c531873914d11c7638e86eb0dda25a24bfcf0f12fd26c63f88bc90202132211dc783047520765978bd9084e2f0a21bca1b086e2c023bfc81d0efd26b62ad895e8fb7319c55943a7874e0e9485f82550cc61f6a4c1c2550fb525f6123918d0449029605282589003298c4008a8e92b7256c5568439151d25e64bc84411306109c4be496b82c6080c000802092b7111c2208a848007000c55d481f8bca30aa400c44b14011f8e4008bc48dab45ac32840d981b2509220ac415179519c66ba89ec8cab1f8c52144a184aa1b521e4cacd15520f245454497a0261c1480a43d98c922cc21e2c3d9103e0a32169c52b093a4c945ed42bb92b602e4503424987822762110c4b10941017609f834080af01740e580570b321c8202bc22100ae29ca122caab1fa5088602e81cb02e205ac110805708be37641228ea71599091602e85990395088602e81cb02d6088402e8275039a063424181cb000e19e46e382750caa49e2110c67100ba09d40e6818d222209240e58df504421c844b291550f1a1c0c12f82bb0cca54aa110c245200e0914599805d04ea07340c6911f00ae088455984c920b1091602e91110f1e447c338824508ba0b4c124935f0396120c13a832d039a063418882ad1bea015c0b78a9704420f1424b88ab2901125e3539135092d19c602e827509fa19e423d896b0ce20c6a4b5c05d04ea07340c6911109fa2ccc159848d0eca120c5db48e19446355a338c1cb15fa19c2461cbff144d19c601d931689fb09d43c7848c8977163c2d942498492095c0e642bb82e205ac15d9278892f53fc0b88cc90b32125c55a8a93076e2a1a24bca8b18ce3392241c24722f5015e02b805d0396453424183170e42455471d82ff23ea313420f8a3309f9120e02b872300ba453413a91110f1a45543008e3a80af015c71d848300ba072c25d817102d6163c4e08b7508be0bf427e40578906017413a911f0396) (ReplayFast.packedGroup 6 0x42e4047809d18be41447ae908f194a3c020d1cc311c72068a0a0d16f08f6004c060859b03760fc468d8141010201ec139857d25864afc85c87d903ce42bc0ac854924d10506060859b08f607ec0408117053a317c0a041a3944a22b48468f59232a3fca0a0c0071862309c5ba411784fe07ec89640138182166c1f281bb07da117c23d86ff010201d41398db325ce29840fd8013220e0a7462f81a28027045c0659255002605040f641a3a20e01ec03a819f04ae08b40d18f4120a23f844218cf1103632f212bc47b146e0c5a0fdc2730b02233495f41a3a0a63d044798fe08027045c3948012818316642c982db039636cc06080d3034503062cc82db039636cc2c9858d0662095c19986dd06fa072c6d982730392001c0c7818b049a0d14060848d0ec2214c20f40c1839601ec13981c908f642c40f480cb011e063c0408007018215ec6a18e2303f6168481240c1820e388c80190291e623b4c31180c084af0cc42cc82db04e607240c7819104ae0d8428686dd000e121c7ba8b330df916d615a8f9a8a1b0cc430e433384e607240c5818f28a6072c0c88257049a020403d819f000e466c3708657222e0ccc2bd8ec0866730c4286833316ea0b0c7fb43618662166416d81cb0b26163408f82730392072c03d8db30102001c22f834706e20d842bd818f1c463b448108f2f00563734807457b8322239430681e921611436a7f8d2686c309cc0e4818f033e0d842e9836d800e2cca1b0ce2306673f5c8148f311efe33c2198c0070b320b6c0e580811b6609cc0e4818f03160954126807b0662164c2c686df0db245544b294530bb20ccc23d8d33083a42c411680cb08f632bc1b68d4306c232ec7004361a1260d84426436da07e16d465d4333a2aa0934003845d10a6108216dc5930b3232e416d8a3d05b632e42c9859904e64c6c03a807b01a637d46f442db9972164c2cc827306da0fb436f86d907ca0b6c0dd850d0f2211ec2bd83328b6b35fc7a0805d1cc90cce1998d430b6a21341a7836189b62f72199c3610b6a0ccc7fb84db0efe399a1b0d03f06c23d42286c2db037632e41b6859307ca1b7c1f688fb1ab615ec62f850c8af7164c2c692c524ca15ea286c8fb037614322dacc7310b91436139811b0a1a313411682590367079c0d9450da0a2412c81f84db16d10b6e65c859904e6476416d90df02490bf628684e109ae40d216dc59904e6071c0c6836d0db21b7c1f28b5f0b261634355871907da32e40cf849b05b61e4423d8a5d1bca44bc0f484c5109a0bf42da8d430d6e2f723c8c36d0dbe0fb422f42db84e6067c47d8de503d2117c62f85b505b61ce22dac9171fc23d04678905086db18741bb847b000e32e41ee83e706da0d1c2c9858d0b321e445a5931b037613ec728857b29fe18342da8baf81da0ae46ff45b5800e508c5998e1c8af716342cc8baf0af513ee8a98c0109f616d22bdc273119a15ec95f4e51823e001c6e686171ca12d2e30e837708f632e42cc8b4a8d6f1384286461d8dc21c5465c85930b1a166400386e10d6e187492b8ebf00ea01ec2a08ec116ea1834613c8b71fed18366a182330b76309c3068c1e9d8330c46a1823318be4f2ca7d92a89d7f1b8430e8b4b84e647645a54a3d947a034c86f4d279eae42148448333025a4bda5a5c12514bb09cc86f8039019637923c4cb4b1a4e16ec5eb8a5d0f122d32693ca43168a1e245e24b4b97a229545a587898cfe1e2245bd4ff13c6191c45b4c31866622b48444c2383f228424f1cbf5184616ec61848b78c922fda27dc6f7227a014427d88b690bb046c02e42dba3b209cc8a88c43038e062c57d818d10ba186c7238de50ba61804156914505b6349a022c04513c6099c4c0414984aa052443c45e58bca2b1a06cc21b01b1299e53389fe9d770c0485d4eb58bda08aa759c47116a10c4e1898a7293c701144f14aa1884e11045504eb18a920c5a49ecd7512793abe06e82171b253aae7ca83671e153a664fe90a9160d393e25a8bc899933be41b38ea081af37d40108e4f01ad17762ee8cc89473037401b8a389d271c8c7ba4cbf840a05ea35ac7230d69292e5258cbe9c9b11ac1ed8e4c9d23026c0824d0194ce111c50a4a03925229ca216c445085a280a629c9f71a02314a747c55116e13a3603c8de49d034394a03487790ee2b3a2f1c5e3149e297c2f08a569cff09ac95d810c9cef265c4c885e1133939d62f38a289ce3385c4d28b7c825f412c7f09047206641440978f889cdb27f40fa8212941b283493c4e6b9c520b147a14cbd997a3e22562cac5207916aea8194d4858316ac16082c31d19357e1868d5f164132b67a18f131c523a7c3118cac943b28742d94e679cca3d0268cd1050c463462732c3531fc139562738d990995394682590451dbe40e40158f3e9be3246c6f84cd98c46519c329498393063362727d2290291315662a8f049c8b27dca414bb1a5060d5a175c0a705d52bfe5d88afe9c7f113c90c46698f0654b216fc0fb05bd0c2e334830a9afb09fc6be4e2d84fa40da2ffc5ff2549004e2368012835f0f0c0d743ad84de0eb2712c6211c4923b639988ec8fb309cc3ec4e27a60e464219ac27f0669212e42592a69c475324a634e1d921a4e743c89056979b2f347724dc1a43208a40ee92d096532cbc59485e5143d2f361778fb6846708cc52e4a79a1d2)))) (q (q (ReplayFast.packedGroup 6 0x16542cc85b5026e0f8c38d8a610c521bac5158a4b0f2104de0098a2b254d04662cc807393fa2baa00fc177003e047c23f827700e610645a14073803e0c3c13b846b09d6013402881df00e6046200fc03b08fe11ec0b182771aca00ec23f847b02c64b0c13b846b216a007c12c4119802605641fa40f5832a134c1fa40f3925216d468a927e80eb04dc01d8007061e11fc5598a7300ea093c07980f501f204646be88d91252125414f407580ea00ec09b859508fe2acc23d827708d6004c3ee8a2b019225ac78a407587d201d40098cb9295901d601d837502ca0c3c1b58a730b16047c03a458b800e270c49a9207014e067203ac007278e01d2238cacb0f0a2b32216c2f314e51066009858b21ca0fd43c686ef0b2e1c6a09bc4cd0026166420c813726a6047c187847f138629ca09bc4cd007604dc0b187f900eb09dc03a8c4a8833004ca568ca70f1a549209bc4cd007609dc009813702f60dd423d87f9189504de2cc827708d60cb409b813902760594187827708d611fc08c8471083210b476c8b951bfa123a3bfc6ef0df61dfa3c8c01302423a645754789a4fe2a923bfc17907e91dee1f18318877711fc18c4141800e4f5400980070f460eeca4a814117251dc66548f348ed3022c02b40a58a8a152c12a80a48e6f097c1cb87ec8e6b00b4145472580521c9213ec27d21620ba41738c410ef91c664c680b9148d1b0e9fe87f08d7b004400b80868d6f0f9c04546ab8096041233ac4bf0b6d052612781488cbb12fc722465787360aba30ecc2905e621c230dcad518750cae009832a8bcb2fbc5c99443176517664188bef23562e4a2e9cbcd0e0a539a2e6c47b151116d685191650ed1104e2da92a3082516d679f8edf03f2412a2c0cf5306ce420a2bfc013000e1f1a219cc3f13ea077c39a8433083d15f66d390788af7184476c43d99666214c1ec419d9666371c429920280b301640ce455393261da44c9856a8a3f457411985c11a85055e59981568a1b004c4e345018b5218e435e86fc840b081454942a5854a0c5a0aec18b02b913ee918830c891f084c5104471a7fa235c3b4427384e62a1a065c0cb157511162d08a07148e191c52244379612277a219d3c31d0e18644fa442fa7d60e1a216c433085a10bc4ff43d988f6384a1d4c92913de16fc50b42fb860e43c202ec13f00b90b665db904084e729ac2228a0684af2dbc73a8b7e836b026432e82d8836706cc5118a49086a28ba0d9c4371635068e17d8a7e80bb0174a1685dc822f045c58c940507b10306680880080eb11fc23d401380ea05ac00980c1023e072a060c007002601d415e8df8810342c493c81c880eb11c408f8471010201d498d407ba30e34d41d44075800e11c4040807b00ea004c06082730346165428f81c904aa062c0c8818f0d8a06cc1c38d81070652042038257061e116a0d9c18f0322062c390848f04fe0cf4a40840706ae32ec73841a388e202040d181b70b1e06cc8a987631bea13ea0d9c471034605c400980c1000e020439080750236148436281b304fe23940da41b388e201d4040811b0d8a004c0608007036e09cc391825902e206cc247890d0ad9123e39081b5066f53fc2478c88836b1c840da88ad197641ea0dacb472a29068e0038471010201ec03a8013018209cc0e4859b031606440c781a31b020e0c98e8337036a327a0d1c18f0322093439091070a1a186c85881a30a024e742ed41a3831e441c0c88721033e154c5ba81a28aa71c8451288b718b51436a7f8a25151514162da8f7e89db237c89e86f722a511c6009805686671c2ca1a4257880e429c72f401384ae047c12b807b002601d4040833326350d863918258866709cc0b585b919361d5c23f82f7062d095e009825702d609cc0e3887f16aa0cc623f831685b71c8c10442579bc2004a06fc3eb1515004e00981c104ae11ec0b782db092a17340dc82730e46037a16dc01304ae070423d87f90b99095e9988012845b4b148b182e90e6e17520fdcba30283154c5ce40cba9ca2aca04bc12501ee0c5a009c14104e6025c23d8013007237940658da5038e06340c592cb000e1fe433a93291ca907563618b5e822f29dca028a6a812f001c8b7809707ce09cc00981c722a2045c0a08039188e437c06581fb216105060098ac8822f09cc13e8ac90072027c6f24097a2de0f9c0098273038e06348ec915118864b2c04b800709ce42b44614097893209cc8ec827d012e3792076cb1d133e2caa04bc09f0249004e040801300ef14ac98d401380f606ec06082730b36004c1ee809708f603b42be92c3257e0e1498f8077263903b6060859b070a4c7c08b409780260f9c1f580c10b3615a41d78369012e15e42be81d5257e01ec9618273010201d400380ed0bc6032c53290b90ef632bc0a08dd11956308c66d41419a8608cca7d814081db067c076822c83ab186c47788ff120a075448740ed81da351c66a84ed1bfd08b603d92c300ea09cc53290b883f709ec51340978026108c003808107ce0fac060859b00f601d40fd8471012e53fc4728baf0c1a1dc42bf85812292327c95f85050a9a22dc3c489e283f737d40dd801307ce01ec03a82730236079e532825882832b442f285a0802703042cd808100f606ec139819f000e041c009916f08f6050423583e103f6441c14e88ad03462dd42be92c3257e) (q (ReplayFast.packedGroup 6 0xae43118d4f0236047c0918ecb00fa3f6c84d835b05463c949c88033131e0cb465f8fe9043e3fe428e913f1f42381c055886483133fec7f681b71fce134403d8f77008e041c31782b90c46398c0da802900da39746d4893b0f521ebc34d880d114249c49b58189076e332a0dbc0131fda3fec0db84df1206398a0dbc0131fea240c0dac013020e01ec7bb8ffb0c5e0ae43118e63005200fc0368e5d0f521ebc1a3880d114249c4329842907121bfc1fa8fda834306947fa40ef856a2902049d2811f4101ee7fd80ef00ae03bc731807b05fe3e8418282f71a9e024c76581a105da3f9423f88451ff206dc7f3863d21b6082422f928d08b60d1c22a83fb0f4e3fa40da87de836f3fb473182c5093e4a1c3ea8fe90a2e14d42978ab8834303bc731807b05fe3e8417b8e7b0fbe1fdc45a8fe901264d6c765409381de398c162862300f60bfc7d082f701260bbc39a87df0fce1f843fb87b50f320b5430481a10ca21a643ee41a189be3fb2077c04f0c4601ec17f8fa1060a0bdc6a7807d1fb60b0c0778087099a068484d835b1e4a06dc765809305de1cd43ef87e10fee1e6416a8609103e194a0d0c04f00f60bfc7d0807d1fb60b0c0778087099a188c18282f71a9e06841bf8383036e3b2c04982ef0e6a1f7c3fb82d50c12207c66c41b78902047c98581bc83433f6c7fa872111e503be7ed803100663b2c792838305de2cfa03dc07b04f60c5c0778e6323aa4b6c30983e1248901ee03d80ef1cc64b6c18b81a1123e26f403e8fda81df3fec5ca8fe7034239ec07787e1020e0cfa0d0c31703423b2c6a782f305de23647f28fa1081a103c2428487044101ee47787c106da239473181b700f64b6a3e0c8ef0f820c5c73183db25b523be1c2833107050db64728e6323aa0db48c248e5868e3fec477810711c923be1a38ffb0f4e1f8419fc799067d239649588e48fbb00b433c85150fba48fa46cc2ef240e3e8219fcffb058a188c5ca833e8f830d1c7fd87a70fc21e641628623172a0c5c03a833f9fce0c6c26c8dca834323bc2408e631ff6353c46c81a1067e1e9c3f087990fce1eb43ef8795058a00a43118fed264e239219fc347053a0cae195833e8343236413d8d4f0342426c14e820f040644c456a83990e522a220d0c1ef1ff623bc2408e63058a23647f28d4f0342083c1018e871f420bb43e0837f15d51f0618b8a6307b644c20d0c8ef0902398c7fd87a70fc21e643f387ad0fbe1e54162802911b202bc3118f25070a23fc0d08b9514f63f9c26c892b264e4ce43e0936a91df23647fd819f002623bc792829d11f607bc47f8e6325b60c5c18d83e109f923fe46187a691f7004c9af48ef802623649af88ef006e3fec13d8d4f04da080c0b48ad51a92008404d8729188606e47fa872117623f6c479c70b16f923be009815b0c5501c66a7821b11de0d1c3d387e70f5a01c49af48ef84360cac90548d98662236402b48e5972a3f9a46cc48125b60cc40d4c18f00f501c6162821b1a9e041c1958fed06ea137c7ed81a900e1235e1f183168127025404988d71fd1021e0438013011106a60d48ff491af2bc47d048cd8a5e4e92422cdc90a62324a40fc70b1fe91f760848fec83ef36c450c407d908a01f440f87dd03821fe40fb83311fda34ac6fd928683ef3b2c7928fe5070a0a740fb8a1700ee08aa461d0e102a521163ee81c30376207c42287f91d9521166a782f305de3f947d088c30661207e03e80351a9e1f740dd81c3103e14bc6c9481f8fba070c0e08079037613947f38ffb006a37d46a78ecb103e0c5c42282f305de3f947d088c39f5e2d42422c31705ee3c9401786230c5a353c42281e71eee0ae460841e7862e0c140f348459d963c947f28385053a16e45c6481f9d963c941f3847f1fca0a7440f81f705e6285a3eec07d1ff600d40418a190776013c1678fe51eee3b2c15c842c80fb353c083800700263fec422807d0236047c09183bb1d963f94179802d0fba337c3f387b510a63e844d9923e8fbb004c18c8347053a007c3ee4845a63614847f48515006a3fb47fd8013000e240c70588531fce3ddc5f38fa08f4b3f6c1a38017001a353c84d835b1e4a071465f909e8d73046c4f345238a46437a08ec0312616250c08e86b88d9f00c498586cf013606f442342a38c5e21143ca87a50fd22264151828d076e350245bd239043606fc0dc89d8887b10f42248443150910f6500843d140921fe79583531fa121c62a287f109ca476242ec26b02191f6600387688f8f019c4ae45cd8b9a4d241a145cd9ae608aa114c22903ba17323c8c02d16821cd22c5c48904b1141613a89f486d724d41b544fb9efe0b0c28241ed889a07b2269c2ef1f511066235801300761f7200ccd4d0031105e12781df09f5104e20b89f486d708ac2098a1e857b137c3f5429f8d16508a0b2c013064105660c185bd292d04f613380670b821e1c1ea926d2a3904de88883168233017c02b40f58026001c9ea87a3290a284465d9413274d01ce649849500e503ce2908c9280e701d401d827708d6004c003801f0fba03dc07c807301e60a0465d4073802600ec00f817b027a11ac13b87dd01ee4e4c07a81210231007e01d847f08f609dc003801f002a0af46cd401f88fe122c1878b11003e270c0b1846b0b2a166471f875b00e5007e23f801f09160c3c03a827708d6) (ReplayFast.packedGroup 6 0x1f204cc34706360c84182830708fe122c209829c80df137c7aa406d80da14549918f0d1eaa01b404c806f0072145401484df0c46017c6d482bd020e0bdc8e88f1705da182204cc4df0c4600a415f803f127e1574660406f89be188c0148ea5199a04246d486991b9901b60148f5509be3c3415f862f0c4600fc04c8ea5021236a4a50893f00da1a6478b82f30f5219947a2880d05420bdc72f806e81333c347aa80390052137c15f862f0c4600fc02f852f26b631647a58f170922026432b82ed0c120bdc3f585830d32049ca0c8b208caf14bc26f8029057e00fc49f8cc1020e1f7c41d8d0f0a662452304c05706623d122aec7e10aba234a1cfc399073e3cd41a4c3490079179e5fc85e7148518063178d188253042409445b1845634ac22a458192e615545b8453f849e091c11244af88461b6c1158a1e804f20ec3ca80410a6a009c257450f9bea1c8c12382550136040454489d8874b065c1d243bd876e1fec6b1876516420c6a1dbc321062e1a2c1864309800e1e8c9ea81410d650b765bd800712e5076e5718ae712c22b74576853f15d105961368df51ee64a6470d9150820b2bfc0828164831709b46fa82270456454404e81db00622d3a0b2cb6515de109c5ae41058d0610d42208b5681bf09b40b58b971bea035c0e481cb0e42455412a80df0206041447185c90dda2d4c25c410584da05ac5cb80d70e4245540e4825501be072c08188e302c9040e0098df5006227b48e840df83be544c2d840d783be062c0dd877d01be035c5308421083a0c0419840d783be11b438b80d70c124f141de40d78316037c009826d02d606ec3be81df08da13ac018809b0b1a035a06fc3ed1bea037c30c86bb23ce1e2c0b240df84da05ac5cb83eb0682441c16e840b0206004c1f6832100260fb40c586bd099a006c1f58ba904da05ac5cb81bb0efa077c23684eb0dfe1e2c67f8601020a1a2c86990631a6e25a41678309076e037c5b78ce7017a25ca1dbccc905022aec05e895e86132bac6648581076e3aaa081c2dd0816062c2038423002609b40b58b9707d60d0435e83ed03761df40ef846d1bea0cc418488d502060c148318ce90dda25a42878003082a23b432b82811229195e5b78e8f12ea25c43ae896e8bc3303c3588c0885bb09b40b581df044e088c0098b9707d60d042f89348831705ac8ec83ed07d609b4236801303164fbc16e8d6b0825062e0b5826d172e08fc0c58afb05b90e2e56785e115750b761f681df1bea18243c5838b14c21c6c21086ed0dd60c5c16e861e871737d48ce878b0e2e0e2c33b460987da0592185c5450616151a2d8cc630841149e0ef826d08a22efc293929484a309341288fac8b5f16bc12f4139827232fa1c0c47f00ad0d361c0834c8aef1c8c38f454f84ee123220cc0130632047c091811b003f007c20c445593de287a209c5fd082503ce009890301e65142214c02d05de48fa206c00710a50f0e28a8c92876f00b415c89cc872f0d5c5be437f800e0c3c243890086db2a741be433f974e2bdc5d18b3717060cb63c0843506590cee1e183d715290cb639582c30d390c7655091dc85bf187c34982de85ab001c4ac80bd14c50a8e3b587630962195a10fc763072e1772104c4fd063506de3c383d326a906d68aa896518ad068612a8a391b2600c48ec41899e0a1f1406e4151980a2d9a055cb610b61024e125841507a6000a03ec33b063501ee3e5917680e34e74a11906313b9011e023831a80df01bc4298bcc80df137c311805f007a0c6c0838e5d0692011c1988c6a808f19949fe812504ee0c5a01ec07b1eee3fb47fd862300fa398c01484df007e00f47658109127e36a41778699031100f601e819f00de3c947f68ffb00f63ddc15c862f00fa398c26f862300e23f9402386990ca21fac45082f70fd239ec1768092808f3fec03e8e631fda01ec7bb84df0c46011c3f582f70155011e7fd807d1cc600f40cf806f1e4a3fb403d8f770572137c01480711fca00fc0238623100602ac17b8549218215dc3f7880d0f5a1f7c03687a70aae111c60e40ab808e0c6a01ecfed1ff601ec7bb82b90c5e01f473184df007e011c31181510e4a00f43d487af101a2284938938f0ca2194c17b8699076e4a0418e8fdb1f4211fc1768fe480df3fb47fd807b1eee0ae4317807d1cc6137c01f80470c46052c84e8fdb00de0a7423f80ab02a21ea43d7880d11424e3c4748650815701f40d08e6280df137c01f8623213a18bc15c87a7007a01bc3ef87e1034a20343cc92710ca24f8c373869b21e901f67fd8fed00fa136c7fa407d815600b403e40ef80a2139404240ab815601f6765807d1fb600c40238c7d1ff63fb43fc852f059e139404d85471fea1c84385824a81573fec03d8f77057218bc02386231a9e02ac328889911421e543f480351982441417782f31f423f9403e86652476465c7ed80ef1e4a06f43d2858f010a3fbc2728fe7186e3fd2055cffb00fa3f6c03d8f7705721a640558cc105de06264298fa081573fec311807b1eee1f843cc84291fe9011e03d8f771ff618bc15c86231fda041c0db8fe7008e13440c480ab036a44143ef87e1023e1e543cc8ecb095e4e4432885331fd2153c290930d21a23e820dac1b5031102ae0c480ab036b00b408f8eca81570d1c0c48ffb1fda06dc7f384d100f63ddc0238013020e))) (q (ReplayFast.packedGroup 6 0x1c3d181a327aa09a40d881830a9a017c1bf8a1104de0afc65d828710621f3c40b816d0356052c39085f11ac2342436c925f0686171c2f242bf8026001c3d18269057e06c21bfccb90026001c0d193d500be1e8c13481b103060a2c65d82bf8682474c3e78831050f333c5fa41b1850e2fba0d1c11f000e32e40d18cbb061e237c00981b126a60afc1a0c779254d0afe8128ed12012134458a82ef24fe3e9a0d8c0071972068c65d830f00260fa41ed935306624a9c96d89c3022e0c4c7cc41a3800e32e42a681a301a60c3c0d8814b057e0cc4a0e42bf8346001c65c854d01a606c40a588e300264d4ca7a8347061e11ac28a82bf024250741a9837f1fa90afe171814b068e001c083890d0686322c1a982811d8e52847cf41b1802632e40d19353000e153418780d311be06c415f88e31e663ca474e82e309a23c441778b14857f004c65c94f126a653d41a3827708d600cc29d81391a6616649538d5683630d1c20c81a3000e32e42a6830f0662507a0d1c34704ee11ac65c88df0026001c508857f061e047c08d9353131e0afc0d18ca7050204820d1c11b023e0c3c65c8013000e1e8c02f81b10f9a448c1a0847f1e523a740d184d11e65068e58a828105de068c55843418f1a0d1c13b846b0026001c699877b00ba213215fd2a71e5e3d6419889c3022d0af66198c1c851709a421d87d111f905b68ad91d2825709b46f441278e46465c17f937b10360c5c05383990b15031670c82ef1cad030e4908ef4816700a40178e2e812b390c559407b8a921a442a284b711f212fc3f8824f048e026412a81c7016605b403d8613232e18e43fc86770ce63374295871b044a025423f8d5a812b0dac090849b108625046a1407b8d221fc4123809904aa071c1278545097e12dc03d809509ba136c7428e350ff2387c28c87b30a56089474b81f90ca9025603d86910a8a12fc04c84b70fe2091c12a81c70c7a390c653407b8d22151404c84b702da02cc31e82b701863a247a782bd0d22151431e8f8f007e419c248907b0c4600a43f885490c4e1854309809500f60a2c3ef880d0f2649c4093812b025a0e247f5907115f60d0498e8a6106d249f203dc2ef00f63efa061c099096e05b429982bf005e0e7c06186050c4a188c8468e950b261fe48448b910a2e07e404a81090f6e13ca061c6910a8a02641cf802f0c7a0adc25b86ff0a92184c062807b0ff219dc5c880c30a5607e447840c58c4e0a2c3f387e10f6a1e6406287f91721031628c80c50abe04243278e94873f3a0c26f906e81872e4406184df1d06396428c82ef0f21030e74a906f1f96042406142bf9c62137c7ac42bd8ff23bca0f3cbf70f0e2f120b6c0990d221fc41238255038e151425f863d096e05b495382b682db02cc04c86910fe2091c12a81c70a8a12fc47c84b7075e127c5598ac3159a26d40b6806712bd05b69d987408167015c04cc6910a8a23e46fd407d82da498a03dc6910c260ff4361406f8062047c63e406d9a1e21242144047808e38dc03e806d0026011c71b8f5500de3d2c7af81e709a2240c7a3406d808e38dc7aa806d013101be03d8dcc80db011c71b8f5f057236dc78640479ebe01bc03d80471b9a3d2a023cf5f008e39ec3f387b500da0af475284e901663d52023cf5f00da0af4752805f00f60bbc78b82ff008d009e04a80250212009c9b642bda78e01ee15f8e3700f60b147af407b9ebe0afc71b8f5509be01ec752869900da188c9e08f17057a194444c88a10f2a1fa473d87a705da3d141cf8f4716da4dc4297855115750e7e1a38f5f057e38dc0368ce10c7a016c5ca90ad11060c441cf89b6857b3d7c15f8e3700da18b47a38b950a5e0af203dcf5f057e38dc34c806d1eaa04245b68f470c7a01ea15fc0071ebe15740278f0d05720afa2aec07d03e10afe04c8f54857b3d7c00382bd1c6e1a2c1628f550006217c16742bd80fa3d82158c04f010d01ee7af805b00f6133426f8e3703e300d4043407b8562016c0f882c3058a220c1598f351c6e30ec03d8393073201f4571829d077611fc0e188eb01a10ac617785611e2d07c631187350fce1ed4059852103e102ce0578f4b199a02cc06281091c6d07c613d92490cc6373435482b083cf13a40598f0d09d23d7c15c807d006a021c028885503e23d1a059cf4b00fa013c31b80871ad2003c0188f4726f63a9429a8f1705de2c4a04cc07d1bf63d1c7af84d1156501f67ad8f5f00fa3cd439082c30e162b3203ecf5509ca00d465c8f5f19c202cc03e832105721224786809922fd02ce1d78035197202cc188847f0ee2079c786804f0c12020a0f3c1e711421fa444c879509ca3d1c7aa84cd1ebe188c15c939118923d2c29983fd12463c5c75282ed0e6902ce0f38899101a13947a38f5f062e0bdc15e80b31e190af618c81bb038601e42728317250e3d5401a8cb91bea338418282ff04b23c5c9148e6f1d4a0bbc32b41e79ebe13947aa8035197237d467082bd05860ae479a8f0d009e020c0e181bb0132182418b830504b248a473781e71d49026618d832101324a1c15f41e79ebe0af41618f35006a32e415c8f0d009e020c0dd81c309ca3d546fa8ce10aba182418b81e7250e3d141798657892a2452304c31107c24b6a2aecdcd0642026431b82bf87ce2a3215ecf5f09ca3d1c7aa84cd1972188c150d3390d32) (q (ReplayFast.packedGroup 6 0x4a608b844501720aec0948718896f09344ad449194864d9c4d0447d8c460bbc39a447983820c621ffc3ff1e0d11c646b82ac88db34fc24a821488d721e42a3443b863212244594287930a01a4035894a84c310dc18b42018d5e46820fdd287062d07ce13586e7036d073e1388222835f43e408f81f6835732e404141818642004c18c41419c0a35dc75741298c8e262a092ce9f1e863cec0948f0881e312240e7801e81a7334479d407580a213940434073873244c202ec91b0aa5007e23f830f04ee001c083840d01c232e400f8b3302820174039812512524f745f84073803e29ca02ec01f01c2103423f80891405007e649805d00ea007c070847f0916001c2358071081a001c2958f750456034c1d4405d99720384206847f04ee001c0928b33076203c200fccb901c201cc0c0811b003e0fa402e4181800e4ca413b812527ba341a039c0e108fe122c03a852b00e505ee2958c9280eb0384206847f04ee0fa41ed80750a5605ec1158a731252210c044812501c61254044861d0402001c2388013295a28443d19485156609840fd84df08ce06040d781f329cd01d60bd807480bb022402e417b87b60fa4070840d08fe0c3c13b846b197201740448299226203c202ec0e1081a11fc0098929254a0172078c00703562a9409c8e4281c314bc649405d875e0c3c003805d07d20f6c070817b15b22c8c1898b2d01e236e20bdca75164a2b6c5988af903021b9c40440e1802603844e5405d82f60174539417b800e2caa02ec0130a1a05ec1fa847f075e0c3c5758ad916462cb433f80f10f0a1a7c33386a1114e1b9414888c1164e1c4425186c900b905ee1d7830f07c62b64591831315ee03c46b386a103020a1a02ec5bf08fe11ec245830f04ee004c003846b027600ec961817b003e10ec02e4287900e1d349ef40e18026001c0838287139227144dd89bf157a2294891881301c1007e13b801e80e701cc2a7443da54a1bbc090443b8192080c8598d7680832eec21b8b3a804f010401344198c5a135432940ed81da001c48a43d186e2472a05ac7e5112e1f9c01783670d5a02d49d042df881a389a0bfc17f1f69007600e82de84a3093c12840f981f2143a1e5c723116d0f1e3bb861a877f1c8c51c421f8ee6087a077c03501dd0ec60298882873f1bdc33a432b8e460caa0b9c16902e50dfe23d8bb4869b29344d8434184e2370219fc65f1b890cee37a8c4e865b00c42774315806e25aa184c63b18550bc623d852c85d711b450442bfa3e6158a15ecdf5212909fe30c8dd6828f09fc0a3428b8e462762143c9a30026255a0f6c0a305cd06c65818a86835b1a1433b41ab9c7611fc71e82f11629068e753834c833310f45568a8f087628520b6cdcd13ad050632f869682734f4c59540899972050401a8013011205040698013120616da069c14100261bec37780d307ee050437d86f701a645dc65c913d0dde1ddc3b98007006a004c083827729ea4d4ca78808711ba2fc4187811f077613ac09c816d0b1e345a0b6c38505d6292c18a4139806a163468b40d39972050437b913d000e1bbca42877300261e8c08380d307ae2fc2069ccb902821bdc89e80070dde521437986fb0eee1dcc3b1854d006a004c08380d304ee1234187811f023653d49a994f1010e382c5f889f7216a13ac4a2885b1f5a21f407a8cbb0272198c9848c5b10fe31ec661864b0c8e4b1a07ac45303d9034e65c81410dee44f401a801301a6161c2d9808983320222069c007197215340a086fb0de61bdc89e80f501a6004c3d193d504d21bbca4294130eee017c23e88310f9e05b40d186b9097627a20d1c17d0b5a3ab40d5416d905e228c41888c11972001c50881410dee44f437794850ed61b8c01a80130f461b242c6870f0b664a941d885c127ce066421f854117f2350c3a540d384de034c2f88177044a342457089e881eb32e400381410dde521437d876b0dc6153402f8cbb01ea17c46b6816d0026001c3d193d504d2504c184836726a105b6003854d01a6004c3d193d504d25214a0992a50b824f9c21c828717d62e4c5f988310cfa06045a487cf176606ac0a58d6081eb001c65d93d5290a004c3d18a1101ea17045c98181051505060b68cb90346050400380130f464f541ea9485078e32ec1d78341057e28440d8818300be0cb415e8e2b10621f3c0d6814b0dbe302a196c16d1972068c00380130f460dfc9ea41a388d605b465c88df000e004c3d18107034632ec1e58bf10ee61d947ba41a3861e32e400380130f460cb40b683af11be041c0d1948506760f5c5f880350ee6538454841a3875e0c3c00980070f4634cc226839f03460efc19f439f8dbe247a196ccb90026001c3d1816d075e0d0c1e583d7197652141878d33162a2fe42268bf517660cb45a2434399722aca15fc16d1972004c00387a3057e0e7c9ea834315650e7e0038cb9057e05b400987a306ff0f4455942bf9972001c1bf82bf27a90dfe0038cb902da237c00987a3020e0d0ca118bf086870f2c1eb8cbb2a52521215fccb9000e004c3d1816d07a2001c0d1d4b3159505b602f80071972004c3d181b103464f540b682690b7a474c3e78831199e017c0038cb900261e8c0d881a327aa05b413485bd23a61f3c41887cd10da060c60c951924b505b600981a3063205b2143c47917e905b608f8cb90026) (ReplayFast.packedGroup 6 0x13dc6228571095a218c41e84b3093e11646638d0306e609ec630804f0bee148c26689331b8517de05a84590b2600e42b48aa70d0515c62b885c5895a331a22ccc99016a166422c8515198e02d42fb85930b1a36bc3218da288b3116462284cd263631842708dc28b8702f450f4459895a326466385c30b8a36bc0fc8a43193236bc0fc85fb0bee17e452988f714ae295425a84588b87170c62246838bf617dc2fc8c17110a307a2e1c5c30b8a36ba2b7c56f18c117162c980b48b87331c2ef822b0b8631846e185f90d061f7c4398dd30b8a35740cf83ba8d0702d4430857109ed170e66380b50adf362427bc58d1b4512b62cc80b486e717e40d284d706e617ec2fc84ac896717ec2fc84b2816b02d424a8c45016a367c4558dab09ee1c146e144f7899a17e42e18873107613dc9bf8d24816b370c45586831b3e188464c8dab0d2631842b78daf0b2a161c6638da3188a02d462e456f8bee146c2b788588d2717dc98d85150a5621646d7856f909e226c443856f0bd2368c0fc858f198d1a464fb92968d074f1c0038df50bf617dc35387f926b600e49af82cf10be2f7c60b85ed15821422104c209062d0f5e03f807923fa3562124c68307ae0922341c6d113e119fe0b58c908a8713242a184ba8cfb077c22782268ceb1c1c9748cf8847f003400a8e8c822309ac088409984da004c11f807900fe17fc04c420b8062082c58542079bea003400a818d040e3562333c0010989197e018921a836f09ac0db465d8aba16221a9c65d008e0d4c01e465d86aa384232bcebd0cae197438393851f49197617793851f89195e17793851f850ad615a8f7a8cab19544a242b5856a0b0c7c94655856a0b0c75c40738e4601ca21dc7230875194e39186d68b5f1c8c2d741f78e4607da328c72319f5193e39186ce84231c8c10841898e460622051c7230145068639181a08c8f1c8c35c40ab8e4602aa0dac723036916d639185b480bb1c8c02e40a58e46029231ac7230e6d104e391841288671c8c21942058e46081217dc72305f5189e3918c3e8c3f1c8c672461b8e463aba304c72314190c56391831482e71c8c0b942078e46081a302c72317310dfe391837e8bff1c8c6c945fd8e46323209fc723027d17963918c568b8f1c8c35245c18e4649422dec7230bfd16b63918a348b4b1c8c8b0458b8e4645f2263c723098d162639190f68aff1c8c83145638e4644c22b0c723196915763918ad48aaf1c8c74d45538e4631520aac72302a9031e39180c680031c8c00045518e4622ca2a7c723111d153639186348a8f1c8c44645418e46210229dc7230fd914d639187aa8a631c8c3cd452d8e461d9a287c7230eb513ce391872889df1c8c38144eb8e461afa25dc723217106f639181bc88fb1c8c2fe44098e4613aa12fc72304bd0ff618394e0876300cc7058cb923090a2639190f284b329c453a8a6f0b4a29da110cab312be157c56541e380260c6a06fc0df04b60f9437880130b920c8206fc1e301be0964144822108b90a2613a878d031e463c1f2876d07fa2e5a110c72304ea1e3414483e50c1612c418391d51436088212cc72301be09d43c6818f0512463c1f28409221e096425883b081bf1bc423e80df01a111f60f1845687fb1c8c8ba89ce87ab1c8c136872901310cb607e8a88861715340038c8485770f54a2f41f18e4609b46c541af94164c0c64b411d831e1dd2084c6ef24e9036e391811c80e31c8c0384075806a01d2069c33901ae0fc204ec52f18b1026613685b8804f4a1c1fe830a804b009401385150139009601382bb004a38a479f8f3b004e14542728cb91e8611ec03780a726923c14a1b8f27065a164c38587212521009e013849501a5009e0128e291e86009c15c8f09009e07c2013c0d3004e3a7c0128e2908f6036c6018f3b1e725074084866f035e2f9404c80ef1c8a16220d7c0351e86050403a8f368283134429a8987162602e451f410981a6009c0128e29283a300c79c8f3b01b63a7c7a1847b02123c4c541866502823cdc18584d10a6a254458980b9130d050602880ef1a7e049632e86c482130bbc23e94a10fbe20ec68785550aae2c5a06dc0271d3e3d0c083840d29423c4a069c02701a608ac74f809d197227ec58e40d3804a38a47a180d31e4e027426684e50b263cdc2c38f3f008e3cf42cf870501b63c249d78d4081b7013c4e08c3b180e33a433c40d3813a3d0c0128e2905860ebc0138e9f005a133427285931e6e0d5c75393da813b009498d8e28804f1c8c0128e291e8600c403780270a6205040538f27013a1fe2053c723035d027612a82c309ca3cec79c8f370a8e14d455c40278a5e0094714811f21f2037404e822704da2862012c0251d3e14bc33c805f004a3a7c7358f3b007214bc00386a701b6217c00140259e860b14057805f1e76009415d8cac804b029c0238f431e76137c01280af004e1454069937d07fa1a6417f8124804f029c0238f3b02123d0c26f82c509763ce40138f3710a63d0c79d84df004a02bc34c8561024912ee206852112b9029e79d81091e86137c1628623004a02bc02f84bb195a029c79b8ddf004e1a646e68f38897702bc15dc8ab01a5029e7a180a71e1236a434c8852814f199423d937b0c7a232c053861f21d2231a128c72305fe450418b8485090e094411041ed8e4607b20dbc64b036d))))) (q (q (q (ReplayFast.packedGroup 6 0x32e46fa88ab264a163c6a98679249219dc2cc934526fe027401d814b075e139c5f28a1d00be070421d84790776053c35481d104860c4405d81c5067e2c0408c86ff07c604744218a3b01da0d9208ec4ff16d60c9410982670ea211a407494d30ae1046608c8e6d16d504664218a3b15d502ee5558e4c813b32e401d8df50796027429782cf26be23342c793450cf24c9433b8919077e05ac53c856d093e141c01d843b07ea436c683839d1d01020e05d85c280db4c6c02b40518ec61dac3b9928b0a1d009e80c8051023239a403680271b6e53f43ed4027823239a401a806d099a13948048027009e04740414027a04a188c02880270d3201b480c8f7d29fa11cc00188990a421e5439f411d892a0464734901900a201b400194fd01da28c46fa81191cd20bfc1828fa705de19dc7688d1d023a4d7a028c027023239a401a8df50d1218240288015003632bc9a68ce28c13046473480270d1200d40368df501de31dc6714051823239a40138689006a37d4028854b048e04040404051823201d473440278d4a0464734864700da009c9ad88551a51009e036864720323b440138fa705de148a013c1191cd21a94323806d1bea009c02880ef0c124334455866502491a96323806d1a7e4062323c06d203211b408c8e6909ca4a1c036831a842b191c10a406d881a3e9c08c8e69023e3b4465c810720324c6c6018515201e01b42998088850f261414387c7135d1a86136816b25951a7e0c8920e8d3b2ee4115469b929254ea2a7c11f0a9d05860b082248cbb08ac2f188428c8f3734a0c854483f707ec18545e5861612743a38be487170e2c563453584e20eda240c6892a0d119e220881c86e70d1c1b9835688cb000c5f28c2088532e5472344199a1200d4028812b2452191c077436f86de492a1a4c35d06910ffe1bb86e080b7015c9bf83b700b630ea1fecdd921f90c7647a89f721b10a8618e8a9923b9094e233846308ca2e02104c24f12f9045e382841880df015c150806f0a2a10a2037c06f1d3a045c797869d0d3501be08b80471e66047c0378f2d0c6e14bc39082531e5d045e1fe8f3304123c4402781170a6a0c5c96d911d0df24c941ff83470bca3a7419784808bcb14541778cdf0d3e1f7a29ac3fd022e082478883050a6a3a742f283fd022e001c6db45e5892a4d641778f2d000e20fc48a453587fa045c3548007009e09ec240852f26be187c136811d2492197208bcf3304123c442f28535022e3a740378f2d0c6e11b208bcf3305de401c08b45359972047c29a45e5a73a013c2f28d970ce6198c796863701110ffe354854122aa1692150c3ff054110a61048f11085214bc74e4209881a4dec12882ff04122862214c69f0f6210a408384951b6d1a7e41d852100ea3cb4795933b1e511a6e79980470e421a6c38282511b2a2c7a34ecf2d0d423cc42c980470d361a7c34e46a18a2e147435045359d3a0bbc08b42a19e5a3ccc15084d100ea3ca2150cf2d006a0a8429a8cb909ca37d424a86a51d3a4d6c9a4846b00051a96177937f1e2114d61508f330c463cb498d87f9180614ac74e8f2b05de0bcc7888f27081a2a0c7d78db71e0e14d4794802727221e5444c8d3f0d3211ca29ace9d01de14d416342a194d63ccc3118f2d006a32e42728df505421cd474e852f26b64d242358914854313947948cb91e66188c79687e10f320a82350cf2b00de3a7233ec2710cf91a6e3648357070e1a6a34fc51911563caa34ec8451d391a6e3648f330e424bea34bd3450dc11a4e1578563167218a209cc13916291a0e20689288ca714846e68633a49215022d5c619049a095485a865305c2107a114c5ab0c65033e137922308f6033c114822a8c87348c18b461f8486320a2fdcf83205917e63b0848708390cbe13a818f17d90b6e009832f07dd04560098df50322444c8a981c900a2250c08a427985b609e4551836080a7014c74844d7a0b63bac26b8e1e8bef11fc1b4892486bf0d7c5f145e79bea32ba2c5c8190e25160630c8c52879b25541e6899c8a5b177430f850e89ff39dc69d8955238a26721eac4ff1aa50b8e2c08b68827f162c287801b05c604fa180c4b122390b8e18082e287430e8431d82b3002e14b21dec01302d608ac5fe818b1e0a21a486e41dd8b3208ac6f58bfd1e0a4d2416787f90072077404f83d509ce10ec1de45c5800221d22c5c303286116161f782a7144d02d605a88928ae302d49394241816a09022b7c0b51129157605a88908a47259c58a855f165514362ae82b289ef40ac1aa8fd689674f6422f44ad8a1a259a22cc75f000e179c6a18bf91312290c5e28b1517c602e43c191df01c603ac8558bea835f2fe44c48a43178a2c543c18bab047229f2082c4b3093e17240038df51b1e19bc9a4845922aa198c06e84ad1e0a199437886ed12ca1e2c36f85dd020a3514188827119ae015c15780db0436162c438812f000604ce48a84fb05022daa097c1af056a2a2a082c6df0dde1bac8aa84ad0b0a1bc44b28659185e041427b88750ff2139c2cc818b090204bc5b581331f9d13de42f87f10a8a0c5469644b38b261162256c5ed239d127e3c584590e2e14c45bc44598f16001c6fa852f0ff20b3c44595251e0a1c84208885f0996029c273437388260a7205acc4506e636442e280b508b21334272856e88b31fe422c4373816a) (q (ReplayFast.packedGroup 6 0x52043f886c528522932042c15d180600d40428855010d0216042815d005a01dc3fc81ab031a41042cc822b13de060409a8444831b057401681ab1b5a40f40ae802d2082021401a8075010e40bc02784d529c6060455a8135803e4ec2042c15d005a00d40d98075010e2fec0278135031a02140d5903d1ce247c4a5641b3805a508a042c15d00ee300c3fc80350b3216340d981ab10aa23e43f890cd010906ce0128fff06b63dc20d5c0891a7d063623d815d005a01dc60187f9006a1c843bc896522aa16642c686d910a62ccc0b3898302860454335417389da03ba016c15d00ee1fe4016822b02e6001c60180351b6e1a9c03a95070fb616c484c835117d6290c4c480b91b3900b60ae8007142605742cc8ea708f64c6c3378d8f0b1e001c3fc818d200a41547719049005a0d743568b7d25da20548af418d800e05746db81350b323a9c23d931b0cde363c2c781730d32063482790451f0e2384356862f1c4906360ae84db17ed05ce0ae931b0cde001c34c87f908f6410476e81730b32410c310802d0356363c7ff8e71031a47c433a80ef076237da0d5c15d000e284a0b9c15d000e01dc3fc822b13de36dca718a0e82bb00d465c849509ca06cc80381a302ba164c2cc858d039a06ac0b9902f2076167c0e581051849072e11589ef1dba293c50f80bd12a505ce2c684950b3211ec076824b020a22ac992937f02e506ae01a8cb9092a139480381a302ba164c2cc858d039a06cc37f81cb035603b40fa818b09fa024c00180dd062e04d417f8850839b11ec28485b31a2e02ac5b3824d04aa2ff433280dd0159072e24a815d0b32164c2728cb9200e068c053822b26fe072c48a8454839716342cc847b11564c940b9cd530cb905762728cb9200e068c0d9849502ba03b40b9824b1d4e029c9bf85d282e712540ae8cb909ca401c0d180ed0e4204a424f878b111645dc9bf8a4b0005057680386990366139424a84cd208240bc6d690430c5a1884326889f113a21ec44b81cb004a33b47ee81730b7e0574027932526dd072e2c7825d207506ce2728495197240f410a8cb9092a139481e81a301da19dc332893501ba04140538d630126009a0d1c8ab17c905ce1c38172831b41041618ffe82e73a9c390839682bb14e4820414f9a1a31e2094c3e50ef50456012835b1f9d012e13a848d0eca1d8c27e825b08f6012c094814f022a05ca0a7c14f08f609d4025815d02e604a400a8409040635620b9c14f10d2012a0a7c275091a1d8c23d804b0252053c3b284fd0026072c24181cd223e4c5c0c6809f10be34fc0d1802702ba40f47df835902e60bb40ed41a3802613f413a848d0eca012c23d8129262e217c69f81cb223e096c0b88b750b322692094c00f0cbd012e02581a3025209d412d90cd0c3e07244c984bb0dd205720d1c04b04ea12343b1825b02d6163c0ae91531911012e025803b006a072a025c4fd04ea12343b2876304b611ec0d18015022a4c5c0ae89350096081c1a041298cfe04a208ac013002a4c5c027811529fe541c69f82b4834709d427e801308f6068c04085071a7e06c64298928834713f4339415d84b613f402b8027025209d42468763002604544a19277034651f4308803329f208840ae41a386364a1c6db8d3f29f240f477982f304b1057652d85a120f504a60ae81b309fa096c0098057209a250c09492771dbd05760d98275091a1d8c12d811529fe05745ba8057036609d42468763034607a401981b1029e07920f4c0ff06ad057613a815d02e2072c197813518ea36f496d82ff045a0d120d9c4fd03d206cc10283d8845b09d42468761083e08160b8861e8363096c0d881e996d22fe42248a4283633a9c5fb4115832204542db41a384b6068c5fb85991d4d068e13a848d0ec6478c12d80130396187c4a185f903d22d640d8813522ee466c0d141e9839611ec64880311ab1079600990a528a61af40e541e39cb643320dfc1e5187906ae7ff870b2081063e0d5808682cf1fc4250834c82c708ac7198a4e82bf194493c414fa2220ac48eb4137831e466207fc275065e433463140fb80f201fc63f409d82e205ac9988013037206fc07d828b0d521a9c6fa81c100a203fc2cc803b2212163c290815f0cde479c3028137013a056c0e0859900260c5c888817f029e0cdc82c414f862e244c0a7848e82b737d472d883e829f13146338d2b002a1e2209bc311188224c42bd804281ff166402880fb02d605bc9988013037206fc14586a90d4e37d40e091090b1e1484337860523ce03fc0a78d4303d217549628d53154e08b415481370ab1053e19b904a81ff0704a8581b306224444843809d02fe350c4218a3b15c503ee0df81c100260144486807101f603fc0a78d3f06424444854821316d1053e0f186790026152494391bd0a520c848888437215a45945ed8ab281ff2ccc4868679002637d43fc858f1b9a00ec0b5815f0ce6214c1ea8d991a0a24a45948df281f706fc009933108fe059c0ad8e0d0409014624a8050817711fc6ea409d837206fc0f640519972163c45580bb084a4c946fa92490cf24dfc2a08051076e0c5c07f80fb225649e43bf4051997219e49928df5249215042c788ab017610942728d530b324d149bf809d00760c4423f80510bc610a408ec84314e501466fa817702c601446cc8119891e245455280028177) (ReplayFast.packedGroup 6 0x10240c7406180c2039ca8e41338e76182a05dc56d0b9902a6526807b02cd00b605d81630cf2001c05481330326088c273802d0346000c48a81dd05e619540fe8281119a2dba0fec357070e01920eec0a902c619e400381330326139c0d18003017600b4111859303ba13ec527935f03fa1952111c679000e02a409981930176058c2738035005a013c0d1818f122a13f420a8441181d064e6fd8056826719e43548133032608665ca90ad24920bea0c9c0a9026619e40038dfb0176058c6fa86a90d4e22ac9bf8677268a4c9413986610432064c06e80390a263c14914885f0136132c29a85ae843329b448a82b71c9e21c461c4193954a2aea099c0bb02c619e400380a909ce00b405381a300062454099937f29b904ce354804f1876155a05dc67902c6001c9ac813300ae01d45f28465122a02ec1408b6e817719e400380a902c64d64099805700ea2f9448a8465006a37d410486a726fe02ec0c98b21062e114c9af89fb0ca902ee33c80070d4e1aa46fa80a9017604cc02b807526fe0824924854126b208640b8861f219a0edc111845304ea27842f98b8502aa1582111c67709de16343098c010df9086633c80070d4e37d405480bb0266015c03a937f02c64d645f2891508ca00d4104824918ee286459082cf128a0c5c22989fa826702a405d86791bea058c1048007249215049ac86a90d4e0ebc23f83310a92245412584150266017c01a8319014e11e40dd81c3041a0da410c8a831f5e0d8210cc787076e357c071824f0b0e089452790e3132108361f886f50df242fc2378e2d1ba904ce9ac83310a9211fc92484e70a9a04cc1f886f5217e4434716868e82674dfc1ba833108fe0edc70491d90bed02ee33c80a92492150435386eb0dda1bbc71680bb0ef211fc198818d0c86382427340bb8cf2001c05492490a821bc437686eb1c5a02ec6fa816304124d6402b872100ea164c5f28465277204ca05dc47f051602ec6f3845701a6117a104d2490a824d6410484e7084a16a44ea420984a218ec01a804f22ee47540c78c3b07460c443ba8a6525fd07a64f7822b1252287a0b1cabb01520ac433c86a9000e19dc29882a904e64c949a2937f115637d4353820903d212642c383010be6058c23f8331041a0864111843b078e01d46008b211abe0634069846f0a75058e298866102c60e146f8928b08de0e840b2834518ee390a180c661268a17b4a2a82f502c60e142378e5283d319e400380a905521aa433b853104120ac4330827326fe22ac6fa81e9239e293c4f782f588fe4a320f4c0070d5219dc29882090cc209cc9bf88ab093207a2104cf05014e30ec72141e9800e0bd42f1822b08fe0cc40f4820900b6139a17acd2101860a8c17b83f2856319e435480a90cee14c41548273268a4dfc38b859307fe16341848abb1c86348404280a729ba12ba154c679000e02a46fa86a909324dfc33b93250cc214c415882a90b26015c55d82b5009e0acc8ea83a3031e0cbc30f877525fe293c9af89ee85631664154ce170e423032143c22b0751088e2ef8423108a0a1c2f9822304322ffc02242878bda4a32111c5e11795058e49485bf15c902a6036937f0152127400690df263619e43548007050e0c445f1848924920c041548c850152437c884867902c6246c1118eb50a2220fa154c9291c8629b20b1c0a924924dfc86f9109263619e435381630b0e22ac27885f282c7058c26e836a850f4dfc054849d001a437c884931b0cf2492418b86a9000e150461d83b71216093c48d84c7083e26e471e8ed9155d02a69bf849d001a19e49248541187619e46fa931b22124c9423f935921be001c0548331076e0a1c2a4824f27ba23b42f280c516390a2e10f80ba815347641db40658d320b745b780bd123a1a9c0328b6304d62dfc9a2866908821e0c417928f0ffe2ddc17a82cb05160aa459a905f059a22ac2ad8b5b107e2da48d4824704aa04046368339093202a2154c69905ba2dbc05e806516c62dfc22087831a460a2e5b88e8f19290196145831116fe4c949a28e2d00c90a2e9ac831106622a2c34c82dd16de02f4003932505162d6c227935f0caa475431b8e8f05810a2e99293590622108c59a869905ba2dbc05e891d059a1cc45bb938111d9019654586a90d320b745b780bd166a19dc2988065067e0a8c5ad82cd086a3682032ca8b0d320b7400384fd1ac6274c514935f00ca112c0428e1484e71654028424586920912133caab0ef10976045804b062d02a643c802101521fc212dc78b0e3909660178ea28487004c00f8318836724c422f80848253159c0444023a122008c34282431bea425a011d091048637d43c580231aa2035c24e85c71271035e0038dfb1556090c6fa878b092a49242e381a323ce06cc33280d70c6a02ec042829d16b610d45bf40d78f1604a41758de708fe035c22f4243800e184c3438a971b6e37ec69b422d882236fa10ac34909ed081e1a3852d190d02a60548360840b1bc448341e9862e0c640dd80a700f2070c0958a651d6647820edc23517ca3212078c68b0d124fd200fc01f0ff203c200fc01f08fe076a0f2d4e705da0bcc76241db806a004ca7a935308f6001c0108dcd10a907365438273273600920e5c1cb136a019c55941cb80ca01a44f541b3892a03b20c6caab0f961bf20c0c54508d604ec363413583c6))) (q (ReplayFast.packedGroup 6 0x5ac2a7821b043a488c402878d2a4a01646c3409f8fb60b8c1408d2a80d301a46fa826d016a027c24c812b031612ac4f6810304aa48a45d08d83062e347433b4069813e37d424c826d016a04ac05b80691ab102de1368d8309e607dc0508191070632c42cd409f84da360c91980131bea126413680b50256379404f922923b22e841db40b59bea08fa058c4e50b0e3002034c07f00f205ac0098df5025607dc289400b87ba0fac1f380130082002c539834b161a259c59681f315ed002e1f3801301622604058816b04da002c94a80af00261334105845103be0fac1f38df517ae01a4679855b0abe2f2c5ea816913da03545f28549107e015419a8d4880d32aa4034864b075e043c3dd87f305920a4472140b182d609b40059295015e01041ee83eb075e004c05880b5159a01a405b80e31cfe1e0c61a40b780260ebc1f583dd0082002c0b5826d016202d45668069099a082c94a8df50ad627b4606855b1d1102d6135816b04da4a54057845103be4d3c41a87bf016a2a5403481b7021a1b9407184bb173d02d6135934f106a1efc41888c1102e1e1c58789270d920e141918d6f047a217426f81108163266c4af89770c96249c464883718d22672005c04107ba0ebc00980b100161e1c05a80b7106223044af89770c96249a05bc477084e25ea05ac00b0162010426683dd07ce0ebc009826b269e20b48918061016a2e0c54a8cef036e10dc3ac8b3701d246da05ac6e7036e0984633406184d64d3c41888c1102e21bc3c38061016a1b9c49381b70c822a7c4848161016e017c26c91e50d422b0a05bc6e704d64d3c41a87bf1062205c6bc8839021e08f407280b70b060e4205ac26b269e20b441088350f7e2e0c54a842700d206dc6bc810f0ea64702005c3dd07ce004c05a800b002626040348aa8816b13341308cf2801702c402083dd07ce0ebc5548b890c961b9c00582c90fea23142c5400b81620f9c1ee8b890dce2aa43258bad00820ebc005818502c1002e1f38aa900160a4402084cd0cca004c1748943056d002e1f383dd17122aa41498b3d05220ebc009898101620a0c1428bad02d6242c1db800b016a2f3a0c2c813117a162a05ac0eb06521cb405a8185021e044c0578231123635bc2118186830b1ee4410840105da101205ac237045e35bc9a090ca80170f9c14883dd17122aa41498b3d12162f3c05886e70c9624bc5d6825300820ebc00581d7052e1cbc34088190169002e1f38aa907ba2e245d68293167a0a44058864b0082242c5e784e304a60f9c1ee8b8915520ebc40c800b17b102c61ee83eb07ce004c5eb8acd016201a44cd40b1875e02c4566899b174a2f042aa826b084e306c23a8437105a2d34528912305260b3417c40b1959a0ebc058899a80830f741f583e7075e0d5c19f835f037605ac136805f002613341058041159a266c5eb80b1978209ac2138475106a1efc6ed8839183610dc5a6404182d609b402f8013099a082c1d0859d04a601045548bad1712192c40c8bd9001607440ec8bd30bda1a7a005c92f002626040f7872b086a02c43f9800b059102c63dd8825237e043a005c29505060a1439584350dce205c460870d0d96058416884031052208441187bf1056233c2b7810f017a02c40058297234a21ac444865b0bd215cc2e84161864e06146b7404182d609b402f8013099a082c1d08b8b0f0e004c136816b099a082c35e805f0e2a0d1402082a1159e257c90f8a9f0bea32046e7882d047203a455f882108062a04165890a80831e1c26689430416017c6fa864b0082239c4bb897912f6267437385f50e5620c44168cb30fe62304410832706520b24386828505061b241c282a905a2100c8ed81d1132e10242f6816080831e1c1358d791b9e4d3c071823901d220d441683610f7e20840f0810f05de0bcc020840323b61cac61643a184da004c1b283a30b760e845e88bbd106a20b46bc84270f7e2084071810f06c20bbc0f091db183d0e8e0098c2517ae2e945e0826b084e11d44188835105a205c3df8821256a044c61a829101c608e439590c5076d0d7e266816b04da004c6fa92cb038e392c830835f06ca01a405e810f0f7a20cc1d08bd718d230d21d0c5bb17a209ac9a7433f899a0fac0b5826d002637d419f92cb038e41841af855b06cb266c2dd8994867f0f9c266816b04da004c1058365062e13340d5801312861af41cb803525a20cfa1cbc4cd1b6d0d961ee83e704c10d5e266816b04da004c64486a11716082c1ab82611a550d5e2668c890d42017c0cf84ad165e2c345828c811ae210ac395823901d603a44168b2315b22084862890a869729cc3258b2c8417327410592948683385c566433f8d162c8215dc6890bcd01ce1268072824f1994093416982d2149a0d0c013034109a613482ba83ef047c0fb4339803e1ada19bc01f276103c600380f0803309c400c432588fa2bf20b6c00702d90c062ef84ae85674e042eb407d9bea01f20d0c24703410ac626b90d48553047c06d403192861af4018927716162bcc590429f85863d4a145c5fb05863e7201ec047007a0d2c1a9427b8d7a00d46db829f164109461e68d430abe5402124c27b0c2a0acc30c86bb2489088e4f28ab283fb37d469f868d149a0ed4599873283bb0d2471040fb9bea03ec03f8ebb0841059e2a8805682c71a6c4b68a8681cf) (q (ReplayFast.packedGroup 6 0x44071820682570c14621850c82334c9413683dd001614340fd80948227028c8a84103814645441368df5020641841b0410381464762000c0a3011a000433783170d4e044c8ec826d0976040c3334113882e22ac6b44103907e0d8429285291a1100060468317264a000498890dc800309b42a48663214200042a140cf8ff217c411291c92839033630e84df03c9023604680a38b2a0272046c10307ce0264188847f0f1e0fb413a808d038e476496580730d4e0332046c27507da0f841f3847f0132028c08880cf011a0c443c7801312862c2ca3e89c3049e1a9c15e837316e90446575829d160e441c6448c0100ea4b2a067c0a301321272066c373019d02361f38099062211fc1f083ed04ea004c0468f6301ba3c140d092cb055a10cc14e80ce811b0f9c0518099062211fc1f083ed04ea004c06680c90c5634bc737808d25960aec15681d5053a2dd454582e3295d033600980cd059d028e01a80a282070fb41f3878f0d4e1692051c0390145033e5458b75056d028e0b7849b04ea4b2c18883e1001a0ab4008800f013211fc3c783e707da004c353927f0d2e22ac99285dd091e13240ed4099892a040c1f3831108fe1e3c1f083ed04ea028c0e081bb01321a9c16f86330ed60bac0678085092a1a5c9929345053a1bf412b8adf0162210a051c49502060f9c23f878f07c20fb413a86a7064a48cc27380a3096a49249a285fc814712646fa8109014601446f240a3892a004c08881b90b32028c08c4111892a043e9928a2c8213139c24a85950aae18e4516410388fe1e3c009935f059e1a9c24a816b013207dc42f84e71102155a078c0351b7503a6236884b1829038e1bb84c10d2d03061278247219a1542012c66506220f8c40d848908fe03043c5800703da0b94173824d1f9a006c2a38d151c06514c20e876d063a29cc01281cc80cf0c4417240259516283c4af89b5017205340338e1506560092060c8010182299a048cacb00ba37d4071844f000e22ac1c0808b012202d427284950fae119409740e380ba0f8c6f3405d959609c44028d6306220414071805d0b6a165c3c586a7240e1994530817f12c5038e6fa8acb04e2358c08286a701d22b2c00380e281d31e2c24a8273264a246c2e3837315150396138867d006e4592071c08b14e6257c0e5861c819f033c29d40d98c32198c5e440cf867a03c431340c983ee49da040c05700fe015c6cb8079036a37d44b28b21061a006c1238080817706a496d40918066063c10881c480c7342c931821118a1018611084810fb5014e00380e11b9a14ac14c8156807b0d4c1ae803c808321dc0208271078614542ef838b279e078402983af00c205ac0ba816680c33d9454582710a2a19f41128a9f14e602ec031831115024be416680611985018e1d7850b192d014e0f08f6515164f3c138851500a619f41138225017611fc1a980618cf2041434b405382d609c40f081750aa23d9428a80530702328a029c16b006e03646aa4041959e0f0c6fa88770a2a177c1c5895f1552078419080cf02ee03a4020806100a603244da809115521e0c13588bb106220d4437881700c502460be818302122b0a031c8570f7e26d436f878b1552118c13589090c86222c2cd8e03157e33a464788ed0ad22b0c07586e3152a13a42d38241022614f492992b523be487431884a7012204c4031858280c31b7c3c583af00a631c41144053820a3632020c877019e05dc02089a91c4609b46c14041959e014c5598acd01d221dc06781770a2a0e2c0f08aa90786257c2ef80e501c6040c1368041188632740308a7282072acc5668aa9027a26d2072c0e51551014e56785df10ee14541c58053019d03964af922114e5014e06a89b515521e0c02980c9155103560bb8068819f177c43b83c3159e14541c58aa90f061ce406787270eaa473c27480e51552257c351883510ae190c8d88abe819f2b3c39c83c306422aa43c1846312be09ac07480cf01aa1a8c41a882d0f7e215c2ae86e30476040c5408e7d0a3648743218abe82071b243c5868b14c2097a06acacf07861ce45458aa912be09ac06a40e987861454072c6430005033e567873915160f0c28a838b06422aa44af826b019e035636683c91015033e545895f0f1619ec3ac8aa90f0609ac351823b106220b440b882114e647fc1ae8355047208f41c78401152a04cc54f40c9888229ca029cacd04d220c4417886f1146014c962921f0e8a1b243668a8b016f05dc2cd40538ad215e42d18ac2808321dc37f8e4b0322177c86e80b70026257c4d6805f021e1ef441986ff1c960644136816b03920ebc28a8a7300820ef4545842308fe17d402940b78026257c05e8a72816b31dc50c8035009e008202ccea905723b22029c281155100de0b5817700a600dc1fc8105064100de029821b043a05dc23d820302d600dc96480cf0192154c85983ee80a7086c107821d244605dc23d820302d600dc2a7859900b2026c8c6887925860c5402984e7016a390c5458213014224f465340b58fb60b8c69f82b7178e1e3c05a821f0e3502d61fa944b1aea12540fa40a1a0fa0d8c81e40598b32083c101816b0a9e05dc10d847b006e0d8402c83f5033642cc1cc839d032e0e541d680cd014202d405b8bc729d627f205bc91113b60adc41f8002816b390c1098a8a80b3083c10183610b32) (ReplayFast.packedGroup 6 0xcec1f18969097e4a9c4e180f900f50116066800b00021a9c35480970cde007c6fa8d2b00b22fe40358d69013e02bc18b8cf3008a110403382a705f61e7c399872709de1b0490285df016e350a033cbf919e611040228df507ee54ac87f872700cd02be00f80cd0d521a9c005800100d6049c04f8d691a5611fc244831107b60fa4039856305460ab4157949b001a18541dc8e6f126901ae00f809f003e01ac04b80cd00b22fe43ed8d2b0016000435386a90cde02bc23f8e3d089637d415b92a7092217c40bb89f71eca17041dc40af8fb633cc1fb84411c7a0da493082b680d7007c04b80cd00b22fe4695800b00021aa43378df52a56150439380af07d233cc022806a815f007c066805917f21f6c695800b000237d417184471c7a11fc19884571bce34440574059803e016404f40af8816450c8744059803e025c066829b0fb634ac00580010d5219bc6fa80590c96493ca9583e90a8233cc022872700d71104033c2d70475016600f8097019a0a6c3ed8d2b0016000435386a90cde016423f831102064a0403340598fb637d41d78cf3008a118c3c1844118d220c441687cf00b215544a6806b02b23a143e18e79132a14dc14883690d6a128c730872712ee0e342ae40599bea0ebc4f9806b02b21f0c73c8c1305220ddc35a8a610bed002e066801f0116023475880af019a007c045808d075e1f6c6798d2b053631a4418809f001603441ee8397010a116c1fd88c11556493c325836901920a0c41a87bf0fa61e0c0cf805f01d633bc2aa86e714a61c3405c81ff094a0162075c01f0fb60ebc066808b011a33cc6958097053631a441888c10f0606ec354866f1bea0f745558977249e1b9c325871306ca01d415f40d19a56110421c843f14be002c17140af803e0334045808d1d6234ac6798bf90882007c066808b011a3ac41d78097062e1a9c33780af019f02340e081c307d6033c0d940af99e6493c2fa88350f7e34ac02f898904d62fac075810d11a202bc52193c51b6e105a066c01f1a7e46cc29080968147007c1904097a63644243fc830b003e08d44558549107e093c0688331039e0042029c1fd04a1004600f801101461fe44558053046a0c2c9bf8677011a1e3c31b8531154a10f415b40539156007c00887f90a56014c6958a1f0c6e2f0a029c8ab003e00443fc80531a7e214c31b8aa480a7007c00887f900a60334033c1271b6a0bcc71e40538cde028c29588ab003e00443fc809700a6049c72340539a861d3c03340118ff2088400887db0cde14844a38052814722ac3fc801f0146199407b8221128e1f6a07bc01f0ff2028c09381128147014c7588d2b012f0794162861c80a72acc0668a72803f05ec65c801f0026042c003840d144e028c1fb839b00a654e432988f880a7001c2068cb9003e042c51383170026028c1fb82a700a60d1c07b80970632041c08c944b1466209a08cc39308f61034874841a8147014c1a380f7000e103465c801f0216289c148809700260c6408383af07be42b40518b3313a20464519875f083e32dc14c4119a372209c17e87e30bb211d2051c007021629849ce857e80a7001c2068cb9003e042c18b809708f6004c1fc85850b8e001c65c840d003e042c0098a2707de0e4c04b8053053a19e42978dcd050e23e465d4053802603dc19580071972103400f810b144e025c23d83190cf224c46e680531ad23b646a180a281ef32e400f831701ee004c18c876f1925042e65c801f062e03dc0098319000e042c3b786788217025c65c801f062e0c1c0098319021638f45c380071c864f54508843f0271042e65c801f170e19ec04b80130632103400383af068646e433c8103159604e44578a68820714bc0668928812f03845888cb9003e004c18c840d000e0a6404b8a27048e09bc16d83690197067422d40a39086245c53540118446001c06540018146454400880130002028c04691d902060c2c455883e820703740858103023200b4095c08312aa02fc27c4119856236d418b8d232a71040e99280dd1bea22ac9bf924911da478453980df8be61972068ccf706150046009808d0002040c008810b062e1d7c06880df07d6117c71e812713be027a085c459035d034605191d90d4e1aa4008808d0002040c33780131bea034435a8119056e2624644810b0bd614842ed410b8ebe350c72391830a4a36d441f810b12fe34c43588bf881a3028c8ec808d00021d7c00980d1076e33d471e40d18e4e1dac04681e70d4e1aa418b80010ebe028c1d78013024e04ac17a80d11a86277c679924f0bea20bc451874917f104ae3af82d90256169452c829d16d104ae0f38727024e0c5c1d7801307ba277c6798d2b249e17d441788a3025e1b24095412f8e8a2fe2095c7f90a56174c1b54119824e1a9c35483170cde0a2425890ff23c20a942e089688207004445580a323b219bc000808d0d521a9c08181131ad2185c76c41138c2e38f2081c52b1156004c6fa916f08b60fac3a781031ad20edc15b8e47081e1ad430641039bea22fc82c860d1a3d00463378001014602340098df507fa2acc35486a723b222ac41f87db002235a41db809508b6103c35a84ea812b39cc82084e1028900466fa8ed9117e41648b783eb1c950006046826d0002040c08980a3264a07ec08c83170d521a9c09580951c861ce4545849d1db2)))) (q (q (ReplayFast.packedGroup 6 0x27e2012c00b00222b3400e857d008200641a38001003e0c6453983f707122aec56780231d1241f401487430a5e36b44af8ef306d20dd405c8feb04023d3a011c4952959007600c800100160ddc0118a7307ee0094a56801d2079009618b800106321a9c354801f09ce125433b86610a62443402d402380320ddc1bc800b0022000400f83110046286416f82cf03d1008e00c83db00160ddc1bc83470022000434c801f0166008c2669233092a00b4020907f0c023e42011d4ad1d1240f42e7801d8ff227e200cc00b0d4e0004354801f0032022c00e83f9295a11fc74481630b4a028200ec01f00020064045800b0d4e1aa46fa8105004600946478de707de0c4400e40258b32008e082801f00020064045800b00221a9c3548df5004615fc3308a730972009423f83311a224c1422b840b228500961158929004a066404a81cc8047323c6f383ef050e08ac012401d8d320c5c1f1803702fe00940e28471091d0066005800100321a9c354801f1bea13941dd8319143231dc01a8ce30622122416786ab24fe104c4948a63069e16641094019892a002c13980b31156139c266801100021aa434c802d0cee01042988e8b20fe41e47a888dd0c4606944ea86d51f2100463538595003a00643548df5002214ac011403787d20242011d345264a155c33b86ef0cc60d3426140118016007c000801d011600dc7218019020a008c35486990a56155c3778717194e41f47a78367002100de00e86a9006e14c48cf403787360b4a00ec019020a000400586a9003e37d4455852b233e4d142ab937f0cc2266438b85870932007405a89a6803b007401b83691bcd00de494814314e62aac721401d990e357c1988929070a2baa00cc00b00021aa400f8019006e14ac8cf855726fe11bc1cd86fb073a161c24c861b1abe0cc400e40378032000400586a90d32007c6fa808b016614ac2c388ab0b26467c9a293250aae43941a6846f09860e6c9538a250021006600c8661233d0066005800107ee0c4435486290032390c12f80b308fe0fd42e0834709121a6400f8037171e18e42fe850112d200e4744907b1e9e3e3c8388623051a00fc3008493025a1f7c26687930b9e1fe404789c28073000400f8df5295a22ac25a84bd093206242dc8502806f390c27394ad00210066005847f0622000400f8df50116139450c8c77006a0b7c16780210b0e24a402685b3003100764948019a61e2b12008ce4320f641643008f8e8003000424a8011011a00043548019003a09b41de88ab1d62042200ec0190002007c008800b01ba37d413988ab264a4dfc4948a1f13de17cc8a888ec8033000400f802d0022002c04693591d62006406e937f251a04ac2f985e31de90066136816b021d0046353808d062e0004354801f1bea01fc03c81c10376070c24a85ff002249242a08c3b003237a40f8922926fe161c62086771abe47dc069827e8033000403c84950022492403f808d1bea4dfc675401180021aa424a801f038601fc0dd85ff011a070403c86a71bea02142dc932526fe28cc63f82f080031aa4008866f000237d4353801900ea22fa00cc00b0d4e023418b80110cde00040e181c1003e1af44a18df50ff201dc6db8c0304f634a401a80cf232e4b44204827d008607ac85d834702aa185c7b84011a6360002005c00b09320174005801d006e01140d693450b26004401c8595005a1a6418b848906621aa400c85b912360dcc9178e8f05b900e600f935b0a2600e430d809b03ee20fc27392491102150201bc05d003a004400f800b1bea019c78292810a2600e401b9229013607dc2738b95076e1224198822680cf002c00e801104e60cc411540458022007c18d401d801612540088331003e002c9af801106361a9c00e84e505be068c0768935062e02642728df5006a068c076935f04e6035c0fa850901bd007600f800b00224d7c016801d09ce011471e8db50a321474041842911564dfc2f989ab0ffa253a022c01f00220c6c00191352492007c016804100064d7c455883f049e27842f9811c803b002c662801180ba011400e80110016139c03386a90d16007c9ac92490a92097c44090dd00b6093c123910d0b8a0fda033c00b003e0174016801d008a37d406e806726b208242a480ed000636d405f80bd12a9019e00e800b09ce017402286a90d16007c4559345264a4dfc33b85491c1214c407680030dde16a41848aa480bb125400540558aee25a200ec0450022002c02a868b063201fc0e0852b003e06ec30d80d7016201e46fa86a90aae1dac61d9345264a00740c6820d02ca06ca02ac00b09ca4a1c008849500aa03b202cc5190a3a0bbc7dd4055803e37d418c81c100f2070c03f81bb0bfe37a4992937f115606cc92490b70cba116c1b480fa808b028c008c01f062237342a4846c8017025c29080cd0016000402286371d620044539805507c64a9415b4055802201142a48331019a1aa4758800b00021a9c04b805915d60fa402a4059801601142a483310c6e007c0088a731c7a025c066866f128e37b400085cf0a66145402c83131c92136c15b405996362b5c57a843105261e847204011808a152419880cd0d523ac404b866f128e18dc00580010d4e1a6402c8055020a0fa4552805d002101561fa883f01fa2f9402a8df502f20dfc03d896880b320fc07e8be50a92) (q (ReplayFast.packedGroup 6 0x8e0008057197237d418b91d508a6037450e83a70df9002e45580230d521a9c27780071bea1a642c987f900320004012866f12d2363c03d858d00ae05cc6db90d70c7e1dac2ea87d9033e37e4005860d09f653fa005c259126e01046988d3d1a7213446a1800b028241b2020c79720f50096000806c80471634011859300822774190800106da37d46e6890d0cf2126c01285151666214c3fc8019090e12147498059018e287437e8d8301d1016630f87688083008c36f803d8032334c01cc0311515008e2068013020e164c3fc801900021634011836d0dbe1b746e6939d1b8e19e40b685150936175401e80390aca37bc684841915c206ac02792a729d100f6009800100ae09dc9a9806b29ea03d201ccb33081a004c3fc80cb049a0a640d5913d0b6600c49538b9b14e5008e2c9840d0ff23734011847b121a07a44eb8cba804737342c987f900024e744ee8dc7121a01744eb8057061e121c3eb8cbb095200e45454019800200640118dcd007a325c6e3890d13ae022402b403d9bea0004011803d068e0064803858d1b9a277448680a91a7e325a011c599004632e401f84950119008e000909b068e163c01d80190ff2442401f8521002206ac04088550a9237d40318023030100666fa834700021aa40208083020a16342c985991b1e00648aa8c970cde198c5f48999005a016411581150bc60d644334059805a1aa4353800700023754188848503261a4c052846501da015602c865480830d24000909b007a16541a3858f000e091404685210566096c33782150d4e023c3f88947049e095402a8df508ba010490184cd02b60e7c033408f811e000484d803d0b2a0d1c2c78007048a023429082b3042a024422f8913008201d471d8c668123001c000824500aa0232047c001213600f42ca83470b1e001c122808d0a420acc12d866f042a00ec6fa8181011e05ac24a80ab00cd0156000803d092a0152047c00700822ca41408c66811b000401e8595042a426c016828f0a3a0772041c6a90d4e0d1c2d24081962223e2039c0010e4101c65058f51210241cc037c625029d01ae01a80e680cf4a9c013405d8d3a117a02dc6450c922b3202ac16b007e1da402b805181e60222022c001003101062f184951a8500fe018859900021c841a04037823e193a018c03100020b0401d82b5009e021c1d8816b0b32165439084951c2e499c02040318062004400082b5007e00da021c29f00dd010683f82c3203500fe01a804f031e0924043861f00260c1417f82f70eae164c040803f03d24b34455858d015a5204875403f80264d7c06a86e0806f00d415a804f031e021c30f8013060a0bfc17b875714161c8470b8b7d070e22ac01080ad26be372406a402187ae00842d68485096500c60188011006a00dc01cc331056900de96d804f006e063a018c011000200d415a804f0062063c27e8316806f0cbc18b4031806a4b6c027818f00260cbc18f4029884611ec00086791e0a358c08281f10e0100960a48d84804704d40f1923703a60b84092401f870e0e0c226931c803b1c8470b824516f900663328d8f10a500561b790cd13e9003e00a800f031d00460008056801b0404196853e80173bfc3008eb68003007c005800100220034190847f024e19e4139852b0a5e07a2006c01f00020c842458011001a022c02783e1273a1622006c01f1bea00440938001064212243fc8dcd001611fc494848b1d2619e42958c3b001a00746b480370031007621e809d17fd004600090070002007c008801d06360c8423f84890016022c19c833703820f8408885bf115a410417682f31f863bdc1818030803b000433c8001003e0c840088495067201c2008c011000219e200cc001003e0c8423f8ab31db210b415840118016390c5398001003e002c190847f0a5e06c2000c00b003e000400c80230022390c24a808a8023008c35386a90072017c00888ab09ce269c31e80548023002c00c803900be00dc0148127004619bc35380010d5237d4008892908fe0cc42908d69003a479c2f783f6803b13bc3cf93048023002c00c803900be00dc011866f003a004435380010d5237d40828529254e35a435a8d750d22160401283f70a3e039439e40398052002c09380230002007c6fa852f016a0312014c0230cde007400c80110002002c00f84950d5237d4045803702424a944e0866d020a380c2bc863d2a6e16446848b28804b0cc4182847f0002007c082827907320fda011c01900161a9c00086a90046390c0938025005200dc01f8317054612242a080730b6e00e201fc00b0032008c3548e43004a00fc17d8d130b1100fe0058019004600dc01486a91c86009409386a700021dac01c93250ce100e609092a7020a29840718928806f52c483d402980161aa401180191c8600948568d690736194a012c21909cd008e00e801900160044000801f1bea022c1dd83191432021405380b5062249fca6e80510601007600c80110002002c00f8df520fe348416280b51d15006600c800b002200043548df5003a04141ef802320f229cc779804105e600b481e866f260a479a011c019003a2aac37f834700221a640058023005a0104745907f09c2180a011c019003a1aa46fa82aa803b002c0088001159a00742be8041004a11fc0148023157500a65668dad0afa01040168a730a5e) (ReplayFast.packedGroup 6 0x14505802f001241d484186250026001a004c005005e282c31180090586001c80b901f0027067c4544009800a00bc5058071220a1f9c3e4800920ee407c408907c801301bc80b87f90012014c0d39070800b282c0238f511ea63d340218621274222c445c88610fd244140028d510aea4d6c2e58f48801f37d40078012801b003c0064035801e0942018cdf503c500b66fa815e805737d463f4029801e01f2013c00f0ed100966fa88788047003c4a14021801e34fa00dc00f0635001e003808a802717c48e180db23390046190800f8002015c003ccb90486004c091811b1972003c0038035101e081400885990dbe318c00540118e42001e0088cb900260144003803100b652b483d4011804200d465c805f0026006c007880f00ea063c026808902521dcc0088ad3126e0eaa010c05f00a2001c80e805b003700c40118cb90486047c09180350026003ca7a880f031e29ac03586830042006c10283a5096e2b341e88656804732e420680e1018a29aa00dca6b000e004c1d99171061e113400d4021881a3e9200dca7f1536236c55b4007800e00c4565400d8006003200bc40721de101c09f400980623bcc01f8ea100363be43128c790fc21e64004819f034e06947678e1900423bdc08b8ee6801300fc7508ef300363be40188c790fce1f246648b730012054c3f288970fbe20ec31280170002000c7678709078a181c36982650f06110c3078dcd04c63bb44d984f4803700fc75080011d9e0d6c00d803100463bcc0d380011d9d008e97886231ded008607784e50485006e096858d1de100660018678802f052c6a840118d2a1e72001c017092a00b400c8017092a004401d80071bea000400d867726fe22ac06c84e70b2602d450c80ed000643e402a401b8032005c24a8599002200ec0038df5000219dc9bf924901b203b400d84fd082a139c30f8085083e119a00dc0071bea006400b849524924dfc2cc86a90d4e13bc01d80010412010496683710932139c11680ff00ca196200cc6a90d4e005c24a80110076001c6fa8001004a006403c807f034603b4001828100b235ec8f8817108fa0824060937f00420edc00d832f085d006603980230032009435486a7002e1254008803b000e37d400080350346009c12581f51aea14240a884970a2e146470783cf108a155c2ca85f30c3619dc3b58039042e16aa011c017092a00b200cc0250d4e005c24a80110076001c6fa800100e6008c18880b518ee286401a8ce324fe43e4076824b0032000a012c0170076139a011c017092a001c0398011007637d433b80d90125005e00880071bea00040128d8f0052008c0138017249e00ac5c9876900ae1f6c496804f010e0f4c019832f19e5008e0008df5004a363c35486a70076008c2a5825503c60afc95340238002015c011852b0ff200040038df5004a363c00886a900761a9c0148db71bea16f43b487db1bf20b1c32a402b800e0f043ed40298002001c6fa80251b1e004401d87f911562f94695924f0052133c26d8eeb20161c24832859900160bcc96683508053004401d8001000e41646db8035126e0182011c0110616005e01d86a70a9637d400081e300021f62008c03b00222f94290803b002237d406c8676802300ec0038df50002004401e805d00521bfc082878b1b1e01142e491550de219bc3318063005a16642c980230b1a099ca298be9002e06d4033901d1ea63bdc835907f20ea0d6c01540679aa237dc6378cfd1f4a030c1ad8e77017a3a82032c0c118ee14141db406389520ad2012c66f004900a602e80110076001c0008063092a4d149bf8697006a16642c9802324924b340ae81e922f24d7c9a4834500d232845fe8deb1aea2074014949d08824c3a014c001004e3efc176802880c700f45fc8001002200f402e86a90d4e1694032805f000e262458a8bc500c62faa032c00706221da412e837101760ad4559405d80021c8470b805c80c709ac6ee91b5219501760188acc807b017400080071bea00ec2668011263619bc6c7803f007201dc60180350d4e1aa46db847d007a25a486b87d91962166c96680850096185a02ec001000e133400880770ff237e43b4405386b607e44618c78807b37d4496884717c100ee000807500ad006614589370caa378c38284d2801b3734a119007166634fca828679093624346fa8d99032a14ac00680530a46214c3fc801910861664966800a801b401c3fc8dcd1bea19e4a11852b08da00343f840199b9a243433c852b003200ec24d846d028e166a01dcdf5007604ec6cc846c803319e424a803d0072006400091090a42017466982e302b603c402b405d807200f40b880010ed100f601c8001000e32e4884803f0a422c4447c81ab00ad00e600080410706006401c803d115600442728be5003a125402cc06501d900f601c803d0a42001c00080410706006400e82e3107e43343b4403d800e00040208383003200b400e8b690ab625ca01ccdcd000201041c180191b8e2434803803d13ae32ec01c403da00e0004020838300790106005900700471aa4353800b197237d400c8001092a00b402b80750b26068c2c68023020a1de46c791550c162fa42548b6b09f60b540018ef48047002c24a800100ae01d42c68cb9006a030435386a909de37d4455937f264a19dc370853106fa008c1888209076d))) (q (ReplayFast.packedGroup 3 0x8cc204802d0011002e014802f000a000c486845f08ba00344ee8487090a0004005801316fa085400b813726f2102c00a81c906c2352c01b8033004a0084061400b805e0014001890d08be117400680190a56002a006c485000600043eb88530ce60054230824f1a3a006a005c003000227740098b2c800b00340178001000a002c70b4005805e0014005c37106f6002a002c0010e42008c0008019004e007c00240278002004401340058a560012008c003065e004200fc0030002007c008402f80060044000804b004d00a6295801880472b3416082b50046013c01440139c1e0ccc84787092111002663281be800b) (q (ReplayFast.packedGroup 2 0x422f845d090a00344ee8009002a002c010801c801700bc002845f090a000c486800100120054005802908ba00344ee8019237600d400e4009805e0014001890d08be11742428001002200cc0048031009206f4027802a8013002c014802f000a000c486845f08ba00344ee84850002008400e8e1726f2) (ReplayFast.packedGroup 1 0x8003200d00060008057000e00bc00c8001000a05ac30f800e800b0014001890d005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38664 : (runProg 6 (evenMask 217) (s38664,get4 s38664 0) p38664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h48 h84 h86 h88 h98 h104 h106 h108 h112 h116 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u98 Z2573 98) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R Z7638 u108 108),(R u1 Z3 1)⟩,⟨Z695,(R Z5059 u84 84),Z695,Z695⟩,⟨Z1470,Z5794,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6692 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z185,Z3739,(R Z7829 u104 104),Z185⟩,⟨(R u18 Z875 18),(R (R (R Z5218 u48 48) u84 84) u112 112),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1644,Z6031,Z1644,Z1644⟩,⟨(R u63 Z2820 63),Z6852,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4218 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 Z1158 88),(R Z5353 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1906,(R Z6266 u104 104),Z1906,Z1906⟩,⟨Z3073,(R Z7031 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4855 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1337,Z5587,Z1337,Z1337⟩,⟨(R u106 Z2116 106),Z6519,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3266 63),(R Z7340 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3589,(R Z7673 u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨Z717,(R (R Z5087 u86 86) u126 126),Z717,Z717⟩,⟨Z1499,Z5855,Z1499,Z1499⟩,⟨(R u49 Z2543 49),Z6732,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z940 u17 17),(R (R Z5257 u84 84) u126 126),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1770,(R Z6082 u108 108),Z1770,Z1770⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6894 u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4454 u48 48) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5389 u86 86) u126 126),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6306,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7102 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z576,(R (R Z4917 u48 48) u112 112),Z576,Z576⟩,⟨Z1382,(R (R Z5643 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2211,Z6588,Z2211,Z2211⟩,⟨Z3326,Z7422,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,(R (R Z7715 u104 104) u116 116),(R u1 Z92 1)⟩,⟨(R u15 Z741 15),Z5151,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1515,Z5955,Z1515,Z1515⟩,⟨Z2655,Z6771,Z2655,Z2655⟩⟩,⟨⟨Z268,Z3860,Z268,Z268⟩,⟨(R u18 Z984 18),(R Z5290 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1810,Z6136,Z1810,Z1810⟩,⟨(R u113 Z2955 113),(R Z6941 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4710 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1285,(R Z5463 u126 126),Z1285,Z1285⟩,⟨Z2015,(R Z6430 u108 108),Z2015,Z2015⟩,⟨Z3190,Z7124,Z3190,Z3190⟩⟩,⟨⟨Z605,(R Z4941 u86 86),Z605,Z605⟩,⟨Z1403,(R (R Z5703 u48 48) u112 112),Z1403,Z1403⟩,⟨Z2262,Z6628,Z2262,Z2262⟩,⟨Z3399,(R Z7470 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z148,Z3697,(R Z7787 u108 108),Z148⟩,⟨(R u15 Z759 15),Z5190,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1553,(R Z6003 u104 104),Z1553,Z1553⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6815 u116 116),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z299 u86 86),Z3883,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1069,(R Z5329 u86 86),Z1069,Z1069⟩,⟨Z1838,Z6166,Z1838,Z1838⟩,⟨(R (R Z3013 u114 114) u126 126),Z6988,(R (R Z3013 u114 114) u126 126),(R (R Z3013 u114 114) u126 126)⟩⟩,⟨⟨Z491,(R Z4785 u86 86),Z491,Z491⟩,⟨(R u18 Z1305 18),Z5536,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2051 u48 48),Z6472,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u127 Z3248 127),Z7294,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5002,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1426,Z5756,Z1426,Z1426⟩,⟨Z2356,Z6659,Z2356,Z2356⟩,⟨Z3489,Z7584,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R Z7655 u108 108),(R u1 Z12 1)⟩,⟨Z705,(R Z5064 u84 84),Z705,Z705⟩,⟨Z1479,(R (R Z5807 u48 48) u112 112),Z1479,Z1479⟩,⟨(R u49 Z2514 49),(R Z6707 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3749,(R (R Z7843 u108 108) u116 116),(R Z191 u84 84)⟩,⟨(R u18 (R Z886 u17 17) 18),(R Z5226 u84 84),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u88 Z1649 88),Z6052,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2840 127),(R (R Z6864 u104 104) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z366,(R (R (R Z4239 u48 48) u84 84) u112 112),Z366,Z366⟩,⟨(R u88 Z1165 88),(R Z5363 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1917,Z6272,Z1917,Z1917⟩,⟨Z3087,Z7057,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4864 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1341,(R (R Z5604 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u106 Z2168 106),Z6531,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3273 63),Z7349,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3595,(R Z7682 u116 116),(R u18 (R u1 Z38 1) 18)⟩,⟨Z721,(R (R Z5111 u48 48) u112 112),Z721,Z721⟩,⟨Z1503,(R (R Z5863 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2595 49),Z6737,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z962,(R (R (R Z5264 u48 48) u84 84) u112 112),Z962,Z962⟩,⟨Z1785,Z6088,Z1785,Z1785⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6919,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4498 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1248,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1248,Z1248⟩,⟨(R u118 Z1960 118),(R Z6331 u108 108),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u63 Z3127 63),Z7109,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z585,(R Z4925 u84 84),Z585,Z585⟩,⟨Z1390,Z5653,Z1390,Z1390⟩,⟨Z2229,Z6600,Z2229,Z2229⟩,⟨Z3351,(R Z7431 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z113,Z3661,(R Z7720 u116 116),Z113⟩,⟨(R u79 Z745 79),(R Z5156 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1519,Z5966,Z1519,Z1519⟩,⟨Z2666,(R Z6776 u116 116),Z2666,Z2666⟩⟩,⟨⟨Z275,Z3864,Z275,Z275⟩,⟨(R Z995 u24 24),(R Z5305 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1815 u97 97),(R Z6144 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2965,(R Z6968 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z455,Z4737,Z455,Z455⟩,⟨(R u18 Z1290 18),(R (R Z5484 u48 48) u112 112),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2027 u104 104),Z6435,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3201 u54 54),(R Z7145 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4949 u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1407,(R Z5716 u126 126),Z1407,Z1407⟩,⟨Z2295,(R (R Z6635 u104 104) u108 108),Z2295,Z2295⟩,⟨Z3418,(R Z7479 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z160,Z3704,(R Z7799 u104 104),Z160⟩,⟨(R u15 Z764 15),(R (R Z5197 u84 84) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6010 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),(R Z6824 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4046 u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1074 u86 86),(R Z5334 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1871,Z6235,Z1871,Z1871⟩,⟨(R u63 Z3037 63),(R Z7004 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z497,(R (R Z4798 u86 86) u126 126),Z497,Z497⟩,⟨Z1315,(R (R Z5547 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,⟨(R u127 Z3252 127),Z7299,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5015,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1433,Z5763,Z1433,Z1433⟩,⟨(R (R Z2370 u42 42) u48 48),Z6671,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3496,Z7611,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,Z7663,(R u65 Z21 65)⟩,⟨Z709,(R Z5070 u84 84),Z709,Z709⟩,⟨Z1483,Z5823,Z1483,Z1483⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6716,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3767,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z917,(R Z5236 u84 84),Z917,Z917⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6067,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2849 127),(R Z6871 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4258 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u88 Z1217 88),(R (R Z5372 u86 86) u126 126),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z1922 u97 97),Z6280,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z3095,Z7070,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4872 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1366,Z5612,Z1366,Z1366⟩,⟨(R u106 Z2172 106),(R Z6575 u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7379 u104 104),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R Z7700 u108 108),(R u65 Z62 65)⟩,⟨(R u15 Z727 15),Z5129,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1507,(R (R Z5869 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u49 Z2606 49),(R Z6743 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z250,Z3842,Z250,Z250⟩,⟨(R Z966 u84 84),(R Z5269 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1789,Z6100,Z1789,Z1789⟩,⟨(R u49 Z2929 49),Z6924,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4550 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1264,(R Z5415 u86 86),Z1264,Z1264⟩,⟨(R u118 Z1970 118),Z6348,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u63 Z3140 63),Z7114,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z589,(R Z4929 u84 84),Z589,Z589⟩,⟨Z1395,(R Z5662 u126 126),Z1395,Z1395⟩,⟨(R Z2236 u108 108),Z6608,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3372,(R Z7439 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R Z7727 u116 116),(R u65 Z118 65)⟩,⟨(R u79 Z749 79),Z5167,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1532,Z5980,Z1532,Z1532⟩,⟨Z2670,Z6782,Z2670,Z2670⟩⟩,⟨⟨Z286,Z3874,Z286,Z286⟩,⟨Z1031,(R (R Z5311 u84 84) u126 126),Z1031,Z1031⟩,⟨Z1824,(R Z6151 u108 108),Z1824,Z1824⟩,⟨(R Z2988 u42 42),(R Z6977 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),Z4758,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1295,Z5511,Z1295,Z1295⟩,⟨Z2034,Z6447,Z2034,Z2034⟩,⟨(R u63 Z3235 63),(R Z7154 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,Z4973,Z618,Z618⟩,⟨Z1411,(R (R Z5739 u48 48) u112 112),Z1411,Z1411⟩,⟨Z2321,(R (R Z6642 u104 104) u116 116),Z2321,Z2321⟩,⟨Z3437,Z7570,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z166,Z3722,(R (R Z7818 u104 104) u108 108),Z166⟩,⟨(R u79 Z787 79),(R (R Z5202 u84 84) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6016,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R u118 (R Z2800 u114 114) 118) u126 126),Z6830,(R (R u118 (R Z2800 u114 114) 118) u126 126),(R (R u118 (R Z2800 u114 114) 118) u126 126)⟩⟩,⟨⟨(R u15 Z320 15),Z4138,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1084,(R Z5340 u86 86),Z1084,Z1084⟩,⟨Z1893,Z6246,Z1893,Z1893⟩,⟨(R u127 Z3051 127),(R Z7016 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4821,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1321,(R (R Z5562 u48 48) u112 112),Z1321,Z1321⟩,⟨(R Z2105 u42 42),Z6491,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3256 127),Z7303,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z676,Z5027,Z676,Z676⟩,⟨(R Z1442 u84 84),Z5777,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u106 Z2392 106),(R Z6676 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3506,(R Z7623 u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R (R Z7668 u104 104) u108 108),(R u65 Z26 65)⟩,⟨Z713,(R Z5077 u86 86),Z713,Z713⟩,⟨Z1494,(R (R Z5832 u48 48) u112 112),Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R Z6724 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z927,(R Z5247 u84 84),Z927,Z927⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z6075 u104 104),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2859,(R Z6882 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z382 88),Z4370,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5380 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1928,Z6290,Z1928,Z1928⟩,⟨Z3110,Z7095,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4898 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1375,(R (R Z5621 u48 48) u112 112),Z1375,Z1375⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6582 u108 108),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3320,(R (R Z7389 u108 108) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3620,(R Z7707 u108 108),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u15 Z732 15),Z5139,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1511,Z5891,Z1511,Z1511⟩,⟨(R u113 Z2634 113),Z6764,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3849,Z261,Z261⟩,⟨(R u18 Z974 18),(R Z5277 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1798,Z6120,Z1798,Z1798⟩,⟨(R u113 Z2946 113),(R Z6929 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4630,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1273,Z5443,Z1273,Z1273⟩,⟨Z1989,Z6416,Z1989,Z1989⟩,⟨(R u127 Z3165 127),Z7120,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z594,(R (R Z4936 u84 84) u126 126),Z594,Z594⟩,⟨Z1399,(R Z5679 u126 126),Z1399,Z1399⟩,⟨Z2241,Z6615,Z2241,Z2241⟩,⟨Z3392,(R Z7458 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R (R Z7777 u104 104) u108 108),(R u65 Z129 65)⟩,⟨(R u79 Z753 79),Z5185,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1549 u126 126),Z5995,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨Z2700,(R Z6788 u108 108),Z2700,Z2700⟩⟩,⟨⟨Z295,Z3879,Z295,Z295⟩,⟨(R Z1049 u17 17),(R (R (R Z5323 u48 48) u86 86) u112 112),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1828,Z6156,Z1828,Z1828⟩,⟨(R u106 Z2994 106),Z6983,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4770 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u18 Z1299 18),Z5522,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2042,Z6460,Z2042,Z2042⟩,⟨(R u63 Z3241 63),(R (R Z7164 u108 108) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4982,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1420,(R (R (R Z5749 u48 48) u112 112) u126 126),Z1420,Z1420⟩,⟨Z2344,(R Z6652 u104 104),Z2344,Z2344⟩,⟨Z3463,(R Z7575 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z176,Z3729,(R (R Z7823 u104 104) u108 108),Z176⟩,⟨(R Z810 u112 112),(R (R (R Z5207 u84 84) u86 86) u126 126),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1629,Z6025,Z1629,Z1629⟩,⟨(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u126 126),(R Z6836 u116 116),(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u126 126),(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4186 u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1150 u24 24),(R Z5349 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1899,Z6258,Z1899,Z1899⟩,⟨(R u127 Z3062 127),(R Z7021 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4838,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1330,(R Z5580 u126 126),Z1330,Z1330⟩,⟨(R u106 Z2110 106),(R Z6514 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3260 127),Z7332,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,(R (R Z5051 u48 48) u112 112),Z689,Z689⟩,⟨(R Z1446 u84 84),(R (R (R Z5785 u48 48) u112 112) u126 126),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6686 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3521,Z7629,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,Z7639,(R u1 Z4 1)⟩,⟨Z702,(R Z5061 u84 84),Z702,Z702⟩,⟨Z1471,Z5802,Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z6699,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3742,(R (R Z7831 u104 104) u116 116),(R Z188 u84 84)⟩,⟨(R u18 Z876 18),(R Z5223 u84 84),(R u18 Z876 18),(R u18 Z876 18)⟩,⟨Z1645,Z6032,Z1645,Z1645⟩,⟨(R u63 Z2826 63),(R Z6858 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4230 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 Z1159 88),(R Z5354 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1911,(R Z6267 u104 104),Z1911,Z1911⟩,⟨Z3082,(R Z7035 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z519 15),(R Z4858 u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1338 u82 82),(R (R Z5594 u48 48) u112 112),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2121,Z6520,Z2121,Z2121⟩,⟨(R u63 Z3268 63),Z7342,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R Z7678 u108 108),Z35⟩,⟨Z718,Z5103,Z718,Z718⟩,⟨Z1500,(R (R Z5857 u48 48) u112 112),Z1500,Z1500⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6733,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z941 u17 17),(R Z5258 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1773,(R Z6083 u108 108),Z1773,Z1773⟩,⟨(R Z2884 u24 24),(R Z6896 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4466 u126 126),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1235,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1235,Z1235⟩,⟨(R u98 Z1957 98),Z6316,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7104 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z579,(R (R Z4921 u84 84) u86 86),Z579,Z579⟩,⟨Z1387,(R (R Z5647 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2212,(R Z6591 u116 116),Z2212,Z2212⟩,⟨Z3327,Z7423,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R Z7717 u104 104),(R u1 Z101 1)⟩,⟨(R u79 Z742 79),(R (R Z5153 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1516,Z5956,Z1516,Z1516⟩,⟨Z2658,(R Z6772 u104 104),Z2658,Z2658⟩⟩,⟨⟨Z269,Z3861,Z269,Z269⟩,⟨(R u18 Z985 18),(R (R (R Z5299 u48 48) u84 84) u112 112),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z1812 u97 97),Z6139,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2956 113),Z6942,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4714 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1286,Z5464,Z1286,Z1286⟩,⟨Z2016,(R Z6431 u108 108),Z2016,Z2016⟩,⟨Z3196,(R Z7125 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z608,(R Z4942 u86 86),Z608,Z608⟩,⟨Z1404,(R (R (R Z5704 u48 48) u112 112) u126 126),Z1404,Z1404⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6631 u104 104),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3412,(R (R Z7471 u104 104) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z152,Z3699,(R (R Z7788 u108 108) u116 116),Z152⟩,⟨(R u15 Z760 15),(R (R Z5194 u84 84) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6004 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6817,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R Z1070 u86 86),(R Z5330 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1843,Z6167,Z1843,Z1843⟩,⟨Z3018,(R Z6989 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z492 106),(R Z4787 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u18 Z1306 18),(R (R Z5538 u48 48) u112 112),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2052 u48 48),(R Z6474 u108 108),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 Z3249 127),Z7295,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5008 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1427,(R (R Z5757 u48 48) u112 112),Z1427,Z1427⟩,⟨Z2357,Z6660,Z2357,Z2357⟩,⟨Z3491,(R Z7585 u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3553,(R Z7657 u116 116),(R (R u1 Z18 1) u17 17)⟩,⟨Z706,(R Z5065 u84 84),Z706,Z706⟩,⟨Z1480,(R (R Z5811 u48 48) u112 112),Z1480,Z1480⟩,⟨(R u49 Z2515 49),(R Z6708 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3756,(R Z7845 u108 108),(R Z192 u84 84)⟩,⟨(R u18 (R Z887 u17 17) 18),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u88 Z1650 88),Z6054,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2841 127),(R Z6865 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z368,(R Z4246 u84 84),Z368,Z368⟩,⟨Z1171,(R Z5364 u86 86),Z1171,Z1171⟩,⟨(R Z1918 u97 97),(R Z6274 u108 108),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z3091,(R Z7061 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z539 79),Z4865,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1343,Z5606,Z1343,Z1343⟩,⟨(R u106 Z2169 106),Z6532,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3295 127),(R Z7350 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,Z7684,(R u1 Z40 1)⟩,⟨Z722,(R Z5114 u126 126),Z722,Z722⟩,⟨Z1504,(R (R Z5864 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2596 49),Z6739,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z963,(R Z5266 u84 84),Z963,Z963⟩,⟨Z1786,(R Z6090 u116 116),Z1786,Z1786⟩,⟨Z2912,Z6920,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),(R Z4510 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1259 u17 17),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z6332 u108 108),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u63 Z3128 63),Z7110,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,(R Z4926 u84 84),Z586,Z586⟩,⟨Z1392,Z5654,Z1392,Z1392⟩,⟨Z2230,(R Z6603 u104 104),Z2230,Z2230⟩,⟨Z3352,Z7433,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R Z7723 u108 108),(R u65 Z115 65)⟩,⟨(R u79 Z746 79),Z5159,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1520,Z5968,Z1520,Z1520⟩,⟨Z2667,Z6778,Z2667,Z2667⟩⟩,⟨⟨Z277,Z3866,Z277,Z277⟩,⟨Z1023,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1023,Z1023⟩,⟨(R Z1817 u97 97),Z6147,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2966,Z6970,Z2966,Z2966⟩⟩,⟨⟨Z459,Z4742,Z459,Z459⟩,⟨Z1291,(R (R Z5495 u48 48) u112 112),Z1291,Z1291⟩,⟨(R Z2028 u104 104),Z6436,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3203 u54 54),Z7151,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4950 u86 86),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1408,(R (R Z5721 u48 48) u112 112),Z1408,Z1408⟩,⟨Z2300,(R (R Z6636 u104 104) u108 108),Z2300,Z2300⟩,⟨Z3420,(R (R Z7480 u108 108) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z161,Z3706,(R (R Z7800 u104 104) u116 116),Z161⟩,⟨(R u15 Z766 15),(R (R Z5198 u84 84) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6011 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),Z6825,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4054 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1075,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1075,Z1075⟩,⟨Z1873,Z6236,Z1873,Z1873⟩,⟨(R u127 Z3045 127),(R Z7006 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4809 u48 48) u112 112),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1317,Z5548,Z1317,Z1317⟩,⟨Z2095,(R Z6482 u116 116),Z2095,Z2095⟩,⟨(R u127 Z3253 127),(R Z7300 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5017 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1436,(R (R Z5764 u48 48) u112 112),Z1436,Z1436⟩,⟨(R u106 Z2379 106),Z6672,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3498,(R (R Z7613 u104 104) u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z7664 u116 116),(R u65 Z22 65)⟩,⟨Z710,(R Z5071 u84 84),Z710,Z710⟩,⟨Z1490,(R (R Z5824 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z6719,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3771,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z922,(R Z5237 u84 84),Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6068,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2850 127),(R Z6874 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4270 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u88 Z1218 88),(R Z5374 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z1923 u97 97),(R Z6282 u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z3096,Z7071,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4879 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1369,(R (R Z5613 u48 48) u112 112),Z1369,Z1369⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z6576 u104 104),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3317,(R (R Z7380 u104 104) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,Z7701,(R u65 Z63 65)⟩,⟨(R u15 Z728 15),(R (R Z5134 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1508,(R (R (R Z5870 u48 48) u112 112) u126 126),Z1508,Z1508⟩,⟨(R u49 Z2610 49),Z6744,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z255,Z3843,Z255,Z255⟩,⟨(R Z967 u84 84),(R (R (R Z5273 u48 48) u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1791,Z6106,Z1791,Z1791⟩,⟨(R u49 Z2932 49),(R Z6925 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4551 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1265,Z5418,Z1265,Z1265⟩,⟨Z1977,Z6404,Z1977,Z1977⟩,⟨(R u127 Z3162 127),(R Z7115 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z590,(R Z4932 u84 84),Z590,Z590⟩,⟨Z1396,(R (R Z5668 u48 48) u112 112),Z1396,Z1396⟩,⟨(R Z2237 u108 108),(R Z6610 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3375,Z7440,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,Z7729,(R u65 Z126 65)⟩,⟨(R u79 Z750 79),(R (R Z5168 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1538,Z5982,Z1538,Z1538⟩,⟨Z2671,Z6784,Z2671,Z2671⟩⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨Z1032,(R (R Z5312 u84 84) u126 126),Z1032,Z1032⟩,⟨Z1825,(R Z6152 u108 108),Z1825,Z1825⟩,⟨(R Z2989 u42 42),Z6978,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z482 u42 42),Z4762,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u18 Z1296 18),Z5515,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2036,Z6448,Z2036,Z2036⟩,⟨(R u63 Z3237 63),(R (R Z7155 u104 104) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4975 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1412,(R (R Z5743 u48 48) u112 112),Z1412,Z1412⟩,⟨Z2326,(R (R Z6643 u104 104) u116 116),Z2326,Z2326⟩,⟨Z3456,(R Z7571 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z167,Z3725,(R Z7819 u104 104),Z167⟩,⟨(R u79 Z789 79),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1606,(R Z6018 u116 116),Z1606,Z1606⟩,⟨(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u126 126),(R Z6832 u104 104),(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u126 126),(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u126 126)⟩⟩,⟨⟨(R u79 Z328 79),Z4146,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u18 Z1093 18),(R Z5341 u86 86),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1894,Z6248,Z1894,Z1894⟩,⟨(R u127 Z3056 127),(R (R Z7017 u104 104) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z502,(R (R Z4822 u48 48) u112 112),Z502,Z502⟩,⟨Z1324,(R Z5565 u126 126),Z1324,Z1324⟩,⟨(R Z2107 u42 42),Z6492,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3257 127),(R Z7304 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z681,(R (R Z5032 u48 48) u112 112),Z681,Z681⟩,⟨Z1443,(R (R Z5779 u48 48) u112 112),Z1443,Z1443⟩,⟨(R (R Z2398 u112 112) u126 126),(R (R Z6678 u108 108) u116 116),(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,⟨Z3510,(R (R Z7624 u108 108) u116 116),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,(R Z7669 u104 104),(R u65 Z28 65)⟩,⟨Z714,(R Z5078 u86 86),Z714,Z714⟩,⟨Z1495,(R (R Z5833 u48 48) u112 112),Z1495,Z1495⟩,⟨(R u113 Z2536 113),(R Z6726 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z936,(R Z5248 u84 84),Z936,Z936⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z6076 u104 104),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2876,Z6885,Z2876,Z2876⟩⟩,⟨⟨(R u88 Z385 88),Z4374,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5381 u86 86) u126 126),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1933,Z6292,Z1933,Z1933⟩,⟨(R (R Z3118 u108 108) u116 116),Z7096,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4899 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1376,Z5623,Z1376,Z1376⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6583 u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3321,(R Z7392 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3642,(R Z7712 u104 104),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u15 Z734 15),(R (R Z5144 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1512,Z5911,Z1512,Z1512⟩,⟨(R u113 Z2635 113),Z6767,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,⟨Z978,(R (R (R Z5281 u48 48) u84 84) u112 112),Z978,Z978⟩,⟨Z1799,Z6124,Z1799,Z1799⟩,⟨(R u113 Z2947 113),Z6931,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4634 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1274,(R (R Z5450 u48 48) u112 112),Z1274,Z1274⟩,⟨Z1990,Z6420,Z1990,Z1990⟩,⟨(R u127 Z3166 127),(R Z7121 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z599,(R Z4937 u86 86),Z599,Z599⟩,⟨Z1400,(R (R Z5683 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2250,Z6616,Z2250,Z2250⟩,⟨Z3394,Z7464,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R Z7778 u104 104),(R u65 Z130 65)⟩,⟨(R u79 Z754 79),(R (R Z5187 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1550 u86 86) u126 126),Z5996,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2712 49),Z6789,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3880,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1063,(R Z5324 u86 86),Z1063,Z1063⟩,⟨Z1835,(R Z6158 u116 116),Z1835,Z1835⟩,⟨Z2995,Z6984,Z2995,Z2995⟩⟩,⟨⟨Z486,(R Z4774 u84 84),Z486,Z486⟩,⟨(R u18 Z1302 18),(R (R Z5528 u48 48) u112 112),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2043,Z6464,Z2043,Z2043⟩,⟨(R u63 Z3242 63),(R Z7166 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4987 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1421,(R Z5752 u126 126),Z1421,Z1421⟩,⟨Z2345,(R Z6654 u108 108),Z2345,Z2345⟩,⟨Z3465,Z7577,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z178,Z3730,(R (R (R Z7824 u104 104) u108 108) u116 116),Z178⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5208 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1630 u24 24),Z6026,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2806,Z6838,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),(R Z4198 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1153 u24 24),(R Z5350 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1900,Z6260,Z1900,Z1900⟩,⟨(R u127 Z3063 127),(R Z7024 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z506,(R (R Z4845 u48 48) u112 112),Z506,Z506⟩,⟨Z1333,(R (R Z5581 u48 48) u112 112),Z1333,Z1333⟩,⟨(R u106 Z2112 106),(R Z6515 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3261 127),(R Z7336 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z690,(R (R Z5052 u48 48) u112 112),Z690,Z690⟩,⟨Z1447,Z5790,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6687 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3524,(R Z7631 u116 116),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R Z7640 u116 116),(R u1 Z5 1)⟩,⟨Z703,(R Z5062 u84 84),Z703,Z703⟩,⟨Z1473,(R (R Z5803 u48 48) u112 112),Z1473,Z1473⟩,⟨(R u49 Z2510 49),Z6700,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z189,Z3745,(R Z7833 u108 108),Z189⟩,⟨(R u18 Z877 18),(R Z5224 u84 84),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R u88 Z1646 88),Z6038,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 Z2834 127),(R Z6860 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,(R Z4234 u84 84),Z349,Z349⟩,⟨(R u88 Z1161 88),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1912,(R Z6268 u104 104),Z1912,Z1912⟩,⟨Z3085,Z7053,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z524 15),Z4859,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1339 u82 82),(R Z5597 u126 126),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2135 u97 97),(R Z6522 u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3269 63),(R Z7346 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R (R Z7679 u108 108) u116 116),(R u1 Z36 1)⟩,⟨Z719,Z5104,Z719,Z719⟩,⟨Z1501,(R (R Z5858 u48 48) u112 112),Z1501,Z1501⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6735,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z960,(R Z5259 u84 84),Z960,Z960⟩,⟨Z1782,(R Z6084 u108 108),Z1782,Z1782⟩,⟨(R (R Z2885 u24 24) u54 54),Z6900,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R Z401 u104 104),Z4470,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1236,(R Z5394 u86 86),Z1236,Z1236⟩,⟨(R u118 Z1958 118),(R Z6323 u104 104),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7106,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z580,(R Z4923 u84 84),Z580,Z580⟩,⟨Z1388,(R (R Z5648 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2214,(R Z6592 u116 116),Z2214,Z2214⟩,⟨Z3328,(R Z7427 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R Z7718 u108 108),(R u1 Z103 1)⟩,⟨(R u79 Z743 79),Z5154,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1517,Z5959,Z1517,Z1517⟩,⟨Z2664,(R Z6774 u108 108),Z2664,Z2664⟩⟩,⟨⟨Z270,Z3862,Z270,Z270⟩,⟨(R u18 Z986 18),(R Z5301 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z1813 u97 97),Z6140,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2958 113),(R Z6943 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4718 u48 48) u112 112) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1287,(R (R Z5469 u48 48) u112 112),Z1287,Z1287⟩,⟨(R Z2024 u104 104),(R Z6432 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3199 u54 54),Z7127,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z612,(R Z4944 u86 86),Z612,Z612⟩,⟨Z1405,(R (R Z5713 u48 48) u112 112),Z1405,Z1405⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6632 u104 104),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3415,(R Z7473 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z158,Z3701,(R Z7795 u116 116),Z158⟩,⟨(R u15 Z761 15),(R (R Z5195 u84 84) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6007,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6818,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4034 u48 48) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1071 u86 86),(R Z5331 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u98 Z1848 98),Z6168,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u63 Z3024 63),Z6991,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4789 u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1307,(R Z5541 u126 126),Z1307,Z1307⟩,⟨Z2053,(R Z6475 u108 108),Z2053,Z2053⟩,⟨(R u127 Z3250 127),Z7296,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5010,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1430,Z5759,Z1430,Z1430⟩,⟨Z2358,(R Z6663 u116 116),Z2358,Z2358⟩,⟨Z3493,Z7587,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R Z7660 u104 104),(R u65 Z19 65)⟩,⟨Z707,(R Z5067 u84 84),Z707,Z707⟩,⟨Z1481,(R (R Z5812 u48 48) u112 112),Z1481,Z1481⟩,⟨(R u49 Z2516 49),Z6713,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3763,(R (R Z7847 u108 108) u116 116),(R Z193 u84 84)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z5232 u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1655,Z6056,Z1655,Z1655⟩,⟨(R u127 Z2846 127),(R (R Z6866 u104 104) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4247 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1181,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1181,Z1181⟩,⟨(R Z1919 u97 97),(R Z6276 u108 108),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z3093,Z7067,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z543 79),Z4866,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1356,(R Z5607 u126 126),Z1356,Z1356⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6571,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u127 Z3297 127),(R Z7363 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3614,(R Z7686 u116 116),(R u18 (R u1 Z41 1) 18)⟩,⟨Z723,Z5127,Z723,Z723⟩,⟨Z1505,(R (R (R Z5865 u48 48) u112 112) u126 126),Z1505,Z1505⟩,⟨(R u49 Z2597 49),Z6740,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z244,Z3831,Z244,Z244⟩,⟨(R Z964 u84 84),(R (R Z5267 u84 84) u126 126),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1787,(R Z6092 u116 116),Z1787,Z1787⟩,⟨(R u49 Z2920 49),Z6921,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4538 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1260 u17 17),(R (R (R Z5413 u48 48) u86 86) u112 112),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u98 Z1968 98),Z6336,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u63 Z3137 63),(R Z7111 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z587,(R Z4927 u84 84),Z587,Z587⟩,⟨Z1393,(R (R Z5659 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2231,(R Z6604 u104 104),Z2231,Z2231⟩,⟨Z3357,Z7436,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R (R Z7724 u108 108) u116 116),(R u65 Z116 65)⟩,⟨(R u79 Z747 79),Z5160,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1527,Z5970,Z1527,Z1527⟩,⟨Z2668,Z6780,Z2668,Z2668⟩⟩,⟨⟨Z282,Z3868,Z282,Z282⟩,⟨Z1025,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1025,Z1025⟩,⟨Z1818,Z6148,Z1818,Z1818⟩,⟨Z2978,Z6971,Z2978,Z2978⟩⟩,⟨⟨Z471,(R (R Z4747 u48 48) u112 112),Z471,Z471⟩,⟨Z1292,(R (R Z5504 u48 48) u112 112),Z1292,Z1292⟩,⟨Z2031,(R Z6440 u116 116),Z2031,Z2031⟩,⟨(R u63 Z3233 63),(R Z7152 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4968,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1409,(R Z5724 u126 126),Z1409,Z1409⟩,⟨Z2318,(R Z6639 u104 104),Z2318,Z2318⟩,⟨Z3432,(R Z7483 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z164,Z3716,(R Z7808 u108 108),Z164⟩,⟨(R u79 Z785 79),(R (R Z5199 u84 84) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6012 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),(R Z6826 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4106 u48 48) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u18 Z1081 18),(R Z5337 u86 86),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1885,Z6242,Z1885,Z1885⟩,⟨(R u127 Z3049 127),(R Z7009 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z499,Z4816,Z499,Z499⟩,⟨Z1318,(R Z5550 u126 126),Z1318,Z1318⟩,⟨Z2096,(R Z6484 u116 116),Z2096,Z2096⟩,⟨(R u127 Z3254 127),Z7301,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,Z5019,Z669,Z669⟩,⟨Z1439,Z5774,Z1439,Z1439⟩,⟨(R u106 Z2381 106),(R Z6674 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3500,(R Z7617 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,Z7666,(R u65 Z24 65)⟩,⟨Z711,(R (R Z5072 u84 84) u126 126),Z711,Z711⟩,⟨Z1491,Z5826,Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z6720,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z925,(R (R (R Z5243 u48 48) u84 84) u112 112),Z925,Z925⟩,⟨(R u106 (R u98 Z1749 98) 106),Z6071,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u127 Z2852 127),(R (R Z6875 u108 108) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R Z4298 u48 48) u86 86) u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u88 Z1228 88),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1924,(R Z6283 u116 116),Z1924,Z1924⟩,⟨Z3097,(R Z7079 u116 116),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4890 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1370,Z5615,Z1370,Z1370⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6579,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3318,(R Z7382 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3618,(R Z7702 u116 116),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u15 Z730 15),(R Z5137 u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1509,(R (R (R Z5871 u48 48) u112 112) u126 126),Z1509,Z1509⟩,⟨(R u113 Z2632 113),(R Z6745 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z256,Z3847,Z256,Z256⟩,⟨(R u18 Z972 18),(R Z5275 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1796,Z6108,Z1796,Z1796⟩,⟨(R u113 Z2940 113),Z6926,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4574 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1267,(R (R Z5427 u48 48) u112 112),Z1267,Z1267⟩,⟨Z1978,Z6408,Z1978,Z1978⟩,⟨(R u127 Z3163 127),Z7117,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z591,(R (R (R Z4933 u48 48) u84 84) u112 112),Z591,Z591⟩,⟨Z1397,(R Z5671 u126 126),Z1397,Z1397⟩,⟨(R Z2238 u108 108),(R Z6611 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3378,(R Z7441 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,(R Z7731 u116 116),(R u65 Z127 65)⟩,⟨(R u79 Z751 79),(R (R Z5179 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1547 u86 86),Z5984,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2672,Z6785,Z2672,Z2672⟩⟩,⟨⟨Z291,Z3876,Z291,Z291⟩,⟨(R Z1046 u17 17),(R Z5315 u86 86),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1826,Z6154,Z1826,Z1826⟩,⟨(R Z2990 u42 42),(R Z6979 u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4764 u48 48) u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u18 Z1297 18),(R (R Z5517 u48 48) u112 112),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2037,Z6450,Z2037,Z2037⟩,⟨(R u63 Z3238 63),(R Z7157 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4980,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1413,(R (R Z5747 u48 48) u112 112),Z1413,Z1413⟩,⟨Z2342,(R (R Z6644 u104 104) u116 116),Z2342,Z2342⟩,⟨Z3458,(R Z7573 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z172,Z3726,(R (R Z7820 u104 104) u116 116),Z172⟩,⟨(R u79 Z790 79),(R (R Z5205 u84 84) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1627 u24 24),(R Z6019 u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u118 (R (R Z2802 u86 86) u114 114) 118),(R Z6834 u108 108),(R u118 (R (R Z2802 u86 86) u114 114) 118),(R u118 (R (R Z2802 u86 86) u114 114) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z4158,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5342 u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1896,Z6250,Z1896,Z1896⟩,⟨(R u127 Z3057 127),(R Z7018 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4825 u126 126),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1326,(R (R Z5573 u48 48) u112 112),Z1326,Z1326⟩,⟨(R Z2108 u42 42),Z6500,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3258 127),Z7306,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z682,(R (R Z5043 u48 48) u112 112),Z682,Z682⟩,⟨(R Z1444 u84 84),(R (R Z5783 u48 48) u112 112),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2401,(R (R Z6679 u108 108) u116 116),Z2401,Z2401⟩,⟨Z3512,(R Z7626 u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3579,(R (R Z7670 u104 104) u116 116),(R u65 Z29 65)⟩,⟨Z715,(R Z5079 u86 86),Z715,Z715⟩,⟨Z1496,(R (R (R Z5834 u48 48) u112 112) u126 126),Z1496,Z1496⟩,⟨(R u113 Z2538 113),Z6727,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3797,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z937,(R Z5253 u84 84),Z937,Z937⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z6079,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6889,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z390,(R (R Z4406 u48 48) u112 112),Z390,Z390⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1939,Z6302,Z1939,Z1939⟩,⟨(R Z3119 u116 116),Z7098,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z562,(R (R (R Z4900 u48 48) u112 112) u126 126),Z562,Z562⟩,⟨Z1377,(R (R Z5628 u48 48) u112 112),Z1377,Z1377⟩,⟨Z2189,(R Z6584 u108 108),Z2189,Z2189⟩,⟨Z3324,(R Z7396 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R (R Z7713 u104 104) u108 108),Z88⟩,⟨(R u15 Z735 15),(R Z5147 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1513,(R Z5935 u108 108),Z1513,Z1513⟩,⟨(R u113 Z2636 113),Z6768,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z263,Z3858,Z263,Z263⟩,⟨Z979,(R (R Z5284 u84 84) u126 126),Z979,Z979⟩,⟨Z1800,Z6128,Z1800,Z1800⟩,⟨(R u113 Z2952 113),Z6935,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4678 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1282,(R (R Z5460 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2001,(R Z6424 u104 104),Z2001,Z2001⟩,⟨(R Z3175 u126 126),Z7122,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z602,(R Z4938 u86 86),Z602,Z602⟩,⟨Z1401,(R (R Z5694 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2251,(R Z6620 u116 116),Z2251,Z2251⟩,⟨Z3395,(R Z7465 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3691,(R Z7782 u108 108),Z139⟩,⟨(R u79 Z755 79),(R (R Z5188 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1551 u86 86) u126 126),Z5999,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u49 Z2719 49),(R Z6790 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3881,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1064,(R Z5327 u86 86),Z1064,Z1064⟩,⟨Z1836,(R Z6159 u116 116),Z1836,Z1836⟩,⟨(R u106 Z3001 106),(R Z6985 u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z488,(R Z4775 u84 84),Z488,Z488⟩,⟨(R u18 Z1303 18),(R Z5531 u126 126),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2046,(R Z6467 u104 104),Z2046,Z2046⟩,⟨(R u63 Z3244 63),(R Z7167 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4989,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1423,Z5753,Z1423,Z1423⟩,⟨Z2347,(R Z6655 u108 108),Z2347,Z2347⟩,⟨Z3467,(R Z7581 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z180,Z3732,(R (R Z7826 u104 104) u108 108),Z180⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5211 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1631 u24 24),Z6027,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2814 63),Z6850,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4202 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1154 u24 24),(R (R Z5351 u86 86) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1901,Z6262,Z1901,Z1901⟩,⟨Z3068,(R Z7027 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z512,(R Z4848 u126 126),Z512,Z512⟩,⟨(R Z1335 u82 82),(R (R Z5582 u48 48) u112 112),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u106 Z2113 106),(R Z6516 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3263 127),(R Z7338 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,(R (R (R Z5053 u48 48) u112 112) u126 126),Z691,Z691⟩,⟨Z1452,Z5791,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6688 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3525,Z7634,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3539,Z7642,(R u1 Z9 1)⟩,⟨Z704,(R Z5063 u84 84),Z704,Z704⟩,⟨Z1478,Z5805,Z1478,Z1478⟩,⟨(R u49 Z2511 49),(R Z6706 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3746,(R (R Z7834 u108 108) u116 116),(R Z190 u84 84)⟩,⟨(R u18 (R Z885 u17 17) 18),(R Z5225 u84 84),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R u88 Z1647 88),Z6040,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 Z2837 127),Z6862,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,(R (R (R Z4238 u48 48) u84 84) u112 112),Z353,Z353⟩,⟨(R u88 Z1162 88),(R (R Z5362 u86 86) u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1913,Z6270,Z1913,Z1913⟩,⟨Z3086,Z7056,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z530 15),Z4860,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1340 u82 82),Z5598,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z6524 u116 116),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u63 Z3271 63),(R Z7348 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R Z7681 u108 108),(R u1 Z37 1)⟩,⟨Z720,Z5105,Z720,Z720⟩,⟨Z1502,(R (R (R Z5859 u48 48) u112 112) u126 126),Z1502,Z1502⟩,⟨Z2594,Z6736,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z237 65),Z3828,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z961,(R Z5262 u84 84),Z961,Z961⟩,⟨Z1783,Z6087,Z1783,Z1783⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6917,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z406,Z4482,Z406,Z406⟩,⟨Z1247,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1247,Z1247⟩,⟨Z1959,(R Z6330 u108 108),Z1959,Z1959⟩,⟨Z3124,Z7107,Z3124,Z3124⟩⟩,⟨⟨Z581,(R Z4924 u84 84),Z581,Z581⟩,⟨Z1389,(R (R (R Z5649 u48 48) u112 112) u126 126),Z1389,Z1389⟩,⟨Z2215,Z6599,Z2215,Z2215⟩,⟨Z3343,(R Z7429 u108 108),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,Z7719,(R u1 Z104 1)⟩,⟨(R u79 Z744 79),Z5155,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1518,Z5960,Z1518,Z1518⟩,⟨Z2665,Z6775,Z2665,Z2665⟩⟩,⟨⟨Z272,Z3863,Z272,Z272⟩,⟨Z990,(R (R (R Z5303 u48 48) u84 84) u112 112),Z990,Z990⟩,⟨(R Z1814 u97 97),(R Z6143 u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2961,Z6959,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),(R Z4735 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1288,(R (R Z5477 u48 48) u112 112),Z1288,Z1288⟩,⟨(R Z2025 u104 104),Z6434,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3200,Z7144,Z3200,Z3200⟩⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4948 u48 48) u86 86) u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1406,Z5715,Z1406,Z1406⟩,⟨(R Z2267 u48 48),(R (R Z6634 u104 104) u108 108),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3417,(R Z7476 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z159,Z3703,(R (R Z7798 u104 104) u108 108),Z159⟩,⟨(R u15 Z763 15),(R (R Z5196 u84 84) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6008,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6822 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4035 u48 48) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1072 u86 86),(R Z5332 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6234,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u63 Z3025 63),(R Z7002 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z496,(R (R (R Z4795 u48 48) u86 86) u112 112),Z496,Z496⟩,⟨(R u18 Z1308 18),Z5542,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2055 u48 48),(R Z6476 u108 108),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u127 Z3251 127),Z7298,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5012,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1432,Z5762,Z1432,Z1432⟩,⟨Z2368,(R Z6664 u116 116),Z2368,Z2368⟩,⟨Z3495,Z7604,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,(R Z7662 u108 108),(R u65 Z20 65)⟩,⟨Z708,(R (R (R Z5069 u48 48) u84 84) u112 112),Z708,Z708⟩,⟨Z1482,(R (R (R Z5813 u48 48) u112 112) u126 126),Z1482,Z1482⟩,⟨(R u49 Z2518 49),Z6715,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z194,Z3765,(R Z7850 u116 116),Z194⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z5234 u84 84) u126 126),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6058,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2847 127),(R Z6868 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4250 u84 84) u126 126),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u88 Z1216 88),(R Z5371 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z1920 u97 97),Z6278,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z3094,Z7069,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z544 79),Z4868,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1364,Z5608,Z1364,Z1364⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6572,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u127 Z3299 127),(R (R Z7378 u104 104) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3615,(R Z7698 u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z726 15),Z5128,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1506,(R Z5868 u126 126),Z1506,Z1506⟩,⟨(R u49 Z2598 49),(R Z6741 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z247,Z3832,Z247,Z247⟩,⟨(R Z965 u84 84),(R Z5268 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1788,Z6099,Z1788,Z1788⟩,⟨(R u49 Z2921 49),Z6923,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4539 u48 48) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1262,(R (R (R (R Z5414 u48 48) u86 86) u112 112) u126 126),Z1262,Z1262⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z6340 u116 116),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u63 Z3139 63),(R Z7113 u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z588,(R Z4928 u84 84),Z588,Z588⟩,⟨Z1394,Z5661,Z1394,Z1394⟩,⟨Z2235,Z6607,Z2235,Z2235⟩,⟨Z3359,(R Z7437 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R Z7726 u108 108),(R u65 Z117 65)⟩,⟨(R u79 Z748 79),(R (R Z5161 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1529,Z5972,Z1529,Z1529⟩,⟨Z2669,Z6781,Z2669,Z2669⟩⟩,⟨⟨Z284,Z3873,Z284,Z284⟩,⟨Z1027,(R (R (R (R Z5309 u48 48) u84 84) u112 112) u126 126),Z1027,Z1027⟩,⟨Z1823,(R Z6150 u108 108),Z1823,Z1823⟩,⟨(R Z2986 u42 42),(R Z6975 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z480,(R Z4752 u86 86),Z480,Z480⟩,⟨(R u18 Z1293 18),Z5509,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2033,Z6446,Z2033,Z2033⟩,⟨(R u63 Z3234 63),(R (R Z7153 u104 104) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z617 u108 108),Z4969,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1410,(R (R Z5728 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2319,(R Z6640 u104 104),Z2319,Z2319⟩,⟨Z3434,Z7567,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z165,Z3719,(R (R Z7809 u108 108) u116 116),Z165⟩,⟨(R u79 Z786 79),(R (R Z5200 u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6015,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 Z2782 118),Z6828,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4122 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u18 Z1082 18),(R (R Z5339 u86 86) u126 126),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1892,Z6244,Z1892,Z1892⟩,⟨(R u127 Z3050 127),(R Z7013 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4818,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1320,(R (R Z5555 u48 48) u112 112),Z1320,Z1320⟩,⟨(R Z2104 u42 42),Z6490,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3255 127),(R Z7302 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z671,(R (R Z5025 u48 48) u112 112),Z671,Z671⟩,⟨(R Z1441 u84 84),(R (R Z5775 u48 48) u112 112),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2383,(R Z6675 u108 108),Z2383,Z2383⟩,⟨Z3505,Z7622,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7667 u104 104),(R u65 Z25 65)⟩,⟨Z712,(R Z5074 u86 86),Z712,Z712⟩,⟨Z1492,(R (R Z5828 u48 48) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2533 113),Z6722,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3774,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z926,(R Z5245 u84 84),Z926,Z926⟩,⟨(R u98 Z1751 98),Z6072,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2855,(R Z6878 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z380,(R (R Z4354 u48 48) u112 112),Z380,Z380⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5379 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1926,(R Z6284 u116 116),Z1926,Z1926⟩,⟨Z3101,Z7081,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4894 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1371,Z5620,Z1371,Z1371⟩,⟨(R u106 Z2181 106),Z6580,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3319,(R Z7388 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R Z7705 u104 104),(R u65 Z66 65)⟩,⟨(R u15 Z731 15),Z5138,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1510,Z5890,Z1510,Z1510⟩,⟨(R u113 Z2633 113),Z6747,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z259,Z3848,Z259,Z259⟩,⟨(R u18 Z973 18),(R (R Z5276 u84 84) u126 126),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1797,Z6112,Z1797,Z1797⟩,⟨(R u113 Z2943 113),(R Z6927 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4606 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1268,(R (R Z5439 u48 48) u112 112),Z1268,Z1268⟩,⟨Z1980,Z6415,Z1980,Z1980⟩,⟨(R u127 Z3164 127),Z7119,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z593,(R Z4935 u84 84),Z593,Z593⟩,⟨Z1398,(R (R Z5676 u48 48) u112 112),Z1398,Z1398⟩,⟨(R Z2240 u108 108),(R Z6612 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3380,Z7443,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R Z7771 u108 108),(R u65 Z128 65)⟩,⟨(R u79 Z752 79),(R (R Z5183 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5988,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2673,(R Z6786 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R Z294 u86 86),Z3878,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1048 u17 17),(R Z5317 u86 86),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1827,Z6155,Z1827,Z1827⟩,⟨(R Z2991 u42 42),Z6981,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4768 u84 84) u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1298,Z5521,Z1298,Z1298⟩,⟨Z2040,Z6452,Z2040,Z2040⟩,⟨(R u63 Z3239 63),(R Z7163 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4981,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1414,(R (R Z5748 u48 48) u112 112),Z1414,Z1414⟩,⟨Z2343,(R Z6651 u104 104),Z2343,Z2343⟩,⟨Z3462,Z7574,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z174,Z3727,(R Z7822 u104 104),Z174⟩,⟨(R u79 Z792 79),(R (R Z5206 u84 84) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1628 u24 24),(R Z6020 u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R u118 (R (R Z2804 u86 86) u114 114) 118) u126 126),Z6835,(R (R u118 (R (R Z2804 u86 86) u114 114) 118) u126 126),(R (R u118 (R (R Z2804 u86 86) u114 114) 118) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4174 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1129,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1129,Z1129⟩,⟨Z1897,Z6252,Z1897,Z1897⟩,⟨(R u127 Z3061 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4834 u48 48) u112 112),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1327,(R (R Z5577 u48 48) u112 112),Z1327,Z1327⟩,⟨Z2109,Z6512,Z2109,Z2109⟩,⟨(R u127 Z3259 127),Z7331,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,(R (R Z5047 u48 48) u112 112),Z688,Z688⟩,⟨(R Z1445 u84 84),(R (R Z5784 u48 48) u112 112),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6680 u108 108) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3517,(R Z7627 u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3582,(R Z7672 u104 104),(R u65 Z31 65)⟩,⟨Z716,(R (R (R Z5084 u48 48) u86 86) u112 112),Z716,Z716⟩,⟨Z1497,(R (R Z5853 u48 48) u112 112),Z1497,Z1497⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R Z6728 u116 116),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z939 u17 17),(R (R (R Z5254 u48 48) u84 84) u112 112),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨(R (R Z2882 u24 24) u54 54),Z6890,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z391 88),Z4430,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5388 u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u98 Z1955 98),Z6303,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z3120 u108 108),(R Z7100 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z565,Z4911,Z565,Z565⟩,⟨Z1381,(R (R Z5639 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2191,Z6587,Z2191,Z2191⟩,⟨Z3325,Z7411,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R Z7714 u104 104),(R u1 Z91 1)⟩,⟨(R u15 Z737 15),Z5149,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1514,Z5938,Z1514,Z1514⟩,⟨(R Z2645 u116 116),Z6770,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z267,Z3859,Z267,Z267⟩,⟨Z980,(R (R (R Z5288 u48 48) u84 84) u112 112),Z980,Z980⟩,⟨Z1808,Z6135,Z1808,Z1808⟩,⟨(R u113 Z2953 113),(R Z6939 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4694 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1283,Z5462,Z1283,Z1283⟩,⟨Z2002,Z6428,Z2002,Z2002⟩,⟨Z3184,(R Z7123 u108 108),Z3184,Z3184⟩⟩,⟨⟨Z603,(R Z4939 u86 86),Z603,Z603⟩,⟨Z1402,(R (R Z5698 u48 48) u112 112),Z1402,Z1402⟩,⟨Z2252,Z6627,Z2252,Z2252⟩,⟨Z3397,(R (R Z7469 u104 104) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3692,(R Z7784 u116 116),Z141⟩,⟨(R u79 Z757 79),(R (R (R Z5189 u48 48) u112 112) u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1552 u86 86) u126 126),Z6000,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6792,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z298 u86 86),Z3882,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1065,(R Z5328 u86 86),Z1065,Z1065⟩,⟨Z1837,(R Z6160 u116 116),Z1837,Z1837⟩,⟨(R u106 Z3007 106),(R Z6987 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z489 106),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1304,Z5532,Z1304,Z1304⟩,⟨Z2049,(R Z6468 u104 104),Z2049,Z2049⟩,⟨(R u63 Z3247 63),(R Z7171 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4998 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1424,Z5755,Z1424,Z1424⟩,⟨Z2348,(R Z6656 u108 108),Z2348,Z2348⟩,⟨Z3488,(R Z7583 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z182,Z3735,(R (R Z7827 u104 104) u116 116),Z182⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5212 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u88 Z1643 88),Z6028,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u63 Z2815 63),(R Z6851 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4210 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 Z1156 88),(R Z5352 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1905,Z6264,Z1905,Z1905⟩,⟨Z3071,(R (R Z7028 u108 108) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z517 15),Z4849,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1336 u82 82),(R (R (R Z5583 u48 48) u112 112) u126 126),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u106 Z2115 106),Z6518,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3265 63),Z7339,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z692,(R (R Z5057 u84 84) u86 86),Z692,Z692⟩,⟨Z1456,(R (R Z5792 u48 48) u112 112),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6690 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3528,(R Z7636 u104 104),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38664 ok38664)
