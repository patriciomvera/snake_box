import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s19560 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135014320964337722) (lf 90117) (lf 90117)) (node (lf 57728185999397) (lf 131956025983066) (lf 57728185999397) (lf 57728185999397)) (node (lf 1826911) (lf 828755793682972708) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 5033271307) (lf 1008885487810969616) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796951) (lf 105014500835348) (lf 31339772796951) (lf 31339772796951)) (node (lf 66528037642341) (lf 101162854875192) (lf 66528037642341) (lf 66528037642341)) (lf 3227973)) (node (node (lf 12013756563) (lf 13691486236) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311901) (lf 122608834625596) (lf 68723839311901) (lf 68723839311901)) (lf 7584194665) (lf 3408255)) (node (node (lf 1319055) (lf 14631207002) (lf 1319055) (lf 1319055)) (node (lf 5302181903) (lf 8560036922513145774088) (lf 5302181903) (lf 5302181903)) (lf 16846250203) (lf 112161126055964))) (node (node (node (lf 1335435) (lf 13826023502) (lf 1335435) (lf 1335435)) (node (lf 1400973) (lf 1135030265090900064) (lf 1400973) (lf 1400973)) (node (lf 942183) (lf 5503483940) (lf 942183) (lf 942183)) (lf 3391773)) (node (node (lf 9887580933094851559428) (lf 9297861658262689251352) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 14966226964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315742763) (lf 127550328815684) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 12282159251) (lf 123157382692904) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 127558314950724) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16577880243) (lf 89619861667856)) (node (node (lf 6509830173) (lf 131953610063926) (lf 6509830173) (lf 6509830173)) (node (lf 184725470445584) (lf 1062924286098374664) (lf 184725470445584) (lf 184725470445584)) (lf 115457138689183988937637950) (lf 13691543592))) (node (node (node (lf 9396355205) (lf 119860459233370) (lf 9396355205) (lf 9396355205)) (node (lf 131403384971431) (lf 105012487553032) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929278100447367282850) (lf 801731997700866086) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375401)) (node (node (lf 7526974222789667537028) (lf 7084387477402337886232) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106115288719513) (lf 6376013860) (lf 106115288719513) (lf 106115288719513)) (lf 1639378441600868458) (lf 3539297)) (node (node (lf 12416458905) (lf 1135012667535654952) (lf 12416458905) (lf 12416458905)) (node (lf 1630279) (lf 127550328922194) (lf 1630279) (lf 1630279)) (lf 16712130775) (lf 981891930814890000)) (node (node (lf 15101075617) (lf 9298239979323086733370) (lf 15101075617) (lf 15101075617)) (node (lf 2040033) (lf 747674507984289804) (lf 2040033) (lf 2040033)) (lf 8658067553) (lf 105565197197376))) (node (node (node (lf 13356032135) (lf 1080987066810892384) (lf 13356032135) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 105012755857420) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7047274567) (lf 91267250290726) (lf 7047274567) (lf 7047274567)) (lf 3424567)) (node (node (lf 7600842263877932630150) (lf 1008892084880736284) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67623924949035) (lf 105014769516586) (lf 67623924949035) (lf 67623924949035)) (lf 7584210991) (lf 3342709)) (node (node (lf 18143888187405) (lf 105564793733166) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410416455883) (lf 74771354255368) (lf 120410416455883) (lf 120410416455883)) (lf 17249018089) (lf 112163273506840)) (node (node (lf 30239724216359) (lf 14362968150) (lf 30239724216359) (lf 30239724216359)) (node (lf 1794253) (lf 1062940778772611092) (lf 1794253) (lf 1794253)) (lf 17248952513) (lf 1080963977066709046)))) (node (node (node (node (lf 155655) (lf 927847087293972544) (lf 155655) (lf 155655)) (node (lf 10920940896786378440740) (lf 136354475212896) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 778319) (lf 101159096746020) (lf 778319) (lf 778319)) (lf 3326221)) (node (node (lf 9597722763) (lf 105562780467216) (lf 9597722763) (lf 9597722763)) (node (lf 93694038668630720082395158) (lf 122607894986772) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 13282196222757368004648) (lf 1062950674377506872) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162439)) (node (node (lf 1243006692703223812) (lf 136349911810076) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 516155) (lf 14966227004) (lf 516155) (lf 516155)) (lf 16175194349) (lf 107212852977692)) (node (node (lf 1269903) (lf 16912908412) (lf 1269903) (lf 1269903)) (node (lf 1071978770998051014) (lf 765686707470549000) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2072701) (lf 981874339434151964))) (node (node (node (lf 1089541) (lf 15033983072) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 8265123247394833252438) (lf 1433647) (lf 1433647)) (node (lf 1892581) (lf 1044946171204288548) (lf 1892581) (lf 1892581)) (lf 3359007)) (node (node (lf 9731940491) (lf 10200875032) (lf 9731940491) (lf 9731940491)) (node (lf 35737953558553) (lf 122606955348004) (lf 35737953558553) (lf 35737953558553)) (lf 15906726091) (lf 3342675)) (node (node (lf 7896026202252887867526) (lf 1008906378532012072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1597507) (lf 12818743364) (lf 1597507) (lf 1597507)) (lf 1675407239156768882) (lf 878301992559493136)) (node (node (lf 4362346513) (lf 1117004869988712502) (lf 4362346513) (lf 4362346513)) (node (lf 12470512453668770955282) (lf 76968230027276) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2105567) (lf 131952334995496))) (node (node (node (lf 4764803079) (lf 138552156643452) (lf 4764803079) (lf 4764803079)) (node (lf 1974447) (lf 1004396184519131144) (lf 1974447) (lf 1974447)) (node (lf 7047258181) (lf 828753594928267302) (lf 7047258181) (lf 7047258181)) (lf 3244331)) (node (node (lf 5301739535) (lf 8265006119719660945432) (lf 5301739535) (lf 5301739535)) (node (lf 136902151184565) (lf 129755190755364) (lf 136902151184565) (lf 136902151184565)) (lf 16175177963) (lf 3211625)) (node (node (lf 3959660571) (lf 15033172008) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 7785406546) (lf 127008023109831) (lf 127008023109831)) (lf 16577781975) (lf 1116982327450206224)) (node (node (lf 319523) (lf 117660629778496) (lf 319523) (lf 319523)) (node (lf 136354475983000) (lf 765688906493804556) (lf 136354475983000) (lf 136354475983000)) (lf 8658034753) (lf 117659825102934))) (node (node (node (lf 22541666230281) (lf 1117024662070427760) (lf 22541666230281) (lf 22541666230281)) (node (lf 133602945179827) (lf 1004393985764278284) (lf 133602945179827) (lf 133602945179827)) (node (lf 16040927463) (lf 1044926380800540710) (lf 16040927463) (lf 16040927463)) (lf 3440955)) (node (node (lf 10035172900632860393480) (lf 12080873500) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 102816351084699) (lf 105014769909802) (lf 102816351084699) (lf 102816351084699)) (lf 110620845065368920025317422) (lf 3449251)) (node (node (lf 10478020867438799962132) (lf 138550143057966) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8634058124478226456770) (lf 828737101985251336) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1153058410315186360) (lf 1080953530968047640)) (node (node (lf 819750800901554310) (lf 16644669560) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698520733) (lf 127550328700948) (lf 14698520733) (lf 14698520733)) (lf 3187075) (lf 864793393975787578)))) (node (node (node (node (lf 1204357) (lf 1008911880586788928) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 138555109113976) (lf 58827831894059) (lf 58827831894059)) (node (lf 1827023) (lf 1062950674377408548) (lf 1827023) (lf 1827023)) (lf 3227925)) (node (node (lf 11476787339) (lf 119856431841296) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 122609103093780) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117024664621465828) (lf 8707908139066776682552) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195211)) (node (node (lf 1677910023) (lf 9298239962830412316700) (lf 1677910023) (lf 1677910023)) (node (lf 1564859) (lf 111063492804676) (lf 1564859) (lf 1564859)) (lf 17248952557) (lf 105564055560256)) (node (node (lf 1826967) (lf 7084387493895012302902) (lf 1826967) (lf 1826967)) (node (lf 8781650092016033906830) (lf 828737102790721544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 14020102025499227619436) (lf 1116999920441557020))) (node (node (node (lf 4630585349) (lf 16107724912) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 14965792804) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925351) (lf 6789167522324991524902) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 9731940485) (lf 864790094702706712) (lf 9731940485) (lf 9731940485)) (node (lf 66524279136281) (lf 12818284580) (lf 66524279136281) (lf 66524279136281)) (lf 16846250187) (lf 3490139)) (node (node (lf 31338296188949) (lf 1008908577555300392) (lf 31338296188949) (lf 31338296188949)) (node (lf 680003) (lf 1044943978019749958) (lf 680003) (lf 680003)) (lf 2023543) (lf 10939924496)) (node (node (lf 10805813393) (lf 8855301948771138011194) (lf 10805813393) (lf 10805813393)) (node (lf 12618104422856248573974) (lf 747674506507878412) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056383) (lf 13087653934))) (node (node (node (lf 9597689991) (lf 1135020368882270286) (lf 9597689991) (lf 9597689991)) (node (lf 1974465) (lf 891817738707189768) (lf 1974465) (lf 1974465)) (node (lf 7315693605) (lf 8707691956389057855526) (lf 7315693605) (lf 7315693605)) (lf 3440943)) (node (node (lf 5301723143) (lf 113259898847256) (lf 5301723143) (lf 5301723143)) (node (lf 1116998273120780468) (lf 801731999512805414) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 16175177957) (lf 3211631)) (node (node (lf 10537361555) (lf 113263388508200) (lf 10537361555) (lf 10537361555)) (node (lf 963883583311200390) (lf 129755190820972) (lf 963883583311200390) (lf 963883583311200390)) (lf 2039929) (lf 734172511369134104)) (node (node (lf 1400995) (lf 138551351017536) (lf 1400995) (lf 1400995)) (node (lf 104576584825607806998102042) (lf 1062926485121630220) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249050873) (lf 837769597188259894))) (node (node (node (lf 9740061028098481635332) (lf 8264825971336519286800) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8929061900174174208146) (lf 1004411577950584844) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16040911047) (lf 909820588183748650) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 10805715081) (lf 918836589034422300) (lf 10805715081) (lf 10805715081)) (node (lf 855786745484361882) (lf 105015709040696) (lf 855786745484361882) (lf 855786745484361882)) (lf 16175194287) (lf 3219847)) (node (node (lf 87971467575436) (lf 12483723322) (lf 87971467575436) (lf 87971467575436)) (node (lf 8634058124478159274122) (lf 1044909887320260616) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8255332411) (lf 89620666974236)) (node (node (lf 8486322024707295297670) (lf 123159127523406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16980385997) (lf 801731996492808228) (lf 16980385997) (lf 16980385997)) (lf 3260675) (lf 927843788759089210)))) (node (node (node (node (lf 1204359) (lf 1135012670153392192) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 1117005970976735310) (lf 12550791339) (lf 12550791339)) (node (lf 843877) (lf 111055640952868) (lf 843877) (lf 843877)) (lf 3424537)) (node (node (lf 13624500363) (lf 138548129792016) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669479) (lf 127550328922132) (lf 135802102669479) (lf 135802102669479)) (node (lf 136355549880548) (lf 129749620391996) (lf 136355549880548) (lf 136355549880548)) (lf 3342667)) (node (node (lf 5838921751) (lf 102266661453864) (lf 5838921751) (lf 5838921751)) (node (lf 11806208975238779568160) (lf 6376013892) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7852679251) (lf 123156241842243)) (node (node (lf 1318945) (lf 13691699254) (lf 1318945) (lf 1318945)) (node (lf 7584096273) (lf 8707691939896383438856) (lf 7584096273) (lf 7584096273)) (lf 17249050861) (lf 102265520603176))) (node (node (node (lf 2483200005) (lf 16912449603) (lf 2483200005) (lf 2483200005)) (node (lf 11745452175) (lf 860264503768612872) (lf 11745452175) (lf 11745452175)) (node (lf 1990891) (lf 8560054953404329705510) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 10537246853) (lf 7084369463003828371480) (lf 10537246853) (lf 10537246853)) (node (lf 66524279021593) (lf 122608834625572) (lf 66524279021593) (lf 66524279021593)) (lf 1941613) (lf 3408225)) (node (node (lf 10330428900450345598984) (lf 927847081589604392) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 178125514752004) (lf 122609103159370) (lf 178125514752004) (lf 178125514752004)) (lf 7986798647) (lf 927820693310300176)) (node (node (lf 12953329817) (lf 138550948364346) (lf 12953329817) (lf 12953329817)) (node (lf 1843415) (lf 1044912086343516172) (lf 1843415) (lf 1843415)) (lf 1958079) (lf 1116999921649516590))) (node (node (node (lf 11208351879) (lf 1117010368419266646) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 105012487929864) (lf 1466419) (lf 1466419)) (node (lf 15906709733) (lf 1044926379994873894) (lf 15906709733) (lf 15906709733)) (lf 3162419)) (node (node (lf 13892722831) (lf 138548666662936) (lf 13892722831) (lf 13892722831)) (node (lf 1531963) (lf 122606687240230) (lf 1531963) (lf 1531963)) (lf 15906676941) (lf 3539313)) (node (node (lf 12550627467) (lf 1008926169741606952) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 6124949611188743929864) (lf 1663051) (lf 1663051)) (lf 13872528070710259417144) (lf 864780748853870616)) (node (node (lf 10773348921001831055364) (lf 8855446067257749012544) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1126021967331803290) (lf 4026826772) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 17249018097) (lf 112163273752630))) (node (node (node (lf 83572548509830) (lf 8264843985735028801552) (lf 83572548509830) (lf 83572548509830)) (node (lf 12349513906) (lf 105012756643852) (lf 12349513906) (lf 12349513906)) (node (lf 15503777959) (lf 1044928579018194986) (lf 15503777959) (lf 15503777959)) (lf 3522881)) (node (node (lf 5570207763) (lf 105563585773596) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 122607895478328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8855513644349823500462) (lf 3506557)) (node (node (lf 188431) (lf 1008911881727639616) (lf 188431) (lf 188431)) (node (lf 129756131049612) (lf 6567788562548890320904) (lf 129756131049612) (lf 129756131049612)) (lf 16980599003) (lf 878304192388087836)) (node (node (lf 31338833174537) (lf 119861129461846) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679517) (lf 909818389160312868) (lf 1679517) (lf 1679517)) (lf 3326211) (lf 1080966176089964602))))) (node (node (node (node (node (lf 155653) (lf 12886237248) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 136354072559706) (lf 57727112224777) (lf 57727112224777)) (node (lf 794719) (lf 93462515236900) (lf 794719) (lf 794719)) (lf 3244301)) (node (node (lf 2885804043) (lf 95667175669776) (lf 2885804043) (lf 2885804043)) (node (lf 30239992635415) (lf 122606686879764) (lf 30239992635415) (lf 30239992635415)) (node (lf 66528037642281) (lf 909828284765208632) (lf 66528037642281) (lf 66528037642281)) (lf 3260741)) (node (node (lf 97866870866067) (lf 113260167282716) (lf 97866870866067) (lf 97866870866067)) (node (lf 1423172670715281436) (lf 6376013884) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 8657969261) (lf 3473791)) (node (node (lf 1564833) (lf 15033860192) (lf 1564833) (lf 1564833)) (node (lf 61028197556295) (lf 8707610875103090622472) (lf 61028197556295) (lf 61028197556295)) (lf 16846250171) (lf 112163273539612))) (node (node (node (lf 1597579) (lf 14362894422) (lf 1597579) (lf 1597579)) (node (lf 1941675) (lf 1135043459230433400) (lf 1941675) (lf 1941675)) (node (lf 942187) (lf 127550328700964) (lf 942187) (lf 942187)) (lf 3473693)) (node (node (lf 1206973497100812292) (lf 98966247374872) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653868811560468630) (lf 105014500835364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181262891) (lf 1062977062656868420) (lf 7181262891) (lf 7181262891)) (lf 3195219)) (node (node (lf 12282159239) (lf 864791188308672552) (lf 12282159239) (lf 12282159239)) (node (lf 12953526433) (lf 129755190755396) (lf 12953526433) (lf 12953526433)) (lf 16846315699) (lf 878297594512916496)) (node (node (lf 2214797329) (lf 136351656640566) (lf 2214797329) (lf 2214797329)) (node (lf 12470512453668972421186) (lf 1044909887320522760) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2105595) (lf 119857706909736))) (node (node (node (lf 1105927) (lf 123158993854560) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 122604673597448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1876069) (lf 7453286337776762372134) (lf 1876069) (lf 1876069)) (lf 3424553)) (node (node (lf 1171471) (lf 9297996766251510611992) (lf 1171471) (lf 1171471)) (node (lf 136902151184567) (lf 14965948452) (lf 136902151184567) (lf 136902151184567)) (lf 1639378441399517284) (lf 3162467)) (node (node (lf 12416393353) (lf 1671208) (lf 12416393353) (lf 12416393353)) (node (lf 12027736550504854511682) (lf 127558314950738) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16712130743) (lf 1008895936393117712)) (node (node (lf 8265006124671490523280) (lf 9298276008120105762874) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1843353) (lf 747674508521160716) (lf 1843353) (lf 1843353)) (lf 8658067521) (lf 1474723))) (node (node (node (lf 7305658333200028598407) (lf 1117015863829921888) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289920815357025861650) (lf 122604941901836) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7047274535) (lf 8707773021182350671910) (lf 7047274535) (lf 7047274535)) (lf 3522871)) (node (node (lf 1187857) (lf 1080949679992406044) (lf 1187857) (lf 1187857)) (node (lf 67623924883483) (lf 122606955561002) (lf 67623924883483) (lf 67623924883483)) (lf 7449960495) (lf 3252619)) (node (node (lf 33537050976269) (lf 13691633710) (lf 33537050976269) (lf 33537050976269)) (node (lf 129206509478091) (lf 1044909887320129544) (lf 129206509478091) (lf 129206509478091)) (lf 141303956185273) (lf 927848735823216664)) (node (node (lf 25841275035655) (lf 14631403610) (lf 25841275035655) (lf 25841275035655)) (node (lf 2072795) (lf 1044928579017981972) (lf 2072795) (lf 2072795)) (lf 17248821441) (lf 1080971125167358006)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927848738507571264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940896786378440712) (lf 138553498501216) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1843423) (lf 101159633616932) (lf 1843423) (lf 1843423)) (lf 3457297)) (node (node (lf 10403029131) (lf 8265006115321614434320) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855654) (lf 12818350100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136905372803303) (lf 101162854940728) (lf 136905372803303) (lf 136905372803303)) (lf 3211591)) (node (node (lf 1243008891726479364) (lf 138548935098396) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 516151) (lf 108864469516356) (lf 516151) (lf 516151)) (lf 16175194345) (lf 89620667195420)) (node (node (lf 1564827) (lf 113263389343822) (lf 1564827) (lf 1564827)) (node (lf 999912930287337614) (lf 8560054936911655288840) (lf 999912930287337614) (lf 999912930287337614)) (lf 68727732084845) (lf 1008895937198424092))) (node (node (node (lf 872488965) (lf 16107044899) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 105012488036360) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925349) (lf 1062977062656868388) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 10537246859) (lf 112160386908184) (lf 10537246859) (lf 10537246859)) (node (lf 66524816023607) (lf 105015306240036) (lf 66524816023607) (lf 66524816023607)) (lf 15906726059) (lf 3424599)) (node (node (lf 1253401) (lf 1116992771199516712) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 7785406532) (lf 565315) (lf 565315)) (lf 1675405039932162148) (lf 837759150552727568)) (node (node (lf 6509830161) (lf 105565599039546) (lf 6509830161) (lf 6509830161)) (node (lf 65426781003847) (lf 747674506507747340) (lf 65426781003847) (lf 65426781003847)) (lf 2105535) (lf 138549404860456))) (node (node (node (lf 4764852231) (lf 138552156905596) (lf 4764852231) (lf 4764852231)) (node (lf 12953444497) (lf 860285394489851912) (lf 12953444497) (lf 12953444497)) (node (lf 7047258149) (lf 828753595465138214) (lf 7047258149) (lf 7047258149)) (lf 3260715)) (node (node (lf 3154239499) (lf 9150449835259330035736) (lf 3154239499) (lf 3154239499)) (node (lf 136901614280857) (lf 129757338239012) (lf 136901614280857) (lf 136901614280857)) (lf 16980484331) (lf 3178861)) (node (node (lf 6107144219) (lf 16107044904) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 14966227026) (lf 118211393151111) (lf 118211393151111)) (lf 16577781943) (lf 1116999919636250640)) (node (node (lf 352291) (lf 123158187999296) (lf 352291) (lf 352291)) (node (lf 67626072694859) (lf 828739301813977100) (lf 67626072694859) (lf 67626072694859)) (lf 8657969249) (lf 123157383241824))) (node (node (node (lf 79790579942186610048679940) (lf 1135039058432458864) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816485367955) (lf 105012756250636) (lf 102816485367955) (lf 102816485367955)) (node (lf 16577798375) (lf 801734196187250730) (lf 16577798375) (lf 16577798375)) (lf 3506491)) (node (node (lf 9731956873) (lf 112162266906652) (lf 9731956873) (lf 9731956873)) (node (lf 138001260109995) (lf 122606955954218) (lf 138001260109995) (lf 138001260109995)) (lf 16175194347) (lf 3506553)) (node (node (lf 10478020867438799962124) (lf 837769598329110582) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8043708269824413548682) (lf 74770817515528) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056315) (lf 1080971123154092056)) (node (node (lf 1035927981531652258) (lf 16913105020) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1843405) (lf 1044946171204288532) (lf 1843405) (lf 1843405)) (lf 3219847) (lf 12483584058)))) (node (node (node (node (lf 1335429) (lf 1080969474624847936) (lf 1335429) (lf 1335429)) (node (lf 10994736881380318601250) (lf 963883583645859918) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1843297) (lf 101162854842404) (lf 1843297) (lf 1843297)) (lf 3277077)) (node (node (lf 13624270987) (lf 123154966773776) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 6376013844) (lf 101717107957911) (lf 101717107957911)) (node (lf 131957033582820) (lf 108856349327420) (lf 131957033582820) (lf 131957033582820)) (lf 3244363)) (node (node (lf 3691192343) (lf 9298275991627431346204) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 111057050353732) (lf 1564855) (lf 1564855)) (lf 17248952553) (lf 13691805731)) (node (node (lf 1564815) (lf 105565330604086) (lf 1564815) (lf 1564815)) (node (lf 7584096335) (lf 7305739390291907379208) (lf 7584096335) (lf 7584096335)) (lf 14020102025499227619388) (lf 1134996726765027356))) (node (node (node (lf 1409392645) (lf 16644595832) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 12818571332) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1990887) (lf 765703200144965670) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 10537279629) (lf 12080840728) (lf 10537279629) (lf 10537279629)) (node (lf 35737953443865) (lf 12818350116) (lf 35737953443865) (lf 35737953443865)) (lf 16846250155) (lf 3539291)) (node (node (lf 31337759285257) (lf 1135009369000722472) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 1062972120894373958) (lf 1630403) (lf 1630403)) (lf 8121147479) (lf 13087408144)) (node (node (lf 12953329821) (lf 13691732026) (lf 12953329821) (lf 12953329821)) (node (lf 16577650887) (lf 828739301008506892) (lf 16577650887) (lf 16577650887)) (lf 2023663) (lf 112163273687086))) (node (node (node (lf 10134560903) (lf 981902379597906006) (lf 10134560903) (lf 10134560903)) (node (lf 1974417) (lf 1004411577682149384) (lf 1974417) (lf 1974417)) (node (lf 7852564549) (lf 91264028999718) (lf 7852564549) (lf 7852564549)) (lf 3457327)) (node (node (lf 5301985295) (lf 123155503644696) (lf 5301985295) (lf 5301985295)) (node (lf 1116994424628740248) (lf 105014501081126) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 16980517101) (lf 3285391)) (node (node (lf 10537361547) (lf 123158993305640) (lf 10537361547) (lf 10537361547)) (node (lf 1035941177349128326) (lf 129757338304620) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 70926621122665) (lf 878287699444989976)) (node (node (lf 1466531) (lf 927853686309896256) (lf 1466531) (lf 1466531)) (node (lf 16846119115) (lf 1044912086343778316) (lf 16846119115) (lf 16846119115)) (lf 17249050865) (lf 864791194952532022))) (node (node (node (lf 684626317392527492) (lf 6862891436130552741904) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8929061901273685835922) (lf 105012756365324) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16040911015) (lf 1044928579018129450) (lf 16040911015) (lf 16040911015)) (lf 3408193)) (node (node (lf 720655664502898824) (lf 8264979100320919928860) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1126004372998078634) (lf 122607895085112) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16040943823) (lf 3375485)) (node (node (lf 270351) (lf 1008908583192756282) (lf 270351) (lf 270351)) (node (lf 15906480331) (lf 1062924286098178056) (lf 15906480331) (lf 15906480331)) (lf 8255135803) (lf 819744752848519196)) (node (node (lf 31338833174565) (lf 131955220676686) (lf 31338833174565) (lf 31338833174565)) (node (lf 15101173917) (lf 828753594659684388) (lf 15101173917) (lf 15101173917)) (lf 3285391) (lf 981886984287633466)))) (node (node (node (node (lf 1335431) (lf 1671331) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 981902380201885782) (lf 12550758539) (lf 12550758539)) (node (lf 876645) (lf 127550328635428) (lf 876645) (lf 876645)) (lf 3490073)) (node (node (lf 1155085) (lf 6862891440528599253016) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 127558314950676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7449976939) (lf 1062958370958917692) (lf 7449976939) (lf 7449976939)) (lf 3178833)) (node (node (lf 10268893331) (lf 105565196386344) (lf 10268893331) (lf 10268893331)) (node (lf 11806492703664705601592) (lf 14965948484) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7852679219) (lf 734170311808974864)) (node (node (lf 2214830105) (lf 113261912113206) (lf 2214830105) (lf 2214830105)) (node (lf 184725470445646) (lf 74771354583048) (lf 184725470445646) (lf 184725470445646)) (lf 140754468946156) (lf 105564055535656))) (node (node (node (lf 4630683653) (lf 16913031292) (lf 4630683653) (lf 4630683653)) (node (lf 11745419407) (lf 1004379691844468744) (lf 11745419407) (lf 11745419407)) (node (lf 1925283) (lf 8707628905994274553894) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 112710479093893) (lf 100065759117336) (lf 112710479093893) (lf 112710479093893)) (node (lf 106115288719541) (lf 111063492804644) (lf 106115288719541) (lf 106115288719541)) (lf 13429788193594314408036) (lf 3440993)) (node (node (lf 10268893321) (lf 1008911876090232872) (lf 10268893321) (lf 10268893321)) (node (lf 1459221259480481796) (lf 1044946177043005514) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7986667575) (lf 927831143100301328)) (node (node (lf 15100813465) (lf 1008918479200059450) (lf 15100813465) (lf 15100813465)) (node (lf 2040023) (lf 6272640659568023879692) (lf 2040023) (lf 2040023)) (lf 9445859000902036996286) (lf 1135014320159031342))) (node (node (node (lf 13355835527) (lf 1135024766928781398) (lf 13355835527) (lf 13355835527)) (node (lf 32439284424723) (lf 1044940126038065160) (lf 32439284424723) (lf 32439284424723)) (node (lf 15839592677) (lf 1062940778772791334) (lf 15839592677) (lf 15839592677)) (lf 3227955)) (node (node (lf 13892706443) (lf 837755296490520604) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 1062972118746890278) (lf 33539064487979) (lf 33539064487979)) (lf 16980484301) (lf 3178869)) (node (node (lf 14698373275) (lf 1135030259721961512) (lf 14698373275) (lf 14698373275)) (node (lf 12175256455500754599946) (lf 6789032397843495747592) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130793) (lf 10939990040)) (node (node (lf 10773348921001831055364) (lf 9298167925027583557696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1843419) (lf 4563697684) (lf 1843419) (lf 1843419)) (lf 17249018081) (lf 981884785264377910))) (node (node (node (lf 83572548509828) (lf 864770297587630096) (lf 83572548509828) (lf 83572548509828)) (node (lf 1482930) (lf 122604942688268) (lf 1482930) (lf 1482930)) (node (lf 9076870068535266164902) (lf 1062947375842558002) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3547567)) (node (node (lf 5570224147) (lf 918839887569354780) (lf 5570224147) (lf 5570224147)) (node (lf 35738222026781) (lf 12818350140) (lf 35738222026781) (lf 35738222026781)) (lf 1974385) (lf 3539325)) (node (node (lf 86441664369572614215221262) (lf 1671348) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 6789149491433807593480) (lf 1695823) (lf 1695823)) (lf 16980598971) (lf 864780749122306076)) (node (node (lf 57728185999399) (lf 123159664394326) (lf 57728185999399) (lf 57728185999399)) (node (lf 2072733) (lf 1044926379994693668) (lf 2072733) (lf 2072733)) (lf 3211529) (lf 1080971125435793466))))) (node (node (node (node (node (lf 548869) (lf 13087801408) (lf 548869) (lf 548869)) (node (lf 57728185999369) (lf 138553095848026) (lf 57728185999369) (lf 57728185999369)) (node (lf 778331) (lf 1044928579017981988) (lf 778331) (lf 778331)) (lf 3260685)) (node (node (lf 5033287691) (lf 12080775184) (lf 5033287691) (lf 5033287691)) (node (lf 65424633258023) (lf 122606955347988) (lf 65424633258023) (lf 65424633258023)) (node (lf 13282196226605860044900) (lf 101160573239352) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293509)) (node (node (lf 15944596496403) (lf 123155772080156) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564735) (lf 14965948476) (lf 1564735) (lf 1564735)) (lf 13577380161132323242088) (lf 3506559)) (node (node (lf 1826977) (lf 16107602032) (lf 1826977) (lf 1826977)) (node (lf 43435743043599) (lf 747672312719130632) (lf 43435743043599) (lf 43435743043599)) (lf 16846119099) (lf 927831143905607708))) (node (node (node (lf 1597587) (lf 14631329882) (lf 1597587) (lf 1597587)) (node (lf 1941645) (lf 8265105228598277226574) (lf 1941645) (lf 1941645)) (node (lf 876579) (lf 129749620391972) (lf 876579) (lf 876579)) (lf 3490077)) (node (node (lf 1206980094170578948) (lf 819738698689347608) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1515577) (lf 122606686879780) (lf 1515577) (lf 1515577)) (node (lf 16040960235) (lf 127551134302276) (lf 16040960235) (lf 16040960235)) (lf 3227987)) (node (node (lf 14429642887) (lf 12214255656) (lf 14429642887) (lf 14429642887)) (node (lf 17248559289) (lf 129749620613188) (lf 17248559289) (lf 17248559289)) (lf 137455464243378) (lf 98966986424336)) (node (node (lf 4362346521) (lf 138550679928886) (lf 4362346521) (lf 4362346521)) (node (lf 12470404365078690807826) (lf 8707908112678497615880) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2105591) (lf 119859854393384))) (node (node (node (lf 1006706695) (lf 136353133387896) (lf 1006706695) (lf 1006706695)) (node (lf 1581231) (lf 1004393985495842824) (lf 1581231) (lf 1581231)) (node (lf 7315726437) (lf 8707664934791293583398) (lf 7315726437) (lf 7315726437)) (lf 3522857)) (node (node (lf 1140973575) (lf 105563317338136) (lf 1140973575) (lf 1140973575)) (node (lf 136901614297241) (lf 127556167467044) (lf 136901614297241) (lf 136901614297241)) (lf 1639378441600868452) (lf 3309923)) (node (node (lf 828750302635278472) (lf 13825065000) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12027736546106338197510) (lf 129749620613202) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16577880279) (lf 1080953530431176720)) (node (node (lf 1335331) (lf 13691781184) (lf 1335331) (lf 1335331)) (node (lf 2039961) (lf 7453232280287582666764) (lf 2039961) (lf 2039961)) (lf 8658034801) (lf 1597620))) (node (node (node (lf 1122313) (lf 1135030262339436640) (lf 1122313) (lf 1122313)) (node (lf 102816619602099) (lf 105012755988492) (lf 102816619602099) (lf 102816619602099)) (node (lf 6912794663) (lf 909818391979180070) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 1140973581) (lf 1134992876326158364) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550665754) (lf 122606955675690) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449927727) (lf 3375481)) (node (node (lf 85835946946058649289785356) (lf 123156980039726) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 129207314784459) (lf 747672307484622856) (lf 129207314784459) (lf 129207314784459)) (lf 17249018041) (lf 981891931351760920)) (node (node (lf 56628540203047) (lf 15034056800) (lf 56628540203047) (lf 56628540203047)) (node (lf 1794205) (lf 101159633616916) (lf 1794205) (lf 1794205)) (lf 9482761497348356702400) (lf 1116999922186387510)))) (node (node (node (node (lf 1106053) (lf 963875884313002048) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 136355548954736) (lf 1400875) (lf 1400875)) (node (lf 1827035) (lf 909828284765110308) (lf 1827035) (lf 1827035)) (lf 3490065)) (node (node (lf 11476770955) (lf 13691387920) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 14965833748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136905372803301) (lf 8560181064089500958776) (lf 136905372803301) (lf 136905372803301)) (lf 3342663)) (node (node (lf 1237015) (lf 1135019266753396764) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 108858027065412) (lf 516143) (lf 516143)) (lf 141303419347177) (lf 10939293736)) (node (node (lf 1826971) (lf 123158993993824) (lf 1826971) (lf 1826971)) (node (lf 1071978770998050958) (lf 8560090965708674318344) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 70926889558125) (lf 1080953531236483100))) (node (node (node (lf 1409359877) (lf 16107462768) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 105012756471820) (lf 61026049810471) (lf 61026049810471)) (node (lf 1990885) (lf 127551134302244) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 13758472331) (lf 1008889885857480728) (lf 13758472331) (lf 13758472331)) (node (lf 31339772715033) (lf 105015708942372) (lf 31339772715033) (lf 31339772715033)) (lf 16040943819) (lf 3359067)) (node (node (lf 13745439023113) (lf 864793387331960872) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 14966227012) (lf 581699) (lf 581699)) (lf 1675407238955417700) (lf 864780748316999696)) (node (node (lf 6510092321) (lf 918839889582620730) (lf 6510092321) (lf 6510092321)) (node (lf 47834326425623) (lf 76970377510924) (lf 47834326425623) (lf 47834326425623)) (lf 2056439) (lf 878301994572759086))) (node (node (node (lf 4764917767) (lf 1008919577168183374) (lf 4764917767) (lf 4764917767)) (node (lf 16174669969) (lf 105012487815176) (lf 16174669969) (lf 16174669969)) (node (lf 7852630117) (lf 7453313359374526644262) (lf 7852630117) (lf 7852630117)) (lf 3309867)) (node (node (lf 5301723147) (lf 9298023787849274884120) (lf 5301723147) (lf 5301723147)) (node (lf 136902151184537) (lf 12818743332) (lf 136902151184537) (lf 136902151184537)) (lf 15906726093) (lf 3244397)) (node (node (lf 3959644171) (lf 16643981352) (lf 3959644171) (lf 3959644171)) (node (lf 127007486173319) (lf 1062977062656868447) (lf 127007486173319) (lf 127007486173319)) (lf 16577650871) (lf 1134996725959720976)) (node (node (lf 417827) (lf 131954281152576) (lf 417827) (lf 417827)) (node (lf 12765696389844703002650) (lf 8560117989505461846028) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 8657969217) (lf 131953476264048))) (node (node (node (lf 9739988966106397196292) (lf 1135043458626453624) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133603213615283) (lf 76972189843468) (lf 133603213615283) (lf 133603213615283)) (node (lf 15638257863) (lf 828755794488393770) (lf 15638257863) (lf 15638257863)) (lf 3277117)) (node (node (lf 9731940489) (lf 1008905283047260188) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109979) (lf 105015306387506) (lf 138001260109979) (lf 138001260109979)) (lf 16175194343) (lf 3539321)) (node (node (lf 10537361549) (lf 864791196093382710) (lf 10537361549) (lf 10537361549)) (node (lf 8634004080183119200394) (lf 74771354386440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8389615707) (lf 1116982327987077144)) (node (node (lf 1035923583015338118) (lf 117661569302606) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 2072801) (lf 127551134302228) (lf 2072801) (lf 2072801)) (lf 3227907) (lf 112162669617210)))) (node (node (node (node (lf 1597573) (lf 1080971125838446656) (lf 1597573) (lf 1597573)) (node (lf 10994736874783047434250) (lf 1008919579919646798) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1585337444088922144) (lf 4563894308) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3293461)) (node (node (lf 11476885643) (lf 131951059927056) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669491) (lf 14965948436) (lf 135802102669491) (lf 135802102669491)) (node (lf 136355080093924) (lf 111055641018428) (lf 136355080093924) (lf 136355080093924)) (lf 3260747)) (node (node (lf 5838675991) (lf 11677319208) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 122609103093828) (lf 1564847) (lf 1564847)) (lf 1153054011731837160) (lf 13691543619)) (node (node (lf 1826959) (lf 918839889314185270) (lf 1826959) (lf 1826959)) (node (lf 6510206993) (lf 7453313342881852227592) (lf 6510206993) (lf 6510206993)) (lf 14020102025499227553852) (lf 1135014318951071772))) (node (node (node (lf 2483134469) (lf 16912449571) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 12818571346) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1892547) (lf 765703200681836582) (lf 1892547) (lf 1892547)) (lf 3227941)) (node (node (lf 112710479126669) (lf 112162266873880) (lf 112710479126669) (lf 112710479126669)) (node (lf 66524816023593) (lf 6375899172) (lf 66524816023593) (lf 66524816023593)) (lf 15772246187) (lf 3318163)) (node (node (lf 10330320810210796666888) (lf 12885426216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1663171) (lf 122608835002438) (lf 1663171) (lf 1663171)) (lf 8121147447) (lf 112161125957648)) (node (node (lf 15100813469) (lf 123157785346106) (lf 15100813469) (lf 15100813469)) (node (lf 14430036119) (lf 76969840771084) (lf 14430036119) (lf 14430036119)) (lf 2023615) (lf 927848737299611694))) (node (node (node (lf 11208302727) (lf 1008923975214694486) (lf 11208302727) (lf 11208302727)) (node (lf 16174817425) (lf 909832137216704520) (lf 16174817425) (lf 16174817425)) (node (lf 7852564517) (lf 891803990382575654) (lf 7852564517) (lf 7852564517)) (lf 3506479)) (node (node (lf 9731956875) (lf 131951596797976) (lf 9731956875) (lf 9731956875)) (node (lf 1116998273120780440) (lf 122606687125542) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16175177933) (lf 3408241)) (node (node (lf 12550643867) (lf 136353133035560) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575395639430) (lf 630578715964833800) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 66528306077753) (lf 98966986489880)) (node (node (lf 1315073083908046852) (lf 1117004870659801152) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14698504347) (lf 91262015537172) (lf 14698504347) (lf 14698504347)) (lf 17249050849) (lf 13087719478))) (node (node (node (lf 79174032212100) (lf 7084252365015470014480) (lf 79174032212100) (lf 79174032212100)) (node (lf 12349513906) (lf 76972189958156) (lf 12349513906) (lf 12349513906)) (node (lf 16577781959) (lf 1062942977796046890) (lf 16577781959) (lf 16577781959)) (lf 3440961)) (node (node (lf 1812111379) (lf 8855274910680699322396) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078618) (lf 122607895199800) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040911055) (lf 3391869)) (node (node (lf 221207) (lf 12886376512) (lf 221207) (lf 221207)) (node (lf 13758980237) (lf 74774575611912) (lf 13758980237) (lf 13758980237)) (lf 16980599027) (lf 878301993364799516)) (node (node (lf 22542605918217) (lf 136353267253326) (lf 22542605918217) (lf 22542605918217)) (node (lf 16980385949) (lf 91263491948580) (lf 16980385949) (lf 16980385949)) (lf 3293443) (lf 981891933633462330)))) (node (node (node (node (lf 1597575) (lf 1671363) (lf 1597575) (lf 1597575)) (node (lf 15772115115) (lf 1008926176989413466) (lf 15772115115) (lf 15772115115)) (node (lf 942181) (lf 129749620326436) (lf 942181) (lf 942181)) (lf 3522841)) (node (node (lf 15944059559947) (lf 7084252369413516525592) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651925158) (lf 129757338238996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8255283307) (lf 1062977062656868412) (lf 8255283307) (lf 8255283307)) (lf 3211601)) (node (node (lf 10268893319) (lf 1474600) (lf 10268893319) (lf 10268893319)) (node (lf 96718788228421268288241696) (lf 127556167467076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7986896979) (lf 878285499884830736)) (node (node (lf 2214830097) (lf 117659958689846) (lf 2214830097) (lf 2214830097)) (node (lf 184725470298128) (lf 909801896486076424) (lf 184725470298128) (lf 184725470298128)) (lf 1056879) (lf 1335336))) (node (node (node (lf 4630814725) (lf 113263389466702) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 105012487421960) (lf 16040452263) (lf 16040452263)) (node (lf 1990851) (lf 765703203903062054) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 13758472325) (lf 918834389742698520) (lf 13758472325) (lf 13758472325)) (node (lf 101717107974297) (lf 122609103093796) (lf 101717107974297) (lf 101717107974297)) (lf 13429788193594314408036) (lf 3490145)) (node (node (lf 12416393367) (lf 1080969471201902632) (lf 12416393367) (lf 12416393367)) (node (lf 1459221259480481796) (lf 1044946171204460618) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16712130803) (lf 927848735286345744)) (node (node (lf 12953329809) (lf 1135019268766662714) (lf 12953329809) (lf 12953329809)) (node (lf 1761433) (lf 6567788564747913576460) (lf 1761433) (lf 1761433)) (lf 8658067577) (lf 100067639058486))) (node (node (node (lf 11208417415) (lf 1117012567442522202) (lf 11208417415) (lf 11208417415)) (node (lf 63225878470707) (lf 1062972116733624328) (lf 63225878470707) (lf 63225878470707)) (node (lf 1892455) (lf 909818389160558630) (lf 1892455) (lf 1892455)) (lf 3277107)) (node (node (lf 13892706439) (lf 864776894657396764) (lf 13892706439) (lf 13892706439)) (node (lf 33539064422427) (lf 105014501474342) (lf 33539064422427) (lf 33539064422427)) (lf 9298240007368016167116) (lf 3277173)) (node (node (lf 8043618171440365453450) (lf 1135039055815114792) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328513094792527882) (lf 8559919828922833928200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 136905775456441) (lf 13087473688)) (node (node (lf 1315106069256880132) (lf 9298239982621621616704) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15101288653) (lf 127550328438804) (lf 15101288653) (lf 15101288653)) (lf 17249018049) (lf 981891933365026870))) (node (node (node (lf 1812045835) (lf 9664004112) (lf 1812045835) (lf 1812045835)) (node (lf 1507509) (lf 12818087956) (lf 1507509) (lf 1507509)) (node (lf 1908841) (lf 101159633649720) (lf 1908841) (lf 1908841)) (lf 3178821)) (node (node (lf 5570453523) (lf 8265006121918684200988) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311931) (lf 6375899196) (lf 68723839311931) (lf 68723839311931)) (lf 62129856946281) (lf 3359103)) (node (node (lf 1319067) (lf 13825900622) (lf 1319067) (lf 1319067)) (node (lf 5302214727) (lf 747672308961034248) (lf 5302214727) (lf 5302214727)) (lf 16846315739) (lf 10940022812)) (node (node (lf 57727112241161) (lf 131955757547606) (lf 57727112241161) (lf 57727112241161)) (node (lf 16980222109) (lf 1062940778772611108) (lf 16980222109) (lf 16980222109)) (lf 3293449) (lf 1116994973108994106))))) (node (node (node (node (node (lf 90119) (lf 112163072270400) (lf 90119) (lf 90119)) (node (lf 10920724715757726105608) (lf 131956428636256) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 778327) (lf 97860561813540) (lf 778327) (lf 778327)) (lf 3293453)) (node (node (lf 5033517067) (lf 100065222246416) (lf 5033517067) (lf 5033517067)) (node (lf 65424633258007) (lf 105015708942356) (lf 65424633258007) (lf 65424633258007)) (node (lf 13282160193960349040680) (lf 1044936275599589432) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342661)) (node (node (lf 15944596496389) (lf 131951865233436) (lf 15944596496389) (lf 15944596496389)) (node (lf 532543) (lf 127556167467068) (lf 532543) (lf 532543)) (lf 132507192107241) (lf 89619861889040)) (node (node (lf 1269911) (lf 16644472952) (lf 1269911) (lf 1269911)) (node (lf 113813078204559) (lf 6789167505832317108232) (lf 113813078204559) (lf 113813078204559)) (lf 9298289549712696230074) (lf 963877533110681628))) (node (node (node (lf 7158066364012550996100) (lf 15033720928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15839084684) (lf 8265123242996786741326) (lf 15839084684) (lf 15839084684)) (node (lf 106994141370981130044981282) (lf 7785185316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845)) (node (node (lf 1206980094371930116) (lf 864774695634141208) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35737953558569) (lf 105014769303588) (lf 35737953558569) (lf 35737953558569)) (node (lf 16846266603) (lf 129750157590596) (lf 16846266603) (lf 16846266603)) (lf 3277139)) (node (node (lf 14429905047) (lf 112162400288808) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231119008) (lf 129757338239044) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 68727597867123) (lf 819744752043212816)) (node (node (lf 6509830169) (lf 1008918478931623990) (lf 6509830169) (lf 6509830169)) (node (lf 12470512451469747699730) (lf 1044909888126124040) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2105583) (lf 123156241842216))) (node (node (node (lf 2617319431) (lf 136353133650040) (lf 2617319431) (lf 2617319431)) (node (lf 1433745) (lf 860280996443275272) (lf 1433745) (lf 1433745)) (node (lf 7852597349) (lf 801732000922091558) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 3154255887) (lf 918839887300919320) (lf 3154255887) (lf 3154255887)) (node (lf 106115288703129) (lf 127558314950692) (lf 106115288703129) (lf 106115288703129)) (lf 132507057873101) (lf 3539303)) (node (node (lf 1269787) (lf 14630469672) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 129757338239058) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577880247) (lf 1080971122617221136)) (node (node (lf 303139) (lf 113262583201856) (lf 303139) (lf 303139)) (node (lf 16711950489) (lf 8560036924712169029644) (lf 16711950489) (lf 16711950489)) (lf 8658034785) (lf 13691682979))) (node (node (node (lf 13745036271623) (lf 1117024659922944112) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617462112403) (lf 122604942032908) (lf 100617462112403) (lf 100617462112403)) (node (lf 108203214782563847118569510) (lf 8707908129171172032550) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3391803)) (node (node (lf 1140957193) (lf 95667980976156) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558541550600218) (lf 1044940128319766570) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7449731119) (lf 3424633)) (node (node (lf 10477894764999764770828) (lf 131953073193006) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 129207314800843) (lf 765686706262540296) (lf 129207314800843) (lf 129207314800843)) (lf 16712016057) (lf 1008895936929988632)) (node (node (lf 88859811084653856798556166) (lf 16107798640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980336845) (lf 4563894292) (lf 16980336845) (lf 16980336845)) (lf 3162371) (lf 1135014320695902262)))) (node (node (node (node (lf 1138821) (lf 981890282822516800) (lf 1138821) (lf 1138821)) (node (lf 32438747488267) (lf 138554572243056) (lf 32438747488267) (lf 32438747488267)) (node (lf 1827031) (lf 1044936275599491108) (lf 1827031) (lf 1827031)) (lf 3178773)) (node (node (lf 13624254603) (lf 113259361976336) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 122608834625556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117024664621465828) (lf 8560199078488010473528) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162443)) (node (node (lf 1677910035) (lf 9298167905236374257692) (lf 1677910035) (lf 1677910035)) (node (lf 1581247) (lf 122608834625604) (lf 1581247) (lf 1581247)) (lf 16175177961) (lf 107214061027363)) (node (node (lf 1237135) (lf 138552156782716) (lf 1237135) (lf 1237135)) (node (lf 1071978770998018190) (lf 828737102253850632) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 68727329366077) (lf 1116982328255512604))) (node (node (node (lf 2483101701) (lf 16107044931) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810447) (lf 12818571284) (lf 61026049810447) (lf 61026049810447)) (node (lf 1876131) (lf 129750157590564) (lf 1876131) (lf 1876131)) (lf 3522847)) (node (node (lf 86321394720901) (lf 1116976278524985368) (lf 86321394720901) (lf 86321394720901)) (node (lf 66524279136297) (lf 4228349988) (lf 66524279136297) (lf 66524279136297)) (lf 16040943787) (lf 3391835)) (node (node (lf 18143619751945) (lf 12482723880) (lf 18143619751945) (lf 18143619751945)) (node (lf 614467) (lf 122608834723910) (lf 614467) (lf 614467)) (lf 1675407239156768868) (lf 878307490117713936)) (node (node (lf 10805813401) (lf 8265006138411358617658) (lf 10805813401) (lf 10805813401)) (node (lf 12618104422856248672278) (lf 1044912086343385100) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056431) (lf 11678277678))) (node (node (node (lf 4765048839) (lf 1080977171206242382) (lf 4765048839) (lf 4765048839)) (node (lf 1581201) (lf 122604673859592) (lf 1581201) (lf 1581201)) (node (lf 7315693637) (lf 8560118003799113007142) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 3154239495) (lf 13691453464) (lf 3154239495) (lf 3154239495)) (node (lf 864792845495992472) (lf 14966226980) (lf 864792845495992472) (lf 864792845495992472)) (lf 132507057823949) (lf 3342701)) (node (node (lf 6107389979) (lf 16912449576) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575865442498) (lf 127558315049064) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 9150697582724241866934) (lf 1135014318145765392)) (node (node (lf 1368227) (lf 136352327729216) (lf 1368227) (lf 1368227)) (node (lf 12765696389844702937114) (lf 76970377838604) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 8657838145) (lf 138550546030716))) (node (node (node (lf 9740061023700435124228) (lf 7084234350616960499728) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8929061901273753084066) (lf 122604942295052) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15638257831) (lf 93463052255274) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 10805715085) (lf 102265050841116) (lf 10805715085) (lf 10805715085)) (node (lf 138001260044443) (lf 1044940128856637490) (lf 138001260044443) (lf 138001260044443)) (lf 16175194319) (lf 3187075)) (node (node (lf 10805813389) (lf 12215287862) (lf 10805813389) (lf 10805813389)) (node (lf 8634058123378647646346) (lf 909801896485879816) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8389615675) (lf 1135014318682636312)) (node (node (lf 1035927981061849222) (lf 119860592590926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1843357) (lf 765703198936973348) (lf 1843357) (lf 1843357)) (lf 3252619) (lf 112163273785402)))) (node (node (node (node (lf 1138823) (lf 1116998271643877440) (lf 1138823) (lf 1138823)) (node (lf 10994736881380117200906) (lf 1080977173957705806) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843361) (lf 108856349261860) (lf 1843361) (lf 1843361)) (lf 3326229)) (node (node (lf 13624369291) (lf 136349106503696) (lf 13624369291) (lf 13624369291)) (node (lf 101717107859607) (lf 127556167467028) (lf 101717107859607) (lf 101717107859607)) (node (lf 136355549880550) (lf 127550328700988) (lf 136355549880550) (lf 136355549880550)) (lf 3293515)) (node (node (lf 5838659591) (lf 100067638165544) (lf 5838659591) (lf 5838659591)) (node (lf 1581121) (lf 12818464836) (lf 1581121) (lf 1581121)) (lf 8255348851) (lf 119859854393379)) (node (node (lf 8191210140627507527822) (lf 9150449851752004452406) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7583948817) (lf 8560117987306438590472) (lf 7583948817) (lf 7583948817)) (lf 16980599021) (lf 107214597963816))) (node (node (node (lf 4630618117) (lf 16912769148) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 14966227007) (lf 11745452199) (lf 11745452199)) (node (lf 1892515) (lf 7453250308979743342630) (lf 1892515) (lf 1892515)) (lf 3260709)) (node (node (lf 13758505101) (lf 1008905282778824728) (lf 13758505101) (lf 13758505101)) (node (lf 66524816023577) (lf 14965833764) (lf 66524816023577) (lf 66524816023577)) (lf 9224444023324234301610) (lf 3375457)) (node (node (lf 10330428900450345598996) (lf 112163071459368) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 178127595151426) (lf 111057050419274) (lf 178127595151426) (lf 178127595151426)) (lf 7986896951) (lf 112163273441296)) (node (node (lf 10805780625) (lf 131953878499386) (lf 10805780625) (lf 10805780625)) (node (lf 1108007568553853078) (lf 76970377641996) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1958111) (lf 981891932828155950))) (node (node (node (lf 13355786375) (lf 1080981571400237142) (lf 13355786375) (lf 13355786375)) (node (lf 131954281660560) (lf 1004413776705437704) (lf 131954281660560) (lf 131954281660560)) (node (lf 6778560549) (lf 909818389160493094) (lf 6778560549) (lf 6778560549)) (lf 3522863)) (node (node (lf 9731956871) (lf 136349643374616) (lf 9731956871) (lf 9731956871)) (node (lf 1116998273120764056) (lf 1004411579695415334) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 16980484325) (lf 3482023)) (node (node (lf 14698127515) (lf 1008919572671741992) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 630578717038575624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13872528070710259515448) (lf 819744752580083736)) (node (node (lf 1315106069458231330) (lf 1135019269169315904) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 16846119067) (lf 101158828146708) (lf 16846119067) (lf 16846119067)) (lf 17249050817) (lf 112162401181750))) (node (node (node (lf 83572078723204) (lf 85771570872336) (lf 83572078723204) (lf 83572078723204)) (node (lf 12349513906) (lf 122604942409740) (lf 12349513906) (lf 12349513906)) (node (lf 16577781927) (lf 93466273480746) (lf 16577781927) (lf 16577781927)) (lf 3506497)) (node (node (lf 3422724115) (lf 9150422815860589019164) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998013082) (lf 1044940129259290680) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16040714415) (lf 3416479)) (node (node (lf 221199) (lf 112163072409664) (lf 221199) (lf 221199)) (node (lf 15906480269) (lf 6272640657369000624136) (lf 15906480269) (lf 15906480269)) (lf 16980599019) (lf 837759151358033948)) (node (node (lf 57727112241189) (lf 138552290541646) (lf 57727112241189) (lf 57727112241189)) (node (lf 2072781) (lf 91264028819492) (lf 2072781) (lf 2072781)) (lf 3318163) (lf 1008908582051905594)))) (node (node (node (node (lf 1204363) (lf 13825064995) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 1117015866581385312) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 876647) (lf 7785119780) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 15944059559941) (lf 8264843990133075312664) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925142) (lf 7785406484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315742795) (lf 1044946171204288580) (lf 7315742795) (lf 7315742795)) (lf 3244369)) (node (node (lf 12282175639) (lf 13691682856) (lf 12282175639) (lf 12282175639)) (node (lf 11806492703664705601568) (lf 127550328922180) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7718199347) (lf 734172510832263184)) (node (node (lf 4362346525) (lf 123157516910646) (lf 4362346525) (lf 4362346525)) (node (lf 1513271053890732048) (lf 1044909887320457224) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 974959) (lf 1597480))) (node (node (node (lf 9463472261) (lf 117661435715670) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 122604673466376) (lf 96218744414351) (lf 96218744414351)) (node (lf 1990819) (lf 801731997163995174) (lf 1990819) (lf 1990819)) (lf 3309863)) (node (node (lf 13758603405) (lf 9150404799263056248856) (lf 13758603405) (lf 13758603405)) (node (lf 136901614297269) (lf 12818464804) (lf 136901614297269) (lf 136901614297269)) (lf 1639371844329750628) (lf 3514795)) (node (node (lf 10805780617) (lf 1116998268757737512) (lf 10805780617) (lf 10805780617)) (node (lf 1459221259480481796) (lf 122609103437898) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16712130791) (lf 963877532305375248)) (node (node (lf 15100813457) (lf 9298167921729048674362) (lf 15100813457) (lf 15100813457)) (node (lf 16711950551) (lf 6789149493632830849036) (lf 16711950551) (lf 16711950551)) (lf 8658067569) (lf 102266662314042))) (node (node (node (lf 13355901063) (lf 1135026965952036954) (lf 13355901063) (lf 13355901063)) (node (lf 11289668611578869858322) (lf 105012488208392) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7449944167) (lf 1044926379994939430) (lf 7449944167) (lf 7449944167)) (lf 3359031)) (node (node (lf 13892968591) (lf 10469310492) (lf 13892968591) (lf 13892968591)) (node (lf 32439015923739) (lf 122606687518758) (lf 32439015923739) (lf 32439015923739)) (lf 1957999) (lf 3309941)) (node (node (lf 1286173) (lf 837768498414829614) (lf 1286173) (lf 1286173)) (node (lf 12175328519691862294538) (lf 74769206771720) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16712130745) (lf 112161126023192)) (node (node (lf 1368103) (lf 13826097230) (lf 1368103) (lf 1368103)) (node (lf 15101288605) (lf 91264028819476) (lf 15101288605) (lf 15101288605)) (lf 17248952545) (lf 1008906383028650038))) (node (node (node (lf 2885787659) (lf 112159850037264) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796967) (lf 14965571604) (lf 31339772796967) (lf 31339772796967)) (node (lf 66527500754985) (lf 1044936275599523896) (lf 66527500754985) (lf 66527500754985)) (lf 3195205)) (node (node (lf 12013723795) (lf 8855301932278463594524) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 14965833788) (lf 68723570860061) (lf 68723570860061)) (lf 7584211049) (lf 3383707)) (node (node (lf 1319063) (lf 14362771542) (lf 1319063) (lf 1319063)) (node (lf 7449731143) (lf 747672309497905160) (lf 7449731143) (lf 7449731143)) (lf 16846315707) (lf 13087506460)) (node (node (lf 31338833158153) (lf 123159932829786) (lf 31338833158153) (lf 31338833158153)) (node (lf 1135030266031079580) (lf 91267250044964) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 3326217) (lf 1135009371618508858))))))
set_option maxRecDepth 524288 in
private def p19560 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ec32b46458cf6191230ec67b0c3905ee35f817a8c4b1afc312466f8d7e1ac2306c6bf0c19186e35f861a801719bc005463b8cde18ea304c66f0c1117fe33785fe8beb1ad42fa46078d6a181a329c6d70ca51aae37486aa8da31bdc37a46af8dee1aba333c6f70ccd18be37f862e8bf31bfc2fc46ad8dfe1ab2332c6ff0cc91b1e36986dc8cdb1b4c336469f8dc61a7a349c6e30d25180e371860289d31bc4274469d8de21a72213c6ef084d179e37785e68d431bbc35045a18e061682362c7010b411b0e38285a08c5f1bf42d044e98da213a2233c6c708cd109e36184268c5b1b14213417b8c5a05ea315c62f02f518a6315817a8bf318a40bd400b8bf2002a2fac5f5001517c62f8800a8bdb17b400545e78bce002a0eec1c7089a0772172c30905c90b9e18482e687a310141e843cd880a0f321d7c407075d0ec620383b086b70cbc1ad435f865e0d7a1d4c3310751105620184149a8b06b46a248cb8622232a193c30f064d24fe0e8893e9a6b0c4469a4d5b858e34ba679c5cf19e534962518d2486d70cd41b54cf9866a33e2664c32b199135662288cd88ae70c242b94243862a090a1c8c41107210dc619a837086d30cd41b4438b88220e2a1c4c41107110e3e208838e853b0c4c14e42a186260a82151c31305450be618882f885e70c4417942f186220bc20f7c1cf03dd07ae0e781ea83e3073c0f841e9839e07a21aac33306a90ede20783b685370c4c14d429f86260a7a139c1d304e509be0e9826e84e3074c138421f83a2087a1a9c33306a50d3e199834e86a30ccc1a8436d866a0db21b7c33506dd0f6620683d899570cd4655435786660d5a262c1cf0989355e09b86bb0c331ba430c4d5581f20cf2321c6e90c85198637486609aa708641784d5182aa05c26a7c52b1a9b0cfc34286de9a9703dc19e4d498c9e19026a3c47708de15a21abc06108f20d5a21ac435003a07b26a2c4030b9e1052699cd451a6622a415489249a670acc6994d45918a264c15689349a8705240b44d4188b21252313c67b0c4d265e0d68996924706dc0a248cb8af60bca275c4ed09d6110245cc313023e0a6a453c6bb0dcf1ba437348a59172232c45382ab1149232e15b82b1124522e615c82af056a22e219ec32b0076042468e833c915f232c4574d3f8ba6134c2cd4d3d91ae01a444b49978806173c20a8cf7063d24fe19a84b508810bd618882f4925705f40c381449197232c15982a91255232e49f82ad132d22fe0c28191028922be45f88af054e232a69dc015003a01ca69cc47708e616ea130c1cd04c134de0d781449a6b15ec17a43278bae0c9a699c8bb054e23122fec6b50bf934c60e7846f03d534be18781b9064d34b6063823485ef0c4417b4d2b862215ec17b4d2988921222693c1cb00fe085a658c32f094632c4692433b806e0cea692c1cb010e085a342c6b50d09348e07c8039198a32fc08446158d6a1852690c5130a1616ea68fc2b90a55347634386178cde185a68dc42b085a161a656c4791959346618785e303820c9a36ac6f50dee1b5268bc32b0677113c19d4d1580fe338266ec44d19b9344e22884a1039601fc66c82151a23191c3184d0f8aea17442dd46978946021c22a80350d2e335435a86388d2f0cbc303869706ba0e5c05146598dde1962686c1b71a1703640794ca7994e07fc0fc8bf6994f312c0fa8c0a984f309c22a8451194d309e612844d184d0a36185828c80db00c419d806d0bf717ec33f4cf3860e33ca684c03106750dae047836a9a0f0c1c2e58cf519f63416338864f8dfe193a681c183032603ca678c6b90c431bdc31045778a6a33c22bac5770aea1102680c4ad09f107b60e781ec995b073c6564cff861e0c9a67ec14b079d33ee27081e104690e3620880df071933e6047836e99ef19dc35ec6bf0d7933d618582a719e706b41904cf186160784270823502f20a3a2b9c573029e0b9266dc42719b6130a677c0f7021533b615982ad1329076e22581da99d707d4674c1d919cf01bc672c6330bf71bc42fd4ce3999a18d2670c02b0d9b039c05145ef8d0214042f786cd097d337e2f4867c866f0cac19b4cdd8b1e130a66dc6cb0dde1b0a0ebc1c703ad33660e3803503b9335e24f84be99ab071c0ee433f86560cfa669c4a1097d334619d84c3199f1a04666c6e30d99332e2c7852c8be717cc36e852c8d1f1a3c377867c9993114c01d833e8a1b143428385ba998f03e40854cc588aa0772661c1a102f6105431486ff0d6d33060858cbf8c6e184e3698612997b1a3c37786009977045429986e58272156430d86bf0dd5197e18581130a6a0a3c03dc5590cbe1bfc372407980f6003403c4cb98ab615842dd4cb7866a32da262c46f052e01740f744c1898a106c2604cb7896a02641b6441f883e121a1c6c4f7071932d620884f7072132ce08f82bd02891a46208838c8d131bbc34745e98bd21a22323c6ef0c8d1a2e34586908d4f17cc35346c988c20d122f5c5eb0d9119762f9865c8d1717ac3454cb186ba17de2fb864c995f1a3c37786ca8bef17dc34b463d8dde18f2324c65b0c171b8c324411d8dae182a08dc11d0236009a656c06103dd0c7e183831e9957054c0ab836e83b3071c0ec4ca993ca0e64446433986560ce25aacca916aa00ac0178ba896ab32a45af803516a932a6016803300722d5a18ec1ad0639) (ReplayFast.packedGroup 6 0x1c4525844b19aa01c4525844b1b012c760388a81007a381a525ca811ba2292a583c0b704ad292e5258df70d91292e6fb807114b600bc66a8df70c721a1458e8071005e0cfa001c2db000501c60388a81156637445254aef88c2121a038c07115651a2e345835c95cf0c541878d0304ad29360698d0680e337dc5628311062a2a0418981eb086207a400b821f08ba1124038833f0cfe17ac3438609154e293427d84850aa23812526c315061e095c07180b714aa2992038ca811bda01c2525c03d006229022fdc031067e17ec037407180e21b26364844b08922aca364cb1d08ae2b12038ca811bae01c46e886c88c53198431446c99bde2cc458e8a5b009200f4189831503d207ac7018017086211745778311062a087c5738cd5160e18c416d86470bd234941a28b3b06f60db2038ca811bae1b240384a4788621372364ca810d92154418983151ba207ac22e8b29148e080c52f4a47807a291a364c55106260c546e881eb08ba1b2452682031b2237e2364c03d0d92291e0ec86330bd634a2038ca811bae38340388dd71b961b2601e832b038e0c441898315040607a40f58dd11c06380400b84311496087c28d8a4719aa18c42f4842709461b22038ca811c162a040388e0703b101c631985eb150237bc5858461091218e42fe8a811bde2c2c189830f0aaa2bc46e88a4d005e378c0384e0d9502375c56e8b289c17080c5284e0986fa0d12703c02f14a1375e5598dd71c0b380c7038e051555381e189830f0dc60b545564dd78aa237445208e0300622aac19f8acd0d06146c6eb4e0594fa04ac6a54071809201c2701c31106260c540f4801904e610cc0f5408d811a087a52ac07f014529466e88a4c8d9337bc189831503d207ac6e88043002e10c45288a5506da0dec3644e019bde0c4c18a845d08c207c402a8a5095bb00f456e4dff83b218c431c86330bd217f42f586c900de0e5c2434dfd86220c546fdc4b50132087a6fcc02f03b537de6f68a809beb128c1ae4df3889636440ed4df18812034c0bd45f58bea18e26f7c313062a11e403081f09bdb0c4c18a8d309bd7005c0604de9807a115c56e4de78c6218e431a86890c0e33341ae80a3072e12fa6f2c6390c0e029256ecd8119a90d0e230834295a7015c1aa4aa3810e128c1af4a8195462a0422b8ad295032b745518a810072335431c868519922b4a6f1c12b05a9378625484dc8c93333425e41d59bc20752001c0010006085c32482629bc318e430380a29a3f347c0844ddf80fe02926eec6030c690d1e2308049068d376e0848cbf03b136f601e8dbc9bb311b41aa4dd38a3e03f41d3496f9ba625ba6ebc6c70a551b8622a851b0a561b846eac63b19a9374e6e982a7055a22c26e9c8a30552246a6e8c313062a373e02a81e886130c242b7862e92e325d417e89709b9b37346e789f1072e224a6e7c3990726223a6e6c89513e60e545034dcb807a37266c183368a43148c2904dc78ade16526e2c03903a9370e01781ff08aa33960388ce503b133ae2e08cea81ab035406b80269b8305242b782e4851f14ec08c828e9b7f096413d4dbd88ae0cfa331c6630d8136ee1c989069b7306840a58d2d9a5a10526dbc2b1022614d41474db5824e0eda6d9c1a70271354e27b80df071d27d66828232912f06b46a944999412225c1ca89f4892f125c21484989b6315b42ca4daf82ee0b92675c41519d6164a6d6c271053d36ae01b833f1b53028c30486869b4f17ac33f4d7d8b8635f4190421d8b06087417b4da587aa065a6d1cba118b607d460e4da1835e05c26cfc2c11a31367618f816b0c4a19da6c0cd81067d17c6088810f04c219742f84d89829236220a9c15102a6009a6c4c2ff1b11366e08981389b33087c1134d97878601e26cac5450b75148629085ba9b27139c1194d918912363e2f586329b1b179c3188cd49b17052417d816a9acf0c046b34d898ade0b9a6c3c5c31b0b0c7c2ca86d10ce5360e0ec8d818c761a1a6bfc18f028935f630d81389af716141ec4d7989a211021d8c119076135de08f829e9aeb053c1e74d73823e0a826b8c05503d935be27885149adb11bc0f64d6b828601e26b4c1150271359e2e1831e9acb11e41aa4d63831203ca6b0c56d079d357e6ac8ce30985187630e86b29abb067c2e6831e9aa7173c18f4d2d99e205aa36cc6790db1186e30d86769a47334403a4d09849e01e267ec4e7046933d6353868299df15b41e64ceb8da21ae2668c05100a6065a662c4590921330e0bd86c2996313bc1c748af88a6353a382c4ef0a291b4e2b686d28e07170420a47018b2611342ca46ff8806330a37ec32b19a101b6195806c8aef0abc2bb46f7805e33aa37ac4551995197e158865e8de30c446a946ef810e32c2374c30d1a591b8e45288ae8dbb071c69146d786563422369c40519f91b2619686c88d7f00e466246b588aa33520edc1c703b51ac62e78cf48cf700ec677425f839a097a0eac1c703a90c86183832084670c3411942138396084a10bc1cb042d08560e5821486870cb41a14347865a0d1a147c30b051d079e0e481e6846b0c3411a435d865e0d72145c30b05150a26185828884c70734131431d860e0c7218dc30706350c661838318874f0cc41d34345865a0d121d1c33107450e9619883a4879f10141e7462b8cf618aa33cc67b0cf1198e33d86628caf)) (q (ReplayFast.packedGroup 6 0x18ec66c406f95362c0454d8a9514d22ae423e844b00dd2a5654d8ad7145b0154210406f80de0d5c01c8a2c86af03e41ab46858a320d5a23fc44b1b95108601f80ed00e910665a7846108c62b7c54a803b08321a1219ec03b067e19f432c80f704c236dc19e44198832108423f4a9588fa18b223fcd4f067e11fc6c14a9180720422324c6490d010d5e207841115b20d5c59748bf8816103c45f83c8948b103c2088a5306ae2912534c40f082229a2542c04719c9298e0fb820314891a162078411154918b60378a630c5a089454e462d80de298c20684110c5a0dac548462d94fe071c068844b0d0a341c5508a95065e18b45464685893e128454884b5150918b63168685066d2a5628c8a949b0b369c19f45ef888a17ba37bc0470ded3606343860914a917be2f7833e80df01bc25a865b157e01ba6b2c37d009d358e1be86cb0d121afa6abca9b157134a6224833e95b7103c2088049008e2ccc1ab8ada954b118c2308a8f954a0d5c55c4a83835a173c19085ff99ee3512037c0d1152202040378a8d089200dc19f867d0d120df435f835d0bfe2a7251fc143079117fe2518223150901be0688411081e2a3c1ab8a83153628fc5468aa1088e011c0fe802b067e1a1c2ff80e700dd341e207841108c611845418357151d1a3e347833e99b3080c0ed4b4f881e1044231846116872b541ab8b0e95bf103c2088adf06ae2cd2590c44b19b12afe1b98abe958f27ec1c989fc86d70dd41b5404f809e11941a240d181a22c82349c5ed0d261afa068cac7169e114c19f86830d8e2d0c28c80d10a55229e2e38415114e15621afc12b06bd338e02585e681a31544068812b0816103c1e44ccb822a069c2e08cc19aae1052352c2b919750d7e2a883c88003127c35286a70d261a0c1af80011a2d2d462e386fe9677011c2f34a9b881e1044555465b8136089a25ac40d08220eae04c84b506e10e16309868306710e0e1d683ab070a0e0c66140d195362d3c5a180f9164200ec664865b0d0d033606680d10bcd2bc60698d92958f00f456349f581a6139c4fa4ae98146180c2f645f38be61a0a12fc51b01ee0cfc33e86870d06196430b825e94e3093c16b4a6994e20d5c5344abf881a10441b4c4a906d12aae02b8350952f16140ad82f691830c0417f88c0950f170c2b68d848dd7113c3754a8180c2359253ecdbb120529e619b8a739b4e121a0bec17d1ac5299611b81ec94c3020424f8de694bf11b41a94a598b66145251ec163198d28b60b18cc119a90db6254836c945712d41b7496b9b1e0762053c0e7014d257e04080a29233050409e81968dbf127c28084be8d7f020424f835c8cbb1184024834483df0a440f7465b8c2e0422325c5ad0b4a166a305c54d1b6903f607e82630d7e335213fc03905b603dc10b864b0c8e19743188263083a3352046c1311bd2023212fc6c704c619ec17f852c8427115c01e8cd4811b04c40358a6b15da01c4545825f04fe2bc407b803915f61b7c66a841b083a1144591808d15c20b6c6e2826303c2196c30582128dbf2bb454580f7007218e430a810902560c4c187827b059d097e07b8039044a2c8c110845115f62b8466a82db0c62196412f46bf8cb218c228bcd670bf219c21e7c19f1b390c1633c86ec82630c44558806b1556299413d8221154e0b6c189896b00e20c544af81e1123101ae0358acd00d629941e7806b157e04c45598a7d060a2c7455843cf844a2b22182ca2b0dbd04c6035813108a62aca098cacd00d701ac22b8455165101ae54083cf00d604c453c83cf150201ac0988a6114e603e4516803d06220c4c18785190d7e076418286390c6e18543638109021614ac296819b0a2d1afe5398a2d00e2072451e41318d7e04c251ec1f314bd1afe03881c9147a3324343863b0d7d28f601e8315061e0cfc3408ccd044a095c1108b5109f6334c5744a2b8d0a33224c8c011003e0302375c33f199e12fa098ca9702622a1c2b3803d00e20c4c18782d50256050c51e804703ea33922fec42d08661252098c07103e6372a035c3cf00e21bac0f9806b16762982035c0710dd607cc07183cf007a076431c86370c2a17f4363806b199604c4038803d01c607cc0ec86390bfa01ac515413186220c4c18780ed14b203e428c8cc7021214ac29681310a2f0ac415b851705fe264228bc25906220c4c18782b1056e26440a4816b0c3e19941728dc10a2e14b2665c071007a07cc0ec86390c6e1b1c30a8313061e29cc07c8109025629e428c88a50a551bae1e78a810dd6372a182c30503b12cee071807101da28f4598c0470bf51bae03881f50dd629840768a3c8dd701c401e81c90dd628b45398a7914bf0c1435f46eb80e207d43758a2b81da297a375c07103ea00f466a80ed14560c1452c43cf94d62cc454543058a3203e4198807103920c1431886390c6e1a8430a86c7074e0ea466381090a5614b429981150ada052c0cd85bd0ab232ec37580470cde05ec2f38085079d01ae023813300d52cc61128b2315f600e458b8cd50c6e1b1c5948b1d8a32332a585c5550a55187630e813895032a0401e807103ee3722540c07103ee075c5358a81044a2c8a046c311062a12ac0464a8180e207dc23186330bd6292a528cce3097d292e280848680e32c745408b3114a2292c5408def16161184038844b040601246ff4b31963a) (q (ReplayFast.packedGroup 6 0x243617e891091e723cc48649dd8b9617044ee44af9416272c18089048437113458e415984360562120c4af04812e6622b8e5893b312e471249d58b8a2762146c2b1051926a62a68de6932b11e46e2438388120e0a2f8c1130be125564aa89a9132a27524d4c2a7056a26a24cac2af1329268e5cc89a3055e0ad44c949a393460a9c4e745078a0e3922738c5c7082939be66783369b03360419f4e6d8022006403b4e279c4e089a321c20b0c8619d2735c09505d204040ae44f98026006c03b446988d213e230dc1390c360c62652c0551ca931865db8163178505660ac82f697d3314c60a81f7192d2f7e65281f718c12f0e5ed8bdf03ee2fa25dbcbc3176e07dc5e94d4d88a600ec6a6852e9ccf0fb47334e69837e342a733c5af0b4e166c13e82a509b6093c732c9c51cbb2a0c4f2447388e607aa36cc6d91c7938ee6248b8f03ea30225ccc935129a0aac4924937926a253415b88a8848311cc1204927932e2522455c8ab126e0aa4493495592aa24dc155892697072e0c6088e3b16e52e0e5cc8e3b03e62e0a5cccb9903ea314271dc1ff03f22ff25d2ce3b18ce30ac0fa8ba49c7738ec5b981f7170538ee1018e5c937f25144a4839312951b6636c89be9beb234446a4bc79c76279a5dcc0871be92d765dc81f5178d0c9e0de832696b32d640fb8b5c9cc72ee40fe8bb09cc3046c4914e539ca60b5272fc453185930a661481fd17f139765fe81fd1855396e13e8e53852209ea5fdcbfb1ca62dc45b281fb16d1394e729820103e62e02729ce53172d2fee72d820503f207fc5fd4e5b9cb62fcc0fe8c0e9cb7080c0fa8c4e9cb3113c2248c2a9caf112c22884571945395623981ec847b11cc11e81ec9ca707dc5bd4e5187ce05725b6cc2317ee07f45b64e4f971607dc5bb4e4d8a3214b2725ce4b173e2dac0fb8b7c9c97392c60d81fd17e9392e0fa820318b139262348e4788b2124a722c20319d138a617d8e28926324ec47082fb126130e64e282b3119d301660281fd04062fba602cc0503ea30e2457c03b115d075603f81d496c300e45b04e25889e309a295cba1193a307464c80310a56341a44fc89f1c4938a60a483ce9c4b38a47124e43835a06944694a69920a29a44da4e41835a06943b34e3f82962a824e3c9cb138e27326f1c44b1bc538f62e683209b97115c6e54e3b8726277a71cc99f13420e4c4cd49c78726271a4dfc5cd0a09243e0bf818f01e5227e71481a5033e227a479c90f05fa0c04479490f937e0bec48749c3816e0de2489c56d02960f3247bc91305fa0c0447b491392260bec4e149af8b7216dc257821f135e02440cb4e37872a271a71ac5bd082921ce17e830110e538ce25284dc9c63135c2204e2f89a6375a70ec2651c3a0bd26f5c34b00c5276e0098021018100360068dea937b00d470348d191a2234a4d7c0951c4d243647e89af05fe276a478c9bd121a0bf447849bd9bee0bec4de428982260a22716c2fd11dd38ae06c838a93b3171c2e489d899d300bc6744e29835a06840d3889c9c4f12bc10f4e2388e20d3a4d8c4291c4523fe4ee88ff05fe26c24cec11502262672712c8c9033623f2711c42b09f1022e0458089032d25464a8887e9c43016c1a941198232386a70fc2651a6a38760c3829e9c37052c37f48d18726234270cc3e302b9385e0f08b809acf05246b34123853e0a7409181ec9c2b1aec20a4e1382aa384613282f482eb066c20a86bb0d7218643108175026d383e234848e95bf13d456f4e0d84da0bd2705c2ab1b4d381e22881d89c0b14cc2ac4875834221d2700c1270545254620989509bff0b0c2b44cf199e210526fcc26504f537de180831c9be3061c151428d82260a326f7c53505621562372c53502261b921d3c0f9074d339e0178a9d0092339a6f3c127054101ee03d828e8d5f1abc3394de3806a29546ee81d89bb7159c24b4dd78b5e169c2cd417582ea05a26e8c551092d0ede1db83c89b9327344d082a911a9371603081ec860b0c142ac4dc180be0ed41aa4dbb801e005c03b4db58a6a044c6614d458386065a67bc02d16d90c766a28cf70639369e29a85589b3b015c52f4241848213e26c9c1b102e1364628d80f704c5363e539833e84c303dc13041ef885a10a414881ef003209ca07ec51f01f91bf622786fc9617111c5854b4383522d0a525c4451495029e01580a699b311a466c4d8b8342105251ec0331479360e01b833e8dbf111436f4d67861a37c267dc30d19f5197e2e3865e9ab70bfc6e04d4f833e359a19dc32b06750c762e7831c9963036465847ff8bae356a3c9cd4f1b061ffc17d87929b070bf418087769a9f1fa440c82ff0ef5341e22486d692a325441ca8952842b01fc250821499cb11a423585ba94cb11bc532428d8a6a0a32448c9ff11220e544f7435180be0d4266cc4a508b2110265fc05b032d2d3e1cc89e696870c6468286e89603118c0f34aeb80e207dc0f98af691db0bec4764adf89e6110256bc09707aa0dba0d9c1b319fd2a960a58a8e954306840b44a8f834205aa534c19f1b15285e1be8a168d0b2cfc25a8aea84c3146c130406f80de18b62078411151d01be23e806f0c5914ae534868686af103c2088b4280df0d5c0378a45040600bc22581d90c6e1b1c205840f1bb604ac1e4855115be1a142954a9d805e336254ac29105a12a4665f8a9094d3) (ReplayFast.packedGroup 6 0xe4627b8333066a037c1c84b3786660cd42778390965313bc1c44b2581be32d2591c26513f1198e0d38e350cc60a3234fc5990b2e16ea1cec69f07392c7e6078de9190d2c666fb88de962f099416b4b1388ea15345694b11858222e24e0c393128925b617e8dc6921b0f9c1b845418ba215a204bc09706e1129e23a854115a5129625284a70b7523fe08982b11b6523d647f890d11ea0c044e0490d85f6243229dce57173230942228c2284c7146c13143cb806e0ec622484631b1d0ebe1b98de086830d6429d83b1075e0d041e5839109be18ba36ac2af12d916462c885058daa141257ec54d1c012bee2a18e768c53044c314828c95db052417f816a869713bc1a5838e859b177416642a98552366a570c20319cd2b7607182569567103c6ca4a9f885a137254cc661051508ee11d81ec9527115c6c1462b8616044c3154a8b830e0bd253ac5c302960f3a134c54705420a8c13482d68233171c08c4a6d8afe3832535c047089217ea51ec2b519e51d86218843904e2048a3afc7610ebe009a511c5c30b92288a51ac5b3194a0a82254c4a906dd28ce0e88226945f115c2258c869453112472f40a1806a33546ee80a0944f10c42158490944b10dc2178490943b10ec21784dc9437074471249f98a860a7a0a9c15302e101ae57d8ab306220c540358ae11bf6088c1108b11164629ac24f84511abe163c594406b965227e416d8aed00d62acc01a8b17143a1ad24fccab313f22bb40358b17006a286c50eca8b0c72185451e49f993f22acc50d80350119286e55986b5165127e631889f90c8e349c04649f98c621964211826301ee2a2a052c03302c602924dec45114a226f2438c1a5035221c237dc1cb00fe179a36dc40f08221022366c46f09251a9e22b86a396561b5a2c0cda90dad15f636b86870c121b322a2c519075114360d08cea881311b41a744078602392a200c221152d0e9615d8d188747056c2c282f4859b0b3469743658df619e418f434388da2b4a19bc37300430084220421b82b635ea000c3650a8a000420183e107c62882000c545080a100c4ff85450812100c4f8834304361514203840300020e24199850d07c2210a000c3430436101c2c48337074a101420085a70b5e16e427783bb1c922cf45a083e107462c7c71980011699101e203840313f615161dc83db080a101c1f58a1a8a1b0e24348834903120f64247c57d0b0211021eac4ef0d210d961b289f886cf03641c7421b880a101c201821b06ce0f541f58a2887ab1024203840307ba0d84512439f88a62bf21b3c21b15b90d962028403077227fa10dc21b143a086c202840307d627fa10dc3b90db60e941a1836504360f841ea83d3066a10242008403077a0eec1f28a2707461a8c353869d0d060d9c27d848f146628bc421839f0a8a1432519c21b074a289c1d186a70d063322247c3a5144e0e8c3538683066e123c10d4367866e0d0c1d28403104e0d9c247ccc915310d9e2478e0f0a8a0d9a513c3e507760ef436d83a50436114c1ea83d306ca0cd419b834316822a4c01d8a33144e123c707836788da0d9a513c335146628d42008a270a1b038c2864a338806209c2a2450d89de0d9c28685ba944f13ec2048403067e1a7c1cf46db87c2289a10dc3e1043514362f083b5070e351210dc3a507a60ee458c83a30d421b6c5198337163e0f8c1b2833506861004201884304362c9426e850d0a8b11ac2a284408437086c1d2468f88da12521b3ccbd076d0d96347836506ce289e20484030772285250ec40508060ee450e468f8812101420183b9144e0d8c50e4337874a0cdc3478cf51d1e1a6a34ac24713291a3e2238a9e866f0e943478447164a0cdc33e86a107462d12347c2251b820e943478a6d16262d2434a86a71d191a3e6e083a5088e0cdc33e86a1074629d43478b369b830dcc2018add07722792347c0370d1e2d226d2c5090b752c3601a86b49583176428a4ab589de37121a1cac11d223a2c55a8459163e28cc2148409080a10042018b210c6217a4344834316922c34589837313be27944f18dc1070e105c6d24e9195820e945928e8f0db6086c58c4e8f8d423a361d18b189d1708945364a9f953e33d620484030a020e6a4fcc405080e27e256ec40713c12b061d2844315820e8c3538683066d2b06560844315b92d2620484051d152cae343863b04252bf619f8cf507452a7e34f83368437086c57e43a38a32101420383a2811f015453240898112023c34843a5874a2caa1a1c409080e0d0a1d2ca9f074a2d22745c08106b50e9601d833919ea101420380f907493a262ef8704966307d45984a8583ea00bc5424e87911a27941ca89de9b4f07846d382090c8a1bb2741c3130a8616ea6bcc4c91af11a960d180690d4928ae04c8a2a80c301847414e85891a122c2204e8388f20d4a740c4310856125273fc8cf111a01a44a14e7d87421a7e34f868099fb034c67e4e7b860238fa73cc53f0a7a1102718c4cb1c6139de1628d72997b063c1c746bf92be32f435f4e75856e33ca010c02106dd39ce18083ce9c470d3c7118e5988ea16ea724cce5091d38960e782429bcf06a418f4dc580ea014402b838e963b0d3c02dc35500b61a42182c305064125060c480b31b2506ce16381b2925f1234245857491b70bf446d492d925e237c17d8934922323744a082ff1259)))) (q (q (ReplayFast.packedGroup 6 0x1e7c00e81b3029a005419987d50e6632c412688210f62034c27381e1046a194432786610ce20a3c3588823077e20a20d9c80504aa1cca09ac0e3002a008c09a401d802a06cc16183330c1606f44188253100a06940a6801d0cea18640f38139022a208a0f3c73300d21e7a00ec805029a33cc00e41b3906206cc12980150436030c21a83911a76079a10dcd3b031e2cdc0f3c79f0eba079c034873283cf0534199833517262e541be8820829b05340dec75d03670f1400a41798bba06f467f414d82f210d41528015029a20142ee879f055a33fc0bf80c30fa905e6397814d85661e7a09bc689177104d61e08828820f0c044cb4105830e1bc207ac3070296145a061c543054102162bd8d3e804b069471e4015802a0fdc40e40238e660e541cc8025106100563e280150786008a012c8151041008e41d882900461e7c4198015010a00940d581ad100a06cc2f08831196a1cca042c2a5056a0abc3978805086a06cc2d28d730fa9009600a83bd1046170429984150d761b0437386790ab2120c4188251147a2012011c77f1052170400a81a1082a1aec35b86610c9e008c180872f100a10d40dc82c719fe16942f08d730f3e1cbc41987b1106215dc3ea402390660054414879f0b82068420a86b90da2188435b86ad0256008c01288250ada052c3698e3f1b7236c43808cef010200cc07c81090c22180c66680a30732335a012c335043610f4012872f100a10d40dc82c719fe09e42d28d7304e5008e15a8df6802b005400ec82907d6207200ac0150e9e03d42e081a1082a1ae431086b70cca057c2018329066a0074011872f100a030c38987b310820c3410d87ef05fe15bc5768d5b1b120524042850d0066146c10785f10bf21e541278736818717040d084150d6e19940af840306520f8442e87170f6e0c340618107020a20f43fa82ff1ab636240a4850d0a36083c2f885f9049e031c3a041058b82068420a86bb0dce198430c80c50fba36dc47f8def03fa1e92062c2bb1015030e2e081a1082a1aec30c8333018604dc665811310a1030e15c87a4810b0bfc6a140239bee0adc42383e110b900762e081a1082a1b0433c801d1a9e201200ec3170e5e007408381050ada17040d084150d6e1ab40a583cd0da61aec35584030652008c09a81e7168a05340618179010a031c06480c50e1e1eb43da800b0cc60d043548dd283cf17040d084150d6e199412882bb04f209641328d5b07321fea0a6c1a10b82105436084030c561f5209ac3170e5e04d41278722826b17040d084150d82100c18681350dfe18ac08a824f06661ca209ac0d301860ccc19a824f07161cf2011c3170e5e1ee41868023018e093c3a5402383421054360840306661bfc315811510b21f9200ec5c10342105435c86211cf6201400e824f0e960e641288868803b17040d084150d72188473d88050e5e15b435d8619003a008c09a8113056204da09ac39904a21f8a011c5c10296068420a86b90c4239ec397856d100a00740b386bb0c320ccc305825100460454073813480470e6442b401d803a093c1288746803b170420a86bd08060ccc1278723061a138436140158e9e03d42e081a1082a1ae43108025003a008c00a875f07c21d942b6814b029a1c740f38e7b1849079e0f383011849079e2e081a103ce34b20a6c5c10342105435c86210ada05340f38e7b100a0e64128876a83cf026c00e8015004a008c3af85c10342105435c86d1066a058c2ca84b906f105362e087631b7103d6012801d0046005407a875307f21d7a07ac0f50f220fe442340f5834e1d3c2e080f50c32385207ac74f066603d43058413079103d607a82b905621e5a07ac1a70b82105435d86e701ea23fc0f340f5834e170420183290cc203d40a681e7022614d41468def1b6e04dc2ab81cd01ee111c0fe8463008e00b4663860f0c7a196421384151602098c35b84e30611079e3ba83f90fb1053628e85270aad03d633081a701ea04dc08987d481eb069c2e08403005a105435b86c103ce03d4085860f0cb20534412814f0faa098e29a828d04c6155a0a6c329066a086c1f287790e121dd40a68b3b1b6d079e356802d066a33bc412821b07ca1de43c3877506121564146862b1b6e08c422f80f7008a07f40f3810b0c2a18fa3a7c783066a1d3c0a5814910be086c400474f8ede069c43685c7082a1b0433c86b70ede1f9c43681a708061d3c3dd8e750e5d1d3e18685f9018e034c3a747e78666045408987e68ec70c04402824f0e3a0e541cc8763102a1daa3c3c3330a6614d43c3485190a6182c3ee450d8a1a33ac0d387528e9f1d3c5a08850996b0ccc19a83931c562082612c24f1009212e1808a74907b15bc2b687f48f2b0324063883c84eb0b1c13a47838f060fe41fd884a8f071e0c1fb879482d3067c0a581688b2715b42e18592831b06342dd429d8a860a725ccc15505e12d760428ce2969b071c01a80811b192d262e08e1a95171704696429b84ca0a7414d85ad15151b5e22786d6907b1ecc1c8883c90b7113c25f8ccf0dad216630588588fcf1f9c305885a968b0c2c18687ac96830ccc19a8e2a902b0ccc19a8b288e5f091c397473f9cc6080c5ae46c38d8614d429987298e52182c39f472f848a1cba3c3c7750c161e1a397c2490e5d202e13282768e5f0e444058815072e1cba59ec2ff1b8d) (ReplayFast.packedGroup 6 0x89c07682f91c95059e131815f0f261fa43fc8d5d0cee19bc36987f307ba1fb2051c26302be1e4c05187e90f32353c33b866f0da61fcc1ee825301fb073c0e8830913b6392c28782268147098c05080fd028e028c3cd414784c6074404d8227023b135440340fd84c6094c0a640a382922bb430f86ad1ac2203c311811d02be0ac40e783dd04a61cb44ed80c701d22f040fa8bb48143353c33986d10b8605240e8896d0c060f3a001c00303a609ec3e7400383a607441788155051a098c15885570c2218840f080030ef60a9c05080a3044a074c0e882f30b5e0bc40aa82630ef6170c1ac81b303120b6428f858f079a03f41ff878b13861bbc1ca871e81fb0ac407e83210ce2193c67e86910f0903f60d283c30ea1028e15881b303c208940b381cf18c6163c63240a184c6074c0e882f102aa155c308828d0c42000c15881b303c2051c179856b05b2089c19b81d3039e0744050827f17610286158878903a6073c0e880a30b2200d43138c37188601fc693841b09c603f405083d10dd2195c3594627806a073c0e88d25010230d46f282128b23073c0e88bef1a4a2fe2051c6470c621934303842f0876073c2c8803504262c840518c5f0a1e13722c8c1cf03a22fbc5fb80371bbd000e158826303a6074417881550aae1844146862103c20bcc2b581b305b2073c18080030c4e089c19b859117de2fe45d88d25100e19343038bf7006e028a2c8c1d3039e07442c8827f977a2eec5e284a3010e09fc5d5459186020ac401a880709aa028c409860709c216fc31c8b210d6a1642051c2b10452073c0e884d504ae038c52a80a3010230da19bc015087e10bc21d8437066d189e112851f8366074c0e781d117fa311461d816718c6128c043827f17c1000e1318301051a074c0e882f102aa188425c858f044e0f34001814d016e201a1e6c1cf03a230f2001c1cf00062ffa0b3c015087e10bc21d843702cd000e25081d10972089c04d81d3039e11440018c4682cf0dd401040038366098c407840503a60744178814705e615ac16c82b100060f34359862702ce09fc01c80f7019633543158a908007147c00180fc8c431f4c18087728c231e6c18087708aaf098c15886110aae0784310461183a60744178815505e615ac14681b30fa61f6c30887728aaf098c2ab862183a60744178815505e615ac0d9879b0f461dc4308c19f14ea180c6c3455784c60b640d981d303a20bc40aa81cf1866051c15885570ef61e242e182a7063619dc338866f0c9e33f43778d608aaf073c5fa81d11866074c179856b05b2098c2ab8c5b0be2201c1b98c5718a6349468882128be3067c6c3455784c606cc0e981d105e212e4113809b028e155c40785c31ce5155e13181d303a20bc425c8227013629d42ab809b028e2a940b5881103360f0c3ac4557813629d40e881d305e2062417985af0562187c32786ad19fa1b4c40483590d21098e12782628a3b074c0e78556851b074c0e781d105e60bc42d68df084c70a3428e825104c61d341cc886a84c718442f88251051a14743108745035610bc21b8263092209d624487cc84c717040e78bfb0f9a122413a82bb10ce1da43f082631c29188630885f1051a147415881cf073218845fd87250576122413a87270e921c6c0f084830cbd1886128842f086e1882282c5051b61188624884890e491846128828d0a3a183e39083990f51180e25c865a8be30944146851d0036004c039858384ea15de39283990f99155e161829c874b074c0e78b1085a7073c0e88c3303ea300a146c83705a60944146842f086e0c2417c850c85a709442ab82d3017e1e82169c1d1044e0fcc50e428d8f3a0a343e182750e6201a43ad428d84a2346415282b1051a367c16682750e4a031c15889870f9a1ef424181e119f63524105428d8782006c009807304a20ac40e78a2505a60a343a2874909062e040f08727074a1c92169c2b1039e1da43b68483170207843ab83a50ea90a361288a250036004c0398d1903a6073c14682d315fa1f344c385bf09061a943e4428d84a20e94146855787d6149e217843b03a213744ed8226851b0ac40e981cf03a20a3429382790aae1f840f08b7905b62dda2abc48307e6211213cc1d303a209e2293c2b1039e1fe43fe87d10906385a28ec7430f4e1f2c13a876700d2094443287cb0912218c3d387430036004c43085bf0a3a01cc3b381a3144a073c5fd82a50562074c2418cbb170221540f08afd0fbd147613a87ca8a2f0a9c45c87de8a1b073c725427583a609d2244c1d3059209da142c2cb102d0a0e1708283050a330a158c7af04920ac2223c78b05f61fda21ec72d0e560bec38f42b1887a0d043d782b10912111c42683970e8512261a087af05621d14427839510c1111e1cc83930e7510f612387ae886b3144648841583ee30421c8c1a91c790d061f5881a866b0f741b843338e7e2d645ab4329977e2ecc0fa8b5a8613006c009807485f30f0424842b181be13dc50d428f817e1354519428d83a607445cc427997160b6c5c641b382b606ca131c6611b7e0a3212aca81162635ca126c463089607dc244421b802a15fc2c18e8483cf134c28a41bd8342067c0ce888a8367074c0e8858505f105360cf819d0e5904d6093854d076d008e22c84dc803b114c19f4015802a0f04414801d196a008a00ec831026a)) (q (ReplayFast.packedGroup 6 0x74c0e2822d03ca08ac6038275045e173c44b867104ee06cc0a482e309b61c2c3178c7b0a6e114466d4277912e19c433282b103ca078400182e50ae209dc26d87a084ef074c60380030b12071463d84510e1a336a13ac2b103c2093c128860e845f0ac40f0879a84570ac40f0822b045a100c18682df0506173c0b582510f35078e0d681ab03421dec127871e82d7173c2e385cb102609d4433414f81421f7c0a382b103a6074400188cb0fee083c0a7816b04221c642c4801b038a073c00982250f4e078461f8bf518b6097412d84510f96078c5be80ed00e61d0c3ff881119b60a9c2728b4283c7114415881e1038a080c0178cd50c6218d42f38427199a033c02484e50a7212f467d865708cd05ae15881cf178207843d3414f8006074404d822709b6210a050c1e3014220443c5884303a6073c0cf81d10006232c3fb814909b6089c04d80b70e86053c33b8de706321724152829d10c5053e312816a8143074c0e88003119602840d9822f0eee053c1f38788845f074c0e88003119605240a583e70fe506ce0e981d10006232c3f681490f0105ce3f481490ef502860f182b10142031c0b9872d04a605320b9c2b10142031c0f181730e3e094c0d941738562051c05088970cee189433885cf0456032c06780c702e6100c0b281cf028e0ac411581d3187e08bc57e81d10006232c1868229086e1fb441f82e10c5e14c42998123108a0afc3e34165839e2fd40e98c3f000616240e281d109b6089c62d809b016e128422881650e0e130c07b8039199a17b2050c1e303a6074400188cb01421ddc3f485cf0fda136c113809b079d02860f18003056208a40e882770142095c269822707ee276a050c1e30006028426d8997100d0286129840303c60ac418681d3085e073c21b81d1044e026c0768e4b09222bec2a180a1054604342fc861f0ce205ac44b877a84ef000c13b825301fa1e8213bc79b0b9e1dc400182b10452074412b826389a6089c04d8e2883c7006c00983a50a3a093c1288073144a143430787a683af074c13b4147828e09440a381d70f4e1ea412783990e41075e0a381d10006006c009824f03ae21843e587ff091201cc0f18863144a120c5c541d7828e074c0e880031196093c0eb82178ff20e6439541d78006006c009821703ae01ca10bc2b1085e073c21b81d10b06078c5bb8b67171207840fb81f304f22e1c24882c309121ef20f1c42f039e10dc0e88c050922122439280690ea9075e3ff8576828f051c401414d82ce201a0a3c147029a0bec3be41b382ce1e020a6c1d11806074c63581cf18660ac4114842f086e053412b81670f420b4c0fb8b8918e603b42488bc90aa231dc01a86e082cf03f4001414d83a2300c001858909f6094c2698c7508a21304367863b03ae074400d801305a601d45c4414783a6074400188cb0fd504760e981cf19e628f4152829d0ff903f626d827e814717d454e4021912e379c3a140038006098c010815f0f2620dc0b38802804320dc051800304c600841fc87928043028c010800304c6094c13f84b90efa0fa40d980fd0fd21fcc3fb856d035a361a07ec56f04a609fc25c88031b0e06b441340a19c8220440d387588043028c13182b10452095c147877d106e098c4018263029a000c158822904ae028c14780fd03a21354113809b0f2600846a78a750cee1834050872b018e03a416984a3010e2a8c2fb821681fb098c3c9879b0f561e64050877081471e8400180fd04a6028c08e40fd84c603f40a3880681fb0ac41148257100e265c42183ef01f9047613188068147098c158822904ae0744217843b09ba089c05982630f2621243f680a10f01008600180a3023a008413183ef0f2506ce217843b03a202cc12981b280430084217843b03a2094c3be80b30367089c1f984dc8043098c158822904ae1df400a8309087e10bc21d81cf086e0a3c1ef802118ae30645ce81f50f410476001811d0365051e17c8848823b0474131879303a20a341478147044e078c17cc2fd0fd9051e42482fd028d0a3613182b10452095c1318793085e10ec0e880b305f2089a08ec2630f2610bc21d81d1051a089c08e825305f30fe426e411d856208a408e82568367028c001826303661dec3f4881104c620642e0856f03a20a3411384b91b8e1be43378d7507ca203a146c0bf100d06ce0d9883683c7135442441b38b86078c33986d10365078e0e981cf063e0c6c44b81a5054a1e9c28b87668367170c051800303a206cc2ca84b9044e265c3c580bf108506ce2b6856f0fe61ddc1f487ec828f02fc3f640a38006098c0af87930146051c0a487e9132e1fda0a3c2630006057c3c988370146051c33b86f91a9e20440d985c1034233c20a3c2630006057c3c98837014618940a386650ce21bcc6a781b383a21fa4408856f0b822a3c3018594828f19bc31282630006057c3c9883701460ac4114842f087607140e781d102ce1c443cd87e91022356c6c48a8f041e2a84369809b028e00cc07b880f044e095c26e881301c60e4c52a88090c020d842f381e318ad059e0e980a104f61efa051c8370006028c131815f0f26059c2b781b301421e6a0d9c15f04c60ac421781cf03a206cc1ee827f09720ebc2f88c57183231c4409880f045a07dc2df850484ff0ac411481d1160e089a0d9c42f039e10dc0e88527143a) (q (ReplayFast.packedGroup 6 0x82c1018a9d0c6617ac5258487164e0e641cb8377142905ae0b581910db6159c17c8a4f156e2c3c017837d065a2b542378d41164e114466a86310d122ee41108ae2865b0df4017840b082207d46b289570d1a254431d83771c0e2c9a17cc2f9063737a452142f99bd21b6c55c82f9044a2b2a17cc37d0dae19f4344824b97720884554416b816e05aa105ca4f156e0a0c722416b81c616dc2d4841105f212e40b580d10636145429d8501149e2adc50b86f706ad05ae17c80e30322102c20886db02d6293c55b8b0f08a20df437b898b142a2b5454189d30576092c698416b8322159c36d847d05f2038c205840f0822113c0b58a4314a600f41be833f1b96284c50a8a190cfa14cc2e385590bd21bb46b28645041505ae36b86870c7605ac1098ab882d7102c207841100920df4196816a85f3038c0c8840b081e104417c831b08fa1b6c2b3822514ba2b2c56d8b3308ae0df4036832d9426285450c81a70a66229a18dc41101a20c245218dcb050a29141be89de8613112420c8d07050619f42fd85e904060a14704862c85f3089459342e58c6617ac57742e1805e37ca0c8c191030a051417042e388a6352a170caf90816103c1e48af51512154428c88af15e50b7e1ca893885bb2224439889885b70cac1968b0e85a7163c37e42b18486095a14ec03b070a042a147c0310af90a360a1840b081e159c1e4428b8a322b0a144c4bb1baa1b3a13fc27f12150a1e1278dcc850b077c53181fd14850a0e023804900dd0a0628c8b1a829f2bac0a7427f9c5a23e213cc8c111360bf444e42778a22369213ac4c7099e0672131ca9704e5097602f8cbe82b7056c2c28e10835f06bc495817084b71984144422f81ba009a116c535153102be0578d92816b02d46c9422b849237ea10bc5b30b4e15a2108c4711cb1005600a8e30841f00542474153802a054a0f3c015125d079600a8e7883c700546bc41d7802a39820eac01515bd074600a8cd881ab005406a41cf802a13aa0e2c0151a1d06ce00a85748237005408d4027802a009a0cec015088106361b9836882ef1b1c3098d1e82e7174c0f3403380661afa0b5c44f00d9059e1de854e82cb30147278b6682a3069430d414f80e22b140fd8aac829b2efc0fb8bcc828f062c0c6411d83422a2a07ec2bf164503a606e834a81b3115c51440cf835a21c2065c5cf13b902861858db480e700d40ea402182a205c2002c5c91c15000e00283fb0005006e06c8690802701a407440058682074c0e8800311960ac418681cf028e00140098021049e006c3fb878b0f4e1d0c16e82db033a078406387cb15a212243ff88630c521d9a00dc021049e004c002814703a6074400188cb0562073c00d83990e561cd439082db09b607843928c4509121ffc28087490cbe1c6a00dc1e308060084127801b002600140a381d303a2000c46582b1061a1fe43a282dd05b6031c3e684890ffe219c31487688043006c0a6800503a6074400188cb0042089c26d80a105f61fb2010c1d303a2000c4658005088e006c01082fb0ff201cc1cc843c80e7074c0e88003119602dc3f6402183a6074400188cb000a111c00d80cb0f19006e0098005028e074c0e8800311960ac41288253087a006c22380210eee1dc416d81e1054e1ac433a86710cc2193c145859f0dd1008617d87ea8037074400184d304a213ec0098005028e074c46585890562073c3f4879b05b607846228bf109821b3c31d82131881004e0e981d10006232c158830d039e008400d801304a2094c3e9877b02e61cb457e80c7101a1f040eb82bd057e1d6440b811516a1006e01087df1022006c3e540138042004c3f088130f9a006e15d81d68027008400281d303a2000c4658013003610f40b3825a80370ac41148adc8027093c00983990e4d004e00d81cf00260e9428e8073144a0e643908bfb05761c92065c3990f0202dc21e40a189b61e02010c1d303a2000c4658005088e074c0e780210ee61dc454182a5056a0a743c7402183a2000c00281d311960bec3e887990bfe0472002c1d303a2000c46580a1029e00143e8877300421f4c2e78263000603f43eb4021849e094439383990fc100160a781e3028e074c0e88003119600143bb802101961fa41278251042d032e0e981d10006232c15880cb03c21e62065c1d303a2000c46582b1112e079433b87ed02ee031c06780cb0c4a0592010c1d303a2000c4658777029e051c15881cf0b3a1384273822d0ff21fc412884d304a61fa411380210136276c33b86250dde2a9462b83610fe500160a380030b120ac40e981c5039e08440d98c3f17ea09740b584e109ca20b42698c5b08a2130c66d86cf000a37520b5c1d3039e06cc61f814705c20b7c1588211029e078c201830d041e08ac11a8655045e05ec2e3816b02260a04128875918920a143e0422f8caa194c0bd82870b4108ae00182b1018e08ac26d822e84b7093c403422f900e093c39a422b839e2fd4001858918b6114426186cf0c76084c629420f83a6073c0d98c3f04b609740a382e105be0ac41078211029e100c18685cf112e079433b8671018e033c312862f0a7208ac62d81cf17ea11440a781e3028e000c2c481c519b61c2c0b287148457073c5fa8003038a136c1128bc1006a1c5457441e5912e341411a41b3828e0ac4108814f03c6100c0018589061a) (ReplayFast.packedGroup 6 0xf22105c5dd0415104612581e8881f24d44a78b19129110362e8816a85bf0b7c43d440b857a35da201cab30a9206720d3c1a710dd0fa62a5854703390f66258804c87a317142e38a06879b157c2b2804c875f148c2c341b3800606cc1c243ad93520f221d4c1e50ad10e9e2a18568874b0ffc10783d8870b17442cd43838b5a168c2b4416f82de05b402543779ca60b5a094c12900950dae2318c5486bf09a416a435b8892363a1abc44914e6360a1a5c13b027e012a1a2c31104d6022c013407b8a6a01ea1a0c2e9044d0cde129828c866312c41b8432d878a01e218dc64306410c2643e839512890be6443839513350bbe71b888885b722644fb839514150aae177821e853b15e40ae421b8622086c026428d930a25f41c989828517094c24b4285878a125a141c121020501ee0f082af00f5035606a80f2850306046bf4277929621f44a483671381097649f84ab06f1092e02e80590095085633d8d1d0039028e18a8313014601c2108c0950095082e2a18dfe8397245c4c382ab12350026004825c8393002410841c7801209da0e2c0090949065e004869e832b002465c419180122462045c009011506360048e2282ef0024691416b80123a0a0b0c00919c903e60048d2081a30024290408f80123342037c0091a71019e00481c4809b00242dd404b8012065a015c00904ba0d4a004c009038e29fa004c0670076002403783388013013407c80670096104401580091b3a00ec195840b081e103459f8a37166a0df419c829d0cfa27bc4f689df13e2207c1d683f716ba2d244fb406f8d0e1824025835903221a1453d807f014a2c22026cb4b0097012c03384530816103c28c8d5506be22ba025c04b00ce114c01d833f0cfa1a242f48411005600246ce840d168e2cbc0c68b3901a23594572808f15b1012e033845300760cfc33e8689082200ac0048d9d009601bc02680d1032229da068cb3917720df4597404d80de019c229803b067e1a04666800915ca12d459c849f009a12ec6a684fb1ba10136026806f80ce114c01d833f0d061b1c34386170cfa1a84004847d02d600ac03280f90a32331c7268d5502ee0e9c457819b0b1a32ea025c06708a600ec19f8681199a1a0c363804b00de1634068806708a600ec19f86870c2e19f43508683001211f40b5802b00ca03e428c8cc71aaa0e9c457817702c232ea068c06708a600ec19f86830d8e1a04666804b009a01be25d84230a5901362c78b048097019c00484fb092e15446a688af0b1e1464582400980122afc1ac8067007603446948681199a11240258b530d0a1404669404b8096019c01d80d11a521a0c363855516161464037404b80122afc25a8067007603446948681199a05ac025804d00df002455f806700760344694867f0bd6112420c84850a022d1a026c0670892120c5728cd3168d012e004835900ce00ec0688d290d061b1c34386170cfa1a84224802b00ca03e428c8cc70a8a39346aa83a703361b4c08a861c801307240e3806700760344694867d0bd200ac0ca8a3100ce00ec0688d290cfe1a7434186c70cfa1a242f48449083205ac037837d159e0d1414580070012013402588af0a5a0d6c14e848316920e6a0e4cabd038f37a403341959aca355a0b5c40b082204de4a4894507260e544a5825310f904ce02a8d6c80cf019c0ca837714de04cc0688ab700562a6c587816b162a0df41118b2115c604dc318413380ce04cc0158a9b161e05ac58a837d08220a3422c8af3156e251424981f308de2b520cac02b15362c3c0b58b1506fa10444ef413380562a6c587816b162a0df420889df09aa019e0158a9b161e05ac58a837d02662c9c033828d04f906161298e8680cf16dc2d4841101a21454033416b896a2b8c55f8b2709422cb40b586cb19ba2bfa0b5c4b515c62afc59384a1165a11340e5819114de00ac54d8b0f05b60a043238427042a117423282291ae22b52099c40b0822042e4c1897d07260e544c2825311090426219842d0925028e4cf81e112c9019e28089f2805700ac18d8a4e805700ac03381ff1b962a3459681330056019c0ff8dcb08aa370c542804906ad019e0338a7f0aa22adc567828b115d019e01582a5117d00ae0338ab700ce290c0b58a670146034436d8ab9009229fc195802b146206540c28411159e2b0c229828b003a03e46aa88af0cfa1a1c34186fb025e1a8430b86c715520e9c1d48cc71c9a12d40a5856d0b7a2af407980810706039c39c85e6814729fc195802b14620a0c224820b025e0cfc5678ac30cfa1a1c341828b01f21a2435086170d8e22bc1d383a90a5a042c37d8553029615b455484b5157a02042f3842503920d741c1862c80cf37a4033406d81ce01b2033ca8d049600bc0e3816b081a1044033818d14de2c541978081165a2c6c22a80f90212034414180a282131044206818d162a0cbc36d8b0f00922d32033ca6f164e356431c86070c2a11440178b1b066203e41428b15169a257c0338108850b12d468a8ae28497293c0b58a3b16562a4a105cab708923554561416b82d6064452b8abd03221a9c58a4191881a10441b5416b82d6034420c819114862adc018830908920cfc33e867f0d1217ac125839706fa121c142862c8323112c0c8803d067e372c33e8203050a1a24522837d177208845244191889610642058411149e))))) (q (q (q (ReplayFast.packedGroup 6 0xd6e12984fb06b621fa301c25309f60d6c43d8a8311010f2e2e9860286b718441ad80e717220f2c5bd435b96b62f2c018835b177d18465cb80e717990d6e2318bcd06b62f2a307cc7f171e31f46248031076109ae6048c7f18fa1244624415982b20bcc13582f7004e061c0c480628c03321c5c882031815175e12489948a3311445288cd4889f113c324833e897f146448e405b80b61022220c5d7170612fc275427984f2110446682fb1185175e6008c3103ea2e1a294c0190a511656259858686a3177c6b7406180c20d422c2c1b90bc233fa184c3091291157e6a98dcc8a3314644ba454f871e03746b642a187d20a821a8c9a9069e0d4423a82a0848713dc06f82428a5f01340e4854e8a53005c0ae824a8247048c698441d8a5e10742944557849635b2291cd6d00321d8227cc6911d0d129e6308be886832ec40b18bd4811f0d04047807106260c542434341811e01e40768341044e37f44e1434180f2088c047831305aa159c07186c900d637a40988557154d0cc61bc83d306610ae64f589c50602240204bc8f5012e14b2078c9cf0906273204bc60f0906273a047c08f05ae09ec152808f05aa0b5c149807901d603c40258df91cda36ec04b83ef07b6057204bc0971cc9071654189c4812f0fe41f0815c811f023c15283c10b51023e15f80970aca0f041dd807901e203ac736808f048e03b46dd81c506820574253807900ae0ae41aa83d30391129e03c80ed068239b46dd815d07c203ac12985d70ae90d061a0827a838b1654713843d0909025e04b8057094e01e46dd8565038a0eec15c835503920f4c1b9836e88cf25c44c440978782025c15f82a50b510b3e4c4897108cd025e2b383bb078201e407880eb1cda023c1678247044636ec04b827b04a609cc1e68585085a26c413184a90715025e03c80f101d639b404785650abe071416782471b9e088c076825301c636ec27c84db09b209ec1fc8273079a025c1f0852302b9025e15281d504c6025c30884af0c01184654189c6887710ec1bc460f8a5a23d424188f68be337a42f88ddd176e2f0c0528081193e07dc62e460793760bf4510460389a638bc28a45ff822a03d2043c5ff1bd2324c64a8c53010e31ba300c0730bff305c6018bf5010e30622fbcbdd17da2f8c5d7869717d517d64bb88eb0602263a039cde900e5055e0ab817080e72fa46378073179d17c62be8cd48bdb28ac1c6417f830e05fa2eec22b044d175e1c5836709e62b5a2a3c5c50d4903fe07f85468b5716d42d585688b7722d415989768b6f261c48e84831309145e1ec836e809f013c6de44ad8bae145a1ecc4ad07b116a64c18a8312e9168665283668b3b07541b3459583623542126c24d089625aa2a5c91d0a9625d215ccaab15a613d400d42b78572228c48d82b7130d103620682ce8b2310a452343a989ae0ea22bec03d0af916167338e328b07132c1f485819cce065a12ec431085610e412e4493886210ac249457f9872250a25ec037097915f601a80391759013e66f804e8aef37ec1bc4575978e27922b8ca7d120915ae18089aa854f0a9c4554183830605c2181c6370cda0c0a2acc94313d2120c4f34557806e36021bec37d126d155613282f50a8b16b425242e188722a7a0bfc17f02e1086e2ec821a833f080c17040f5833e03d20a9c00302a5085601d82148a4715fc2a241a183421c0a13ac00304e909ce291827280df077c037440580621602157c2af1b4d03d620280f48aa7128442d411986160462070c0e1009512fe25084be866b0cd41bc437186f20f841b842a799da0a9a2a6c8b7056624822a5c2b31165152648f851912ed151e080804a8a431484479454584da0bca153c8c7054e22f229cc8df129e0c0449a45318bb215a2290c8f10a4114b6298852c8a6f25e447689728a63244418082fb126514b647288db11b9028e05189488a4f0bec4dc41e1926a25840f08992887f079c21f4521935a23ec17f89d68a3f23a44ba83011311100e201804c883713c4239415782ae106a28ec1131af9146615a89868a2f15e4026441b8316051c0aa841a8a1b2dac6f48b9a83f314340ff81f917e914365b581f316f908162868205183607fc5cf4205840208145b5450d98fe30241018b8e898f131c6048bf503f6306a263c4c7040207cc62c4415882a314225fc44f1cde12fa282cc891bd23042275cca71721139e0ef81eb00df01c403744e58b4616bc28a437d86fa231415a88d689bb129416a44cf837e03ca263cc4903ee31fa261c3e909490bb64f289c513d637dc480427385da0404139448584f63544139415188923614242412982a222da047c08f0251102e132840a890f250c2438962897b00ec5d442b98572261a25dc54908f512d66258c0b03ee321a258c1fb04022fda15cc2b9056a22c20a6c14d17650a0e13382828957169452c44a585422c5c15144a39cfa360a248c03d08c607dc1ad448f826a0f22244cc2916dd0e761ce8d1688af115c598437d85720acc4e740878946021c1be868b1ac9121e0f0899888e30c4c0ce83e901a2048a235c98d150625da233c983132e25d20e5c1cb130e0ad436a4465824e153413282a2888f11ac2a7444184f2228221fc5d30b3510f6068827a88770f741d5442f8b8a1562212c45308ae276461741f19a8e15a42a181f0883707142c344198766) (ReplayFast.packedGroup 6 0x860c4818102e1005601083ef00420f0c1dc83c1002a093c1f584bb1285005600a80870042147c06d83c3078237e416a40df8b7a1a9206dc27f088615ac16c82ff04fd03664e68a0f0602241a065cba703ea31a2052c20303ee2e12043c021010e0f0424b408780420fac01083c10ab200ae60d8de9192d008601085670676008401582c3059209141278323044a2b9c052858506e6021a052ccad082211cc0c4838f1b9900ae01085670042005419d8223044a0a941e280a501b200ac123817d0776364c28f889f0a7212bc15f83330196036c16c8a83060607841a088f881b709e413f899d02c6330206cc0a5044a088c19d801500420a941dd8a8101b6091c0be80d908e6149c1b38539095e15c44e38df7134a283c4b48a4d13ed036e01083bb150216d206cc2bf05220bc423340a5844a088c19d801500420a941dd80a51c961842052cae7054a077c54080d904ae05f406d841108e606641b389c7063219c43278a830149036e15f829105e20b3a06cc2470abd02964b28cfd13e101ce5078a0b072627da015c21104ad0086112833b00e60084015849701b2093c12282c701b603541b980a481b732b40f581e908ee01741db40d9844a0cec5738073004200ac1fc8497002a088c15285e505aa09ec1b980d9048e06dc1d680a5081d03660dd8dcc80e7000c01084cd09b20fa401582bd057608941fc8497002a0cec11180d9121e396c25280db0a7201ca06dc3331c96025c47a827f02c60dcc2fb40d980560aec11182570422396c015c02b049e0a0206ac87d12920e644a5402b892e0b4419d8225005629c4686828c8057008419d8225005609141608373091e2654043c0a5123900ae111825705ae151c6e6402181b2008416a897b004200542c88cc50676088c11282a50792049c015817d0a4e396c2aa80db128500ae12b8e5b042100864bd80150b220cec0018223044a0af457380410042091c0be8527036e343406a81eb0056007c1b680868043089419d897b002a0b84111825715ce0af413d814100420ffc13180df01fd03661278584814b2d547258333053a122404080d9014a058c30286090c261a1c66383391841036e2908e4a81b32f0c06c858316c607dc5af402180421212033c0db045d005603383c1002a136c4a1401580ce0cec1118225054a17c4127817d1a5600542b380030996135c0f284db1c9627141fd840b150614da00ac5f1048e019c26d8995002a16bc1b38574802b000c26584d703ca1744037801503d60a4429245f189b616122dac55f04ad161665489e680cf0fb419d84db0b6a0c8c1278325048a17c415d82c707f6019c2c245f189b625ea254c38f01b612a22dac4db0b4f0a9473245478486354c1de8a80897727a44f3888d119e27842ac854688f7169c23d428f869212ea06cc0d9051d037e06f8dcc8b532dfc0fb8ba28b0b125c2438e7f0ab22e022c1cb7f1bd22d92293c90f1a0605f40d88941009501ce286807309822fd460d8a6b182913ae18984d70b05102e681858080e737a420580728983039c5da44a7917601a444344438a4e2742220ce7f0a190b7603482dc837706ec12b440b81ce2f3a201ce03075b07ac208827300dd0e865ba8c2d03fa2ffa043c2b9010d0c0e6f48bb7094e2fa45ef830316190d6e684808e867735ac17bc24f05bf050c047429d9bd22f7c5f484550be10a064c2898307322212135c5ad0b6616d420142139aa632b41214211848637320ddc243195a2c920d7c48319410516132840b0b5a0bca033c1eb00de15ec0ef807103d607a4208806f002e006414e404380860f1403340438006019c0218211035d010e0a280670086094426989a30c9635ca056c905072a240a021c1bb04a20514056804306b60fc430141bb80862fea0a2c04300ce09445fd83c3042502b603380030b0a02b40a284c909a209f413581ca828b010c05680670b0a12ac6b9811b84fa072a056c04317f6250c0218bfb00ce1614140892b04a6000c27d80ad09aa02f41ba860f09ca046c1ea8221028a0bdc0dd893115060b7a194c11b00c509ae1f48d72842724d429c89268087019c1e1827d12f6094413e84bf00ce143c135828107f20f841fb83bd04a2142c0958379044e0eac1c7846d06aa12540218443081e2d542758329067e01b4343863b042509ae12980670a1609ac1de8003050208440068dd9071e3a1a135c50f04fa02fc110825107ee12fc27d8441081d084605c80ab023634da048c0910421019e03383c104d609441be426b84d60cec5fd894284d70cec033825107e613ec13583f117f614e219dc50f06760f04033433b86760eb44a1433b84fa094415b83ad0b52019c1f782b700ce104c27d8b8309d60ca419d867f0d021a7466683a1098216242fa8b8e8b5313ec11084408427084c5b443a189f60e8403488b28b2b37a45b443ad87d6019e03383ad000617642b4853d0a7e078c1d6806706d7176410b851485d711841b5412185d61652051c1250b51019e1d6848d09161764001850b0ab6086c1248067018611c4090827d0ec1019e124825104fa25bc033807101462a0c0f04067875a094413e855b0a16000c10d848d0916019c16746159a6601ac6f48aac8a33128428c45a981ba37aa049c09306dd0eb612885a9075a1b8a308c935150625222d4c25104fa16a2177c2ef1395)) (q (ReplayFast.packedGroup 6 0xc54187805300f6095c28782270aee2552066c12d156203dc1888313062a0c3c2b382d500f6095c28782271bf60de4066412d9bd201aa091c315061e008c12b40f781360232076cded0aad0336187818306890286237812280ff03b401180e3096a053401b80cd01421a1c30480f7044601fc0fb824c81ef112401b802301c610d41b4839d09460dec2098060819b008c6078de9096902866de833f0892303a041c9950b410116229825e805b04bc0968cc2803b00b400e839f16050076226851b005a007466488af0b1a162c33e867f042a0b8c0cd86591b220524130851b01ee073401d832b019a0b9c2508427008a0c0c22f80a0808b011404185e6819b14d4185811301ee073401d832b0cd219ac33386610dce05ec362833d1bde033422f84fd093608c4274431d83fa0ec2182c1a90a6a0c12181c62b0dda37ba00ec32900390a5e14b8410846b138411a4047971e30246248047190207d418142d98d8e1bd2125c4db063908ee02c823a834f0b6420981a68423008c03c41ad835a104c44f807b049505160a2821082b3000c0ac438d81fa15521b6c5231a61016e236805a86930d8400d416b8bb605aa135c5c50b7e28420fcc1f91c75079613581e507910c7605784d300290aae128824f002a34642c24061855601ec1ad806104a6093c4e3807b1bea0d3415981a500ca0d2433a8619063a04e21a6c253137d0aae155824f04a601ec6fa89c7056626fa155c07b04a6093c4e380651bea06941558d690c3219d41a4c02519e6281a199c3330b8e17244e543339412173c4e7423f93960e644e641778666308a014c02909ea006c1964029876a13d4348818f030206241c4834d08da11e400d823f071a0d24014817704a2076e13e828082ef095c26a80af84fa25ea014c431085210dc150842106f205dc014858509f602bc0ecc25112a902be29d80af1816321c5e58c83072e322453081da815f14ec05786870d0218ec666836d19ae304421a81d886930ed427a8389069228fa1dac4f50036365a003c449000d0eb61018a9d0c6617ac2258501083e26f21d5c1df00e2003402c805d02dd0ea61ed83c887470fac1e44397896212d21c5c38b16d2303c6058a6b17e50e2e5178dcb17221bdc6254047808e31221b9c2530029093652a8c0080ff2fcc618807f189e112c126436d991e31342488c0c849b36ac25a8c871816378c6364035806a07dc12643698a02105214cc19b1acd01be2d685a500de0a621aac07b07861612182c5c9056a0c121a2c901138a0bec4d9434389520da2172c0e708ad0b761298d6a8563112c10182e5153901de2a1854080eb01d403d8076800f17ec0038404819f033c190418b84420ac20c1c18b0305021e0438410854f01e4021428d8ba61452057c0af067d0186030860a84eb15a428a853d0a7e09d2099ca071506273207fc33106f23404026402384a6008c1a183bb092d014e18783130dc5008e1238133049e094c24b8ddb092601ec6dd80530046087c07f827d078211aa07fc2a7053604a2011c0ed04a6124c02980ff0046089a094c5bb123d03fe12984970ac2156c03d8dbb00a603ac07f838f1c5616e41f1851681ff03fc1298497092601ec6dd80ed048e11a409481950af63662094c0ff04a6125c2b082dc81ff094c6ed807b049e03fc189861481ff094c28384970ab6065a029c05304a6376c13e8253092e094c1e0828c815f15f425e405380f60d6c0298253092e354c099806501fe030c086818704fa0fdc057834507820c5c03d851f132e15340944345849e25d207fc27d04a6125c1e083f707f203fa029c07b00ee01ec1ad80eb071e0fe40298253092e0fdc1e08d53146a09f407fc24f00f625bc07f434193ce22341cb89de86730f041e182d4820706240814299853207aa19bc3b507910c760898e3885572b1c4f642559a6a0e8c1ff41ff93060c744ba41d79212273c501884b1421072e4e689071402212c50740a381460f22090c3cd083103460688121009907162bd85d50b3506de0e48354808f011c5c74147840207fc5d1413b8af60e1204ac095028e12cc15540f391be242424189068163109461340a99196394203dc0f301da03cc03d81b7196602dc4bd407b81e603b407980b10152000c0eb83c507860ef4127824701e602dc12982a5128607141708a09133e25944fd89d500f503d6102894281e703d4079818f01d6248a079c0f504fa03cc09d83c507860ef407a8253048e093c0e58255146a0e3c19b41cb8396125c2db8b1e81e706dc07942e192920b8450440d3939627c44b2890513fe034c505433383e6317a07ac14301e90ca622985f281eb03d41e181b70633094c685857481eb094c00a8d0d044e0f841d589c281a7034c07a430388aa33a2170c483140d0b762d8859a834f033c0d342d9819e0b640d1888a8207063c081806685b3033c46481a78356069a168c4f11ca90b3e2d2847a85870794298427985ba09e2160c4cb0b320ea2117c059045d0a3e27a828e853b0c3c256427f859609f20e9c1d30689090e2f6824284d71694135424b835621d211fc1930b721a42070c38d132a0382117c23f03d10846132854505e506ee29481ec83330ca40134171806200ec5af41639bd22ed205cc0ab0172009a07fc98912ea260c6fb88e881c30e2c1c480dd1ca9021e125829701c1) (q (ReplayFast.packedGroup 6 0x4413840a988b2192c05082490485017622c8247085a0aac6eb864b029a01741fd83ed0282070a02ec4c508b208dc11382ab08de08ec1fd805d00230fdc008405d811638640254019885a0aac22c8dd70c960534215846f07f635b469880170032017410f8271053e089c06080ed030602a42bc83ab00f6073a060c4590c9610b41558d6d0856005c10f82271bae11bc11d8995071e053407780c107e2042a0a6c46f07f6091414e8d6d1a62060c00c805d064636b200fc01f04f503060a680170756366200fc2ab03de10b41fd8011049a396c138401188b2004400f80191ada299412380c1044d0aae22c80850af60e1424b428d8a8634c2121c497048e090a0c2c4170309024e56b8093025d004e0638012829b095c6b68e550519005600a825102990aa61488402829b13541b980290042053422084d305710a9e26182d4830b0c8c0e1405780ae0612150c2f9133d0a164e38571060201ca121c3e307ee0eec1218d530681090e2048a8104850406080827a829b143c0a6422387860ffa0a6c4d502a613541e184ef04460924269802104a2250c142851f1c96038403785d7029a0f4c1a1428592860af40f28e4b01b62a5c1ff41e583d201640f24211850a0842137c0030aba086a126c27d04dd01de03b864a82d3128422741038082040a065c0cb0741041e6a786af0da500ce129824f0066238c49e83f7020e2572019c39307ee172c03d824f113e038c1f0894f11be251c29c893502960f3c54388970cee1894337816900661b4a0c3c705019900f610b824c806300c418e4007830e001a017c03d005d02a61fe80a8828b03140a2429b818a0e320f8c44914f104862d98120831b063421a413f86c20382014c029028604fc0f88cff0bc6094414d41f18052050c13e80290286000c15084c909a20aa415381f08553097c16142a789aa1522150c029028607c413e807b03b60f1c25f41f1805207c426a83c30052050c14dc07b03b507c6014829b028607c214dc3c3005107c613e846a805301e4127825306b60844014827d0b6e0adc58f402980f2091c1ad8211053600a402a81f10106176c030429b86b609f448e4151982a054460d429784a60cb213fc24f138905560aa82650de109d606683670b0909862ed83a684bf008c196424d8bb209d211ac36700c108c65058a8313a108566b68e550a2907f62c28b291d0d07de2e183650b2507964ca8473071d055e1298ab482930cec2634077864e01ec0a480030b32165c0ab807709d6165c2cc815702920c9c03d800305821b8a0abc2530246391a0a4c3ed042a01ec1fd832703ee000c16084d7099607f425c81e5113e04cc0a4815709be25d42db86d8842b136c0fe83ed0b0907f62cb8d3e83f706b40de88fc83ef16642cb812308b21254283813083e701ec46741e7878e37320b8c03d02e100e601d803919ed03264ef88cf1202278c4e2888d13c227ac06485fe80ef0adc03b896e83c714044f341cf881a0b5a0e6c3890776016a0e4cbe51bd22f5a0e3c0030a1e10fa0ddc1e7026105be27f816e836f358c36f419b83d60db423841298ad20e0c2a184e6824b0d4c7108125025100be0178b60832f0fdc1f68e86832b193c3328daf0469064e5fd838a82ff0ecc0bf40ad815a21da016c003039d0006000802c82f700040bd4191800217e20b7c0010c5d04a60b7800c81ef236415989d0816b167c21740098012297a014c07b067601fc0148003049e136426684db098e34cc2a582a10536061c05a80da80530cec014807b00fe093c13e812880530cec03c80f70052354c0a9c3c3019903de155825701ee134c15c84c680530ef45558ad3086200a456b838702a505de25a839702ed06360c681f30402319a0c6cc2b03f62ff2003c007052d021e003808681ff001c07f4185800e06da090c0070241034600380d08307001c0dd416f800e05ba0bfc0070a5d058600383d882af001c2c04153800e0d2a004c0070011053e00381c8829b001c0e34149800e065a098c007032904be00381908117001c045412d800e0632091c00702c103e600380f8809b001c026404b800e012a08dc057084103ce06a824f129e0b8449a80d500f60df46fb80f307f2250a048c0070122087a031c1a50551008600384d309aa000c12882250a12144407b811b087a078c09180210b4e010a010c02102fe06d4020815302ae11d40314123800e000c2848511023610f40f182250042134c26a85d708ee0e3c0ab81b50199046e26a897a81ef094c03c8225099213546d0802119560f54078c3ef0199039e0788934819b06142ba408d9b4630746e58c98810313bc6a9854e80e32f9c6f48bd880d713bc02d8b2880a70cbc0408692800f0334029806b000e37a4098400780d601c417280e7000e2b12029c08d019a01ac0388053044a03dc00a84fb0236296c5208a3908c607dc1ab411b80d60334046805301ee0b7400a40f7829e2ab423f8af680a7014c1528313061e046a029c3c5054a03342d58052811b02340358311062a196c6fd80f71bd22b2207bc06b006e04b455d8ab1159a127c169400783fa001a066c12d019a2ab407b83110b72064c1898315061e04bc091896f00f6095c28783c7044e37ec1bc84f88247033407b807103be05240a6812315cd053612982a6829309fc097c12d019a2ab407b83110626) (ReplayFast.packedGroup 6 0x280401b8a0d077a04644fe400b8092283c44a83f9120e039404f809d006a281c1ca81ab12ce0684186803314020fe4483814b006a281c0248a0f0b8220ac41786b70d72193c35681910da21b4c48980fb0016045c08889fd077a2352005c05300162cf434c86ef06ba138c119404987ee0fec4838035140e16140e7807b062e265c54182fb054a37244c289b700ee387a019c03300aa01245034055912a093c4e6805507c6283a02ac89500f623541f2802280930f845a74037859a0362011c023006b0fac4f3403387ba279a011c1a50b86162418b80d9063e19dc35e89070342281a000c00f02fa364c123802304fa005411380330d2a0004214842b047607ac0f684cf0522005c10f82f50b5e0e3c198825480031a5400a82a500061674113825304821a5412786cd000200d413a8345038a0ae201ac43b06f20974142809912190006007825300561434295816303c614041d68001182900ce13e80150046003c1278049006600d47258227001e05f46c9800308b6067410e805c806b01542b380368067015401b8015044e003c123824f02fa364c12980350aba158c4a1837900660d646fd80991276238409d80ff12b60d840838958806b094c4a580370aa2005402b81b70a02307462d803517a1015e00a824f001e05f46c98003125a08740344037802a089c0078247049e243c0be8d9300f6094c16a829b1bf60a2c01b894b129a015c49880330689015e00a800f01c606dc28084811742307437b8c5a806f003c0be807b121e0b5414d80151b2600dc7254055802a089c0078247049e243c0be8d9300f6015c02a8e4b07820b5414d83eb0689015e0df807b04a6159c16a8a270536024202ac00f099e035c0d18015121e05f46c9807b01c60d4c1e082d5053637ec02a83ed0a5a06dc0c38ba115c2326a02ac25312961404015852d07e20d12024c27d002a089c011800f048e093c487807b000610a4218804900aa06fc04883c1054d015602b894304a6015c4a5845d086210a400a8227001e091c127890f02fa364c03d80030aee0a9c02a8551036e14045d0819f1839015e00a8227001e091c127890f02fa364c72585a70aee01562188429002a01ec1298003054e04ec14285650a7e10a40ea83490305012613e82531bb500de1bc83448047003c0be8a6d087210cc123824f121e01ec13e8015044e087c00b81ed06be10cc0078247087205f4536827d002a089c4878091037e37ec2168d93000606cc00a842d0866270c1d2401b802e0dc2007c01b00f6342417b802300ca094c02b8037129622a449a85cd034a0c8433a8619001e018c492400f801e250c01bc07b00460bdc684801b00ae01941298061006e01b40ef8055047a01242ac89e9119e27142e481a5063501b603d802305ee342400d805700fd00de030807b00460bdc684801b00ae091c1298dcf078200da030c2f700f6008c684801b00ae091c0078dcf00fd003e17b802304a6018410b800e80c3006c17b802304a60124007405786fa09846994049870605aa00dc07b05ee006c684827d0a95006e030807b1a120bdc011806d042e0e0c00d823500ae0d6402485d112860d841fc80331276256c4ac810711c101b617b807b048e0184041802304a60f244d4800f006d012634a807e806f121c2ac8c4e800300dc0158d070d0e18ec54e8c1708c2054433e85e90cba0dec1a385330092154c6018aaf0c12111404d84c1087617bc670806d06fe0e0405383d10946127403e800102e906de19d81db193a325c00a8205036d076e60d8451173e1a8c64b41b79b96306a0c3cc1b183a2ed460b81b7183105e660d81f11829055e0ab827d052e09441fc854882af0fe4128827d005211aa099c021095504560108704807f00fc0ab40eb84a2034a03ac021030d00a61298d96801f0454099805500ea003c51680eb047a091c34a838f03da08d421880290669045608a813380f20f0c0ed4115822a01ec12783a313521b8c03f4115822a093c03d894d1296171403283a3135222941f583f90066227c17089290dca22b208ac0790786035207ac2bd091d025601082268073077401c863708460b62003c007012a012a069c4bf054a09f2034c45b0339008628784d509a609440348021057101a626a8015005203d202bc04d0766015a01ec3c100d200f40698253032e0b6a069c0cd07ee01ca034c3c1019a01a41fc857080d30f0412980ad07820fe4066403d87760f041e2803d09f63734127806911a213ec6e6815f0b12271c6a78df70cee27c44fd8115048e05e40698965041a2a5c14c89b480d313ec6e688d100d2271c159834c80d313ec143403d878203341e28069054a00f46fa8a0703421b0433c8d4f139a082c4df82ad134101a61e283c1077601a40f78dcd049e04ca0f7c3c104a6094417740699c86353c6fb867511a6281c4fd861904a635a444980690611073e12789cc8387354c0f240398b1e00e20b4c58f02d1068e03d808f1cd1058e0b18bce8307034413d417980f6094c46989cb12ca281c4f889f5004903be0a6829108e60054154851501de095a0a6c29106460c9420140ed802a176413787048183159c12881791a32076a054c02f19a9017612e834480731144144401f84a2023a00cc03917b5004e0d18012802300441fb801e8023004402e8018802310b415583fb0152)))) (q (q (ReplayFast.packedGroup 6 0x177c08e84df0186048411083f302220a94011802109f6077c07782f304a2036c286802b00d2015e02b8915168624d2013c0270186044400b82510492022472985d9057e139a044c2d7007b176408a803c80e31284375851916d9009e0618111002e0084013813709de045409285e105aa0f2422d8127051e09a40318363044204d2013c0c3002e008c03884ef022a022409285e105aa0b5c1e480e915fa1194725826701b602ec0134071817e008c07b80ad04a2101c05b406780ce0f5200bc3c30186094401180d5002e0a942074017804213ec00b82210a1a00ac034c203183a007660185531829005e01180c304a2035406d8111001e007415e82cb054a026c2578017049208840eb82f304b239c454186bb13260784116401d8186035412880230a3e030c1288069004201c448e802b0a1a392c1018a95183a307c60a801d180d01a606182510046176416283c7024a045420d80d50a3e01a2061c0eb01ca156c0a5804304fa01f424685d90492030a0a5c50b01cb0394075c0eb0442001c01084fb0a0a052c6098c0b180205a4604414b89f637a4645803918f905260a28c0b039200d40958c850dba322a0a2c595172104fe68c8251013d04ee1018c5e826b13cc25b412987ee04a41f6809e8253092c6eb80c702e500ee0a48e4a803b00ec00e40ed89de03b2072c02106d501160a080e4807700ec022412580422b02090c02106a10476010851482330084744411180421392008c1110021030e23780c2809b05fc02640fd81fa0512067c0cf069d045e2d68120822703546ed410987f20d5406ac3f9078601ee12885a680d3392c09b40118212004400a827c801f01ec0d6800f01a90046008811100d10046010806907860f04008406980420282008c2b7001609ac034898912f625d44c3839107ba0ee418386750ce226044bf86e7002104460e080150bc633fa087c21300dd042626d8021013d040e11f806081ff32b40e1402f9cb634c2007c1a9001d006615d824503d1001e0b8802f0031000600080068027000400940ad800202b207dc00103cd03de00082da81e7000415040e580020612001c0030205038e001819881b300040fe40d78002126206ac00103f5032600080c8819f000409240c7800606ea062c001032d02e600180b88187000c0cd40b780020bba05ac001075502ce000818a810f000404340af8002069a053c00104f102860008280813f00042c240678006019a04ec001094d026600080d48107000473f407f800234f203ec003043501ee00081bc80f3000c107400d8002003203bc001112101ce000899080df00046e6406d8002095a034c0011109009e001802680c7000c0ce40618002222202ec0011131015e000887c80ab000444740538002220a012c0011125003e43c80018002094c0054001801e0fac00040118ada14cc0b78e04801f000400782a500f609fc2e680110a02233c1e0802513d219d437383b91c0a278200bc40101b50046000827f0782003c4f482a500f6233c01286750dce069400880b50db100461e082530ab1000600b80110002260a00bc24f002e25d40078047854a2a0a00bc0010023003c12782a5016e3992007c24f00a6003c05b8e65138a07cc1598942801f014c007801103620fe418c401180aa003c123825300a601ec07180110792125c00b81930d2a04d41fb81e50ae9005e0088253092e003c02980010a3e0814079802a8023015400780e300221a5400b80010a3e011a00bc011002e0fdc4a140178776003c34a825317f6124c6ec846d00c60f8c1fb801706de2c72008c011048e014c12980570ba20174030806307ee09d2031c2530212000c2d781d107090186029800f04a6038c10b8bfb04ed0176698812880af004412380571a62079401e4057801e000428f81f91239004602a800f048e243c12985430186015c2a080110d99015e4fc82590186015c07e851f00a607fa02bc1df00f6014c44f82530016036c02e89cb11f227444d585cb00ae1adc6c5405d83be094c029800b0b9a0c8433b86710d7a199402e8253137201cc2b989eb027e281202ec25300a6002c02b89b5034223ba02bc6650ade356c0ca88e680ab01ec000854a80a7014c05b80ae80a70004024c3eb12f500de1f58942806b003c03c4033851a0282003c23700de095c15d8323064a08bc2398006804709441f683cb038e034c1998e8107c602141fd809b04a60fdc0668cf900d627141de80cf0cee18945418a688027226400983c513d60fe40118a0b062e253c07b890b03520c8433b86bd1b15008e1e0801383520c5c06983210cee1af44f58013142206a41ee8e711415004e18b80d3140a08c44f583f31216052c20981a9062e034c19086710c9e19dc3068307049225a4063817b078620e441a894f004213ec46c8013021e044404d809f013a179c34d839b15e20834113400b806a0124507800b00f6003c46a8033139a008c1fc81b101660c62019c24f001700d42c28035140e22540d58049141e00cc50083f9120e002c4e681cb01b2041c04e8a8703ee127c226839519ae32bc1ae400b806a0124507889507f2241c0198a010296281c122896700160c34063811d00662804483814b006a281c0248a0f0b820bfc4c289b7018a268401b88d502261bfa01bc907141e0bfc4db8985018a268401a8a070066) (ReplayFast.packedGroup 6 0x2e9400280131bd200e420e8e4d035d004600f8de90046003e00f80650676003c6f48148801f003c01a83c501a5003e00b803500420b1c008800f00ca37a40a482010056373c0168229046e328c0138bd28057091416381b919fe16942d18e1d023e00440224017806a0084163802d006d003e19d8035001e01040088a2d008e005a007ca2d006a011c112802b001e0cec00bc18d0076005a015c00d145a1084028802b09ee00bc01a4047805a28b415280379bd205da00bc0650292046c0168c4f191a013c1bd83c3002d007e01b801e807b00f41f58962807b259401e8052808b35c42188091145a089a002c0051c9500a6241807e804b0a9416382bd00062a0c014802514122524182899e8047051c30040038046000a013cd1318f1008e1f6893507720f0c1e08023004d010e13e802180920082020c0c1001d00fe01f8a0b07d627aa01fc05d007b0e64005403b8a02002a019cb710a022dca001c003020500c6001810e8003000c000400b8006002a017c00301f500b600182108057000c059402980060b82011c00301cd008600180a0803f000c04c401d8006025a00dc0031bb5005e001806e801f000c24b400d800601b2004c09f0007000c13e801c800b005c5d24003800609441fc800307c200740018021000a0de40118359001e007c16a8009001a00a422d8249003600ac08a8363044e09ec115826d05d2018c1678387025d00ae03b80b7020e02b200dc003000a00840f581e901fe10c400d4029801e007c16a800f0bfa001400e800300420de4011801f044e09ec289850b01a20ef42234023800a008404285dc803f007400f82650006001401085dd06f1007e00e82bd001e00241e48afd0bae002400780f5003b00741fb8002803b000c1fc82510a3e003c12880d3001207fa007c00f0079005e2c7801387420294065400f8a16003c2b3825f0085003e245848d026201e42ad807d0ace031c00783af049200ca007c55b0bb2000c002802102c20de2006ca1113a21724009400987d6000e00183c300f60032001c251002e0024480800f01060fd40da85df119e000c00682a5000a00844e281a514460c8433a86191aa204e4086811d024226bc11340178782003e12880830006003400b800f05ad005e0068017138a023c0048901000604441e58e13003a181c286401d801a011c4e24017801a271405788cf054a0b540948a83134e1474510400f8bb201d2004c2510106057c00682df00060f2c15c850c800700241e1825100120ee4004800f000601ac1f783a9018a0322007c56700190026004850b001a000c002804101b2033402d83d500ce06241de81cd04a20b5414182d6801b0024128800f0006005c07081528007002400180430bae0074040800c803b003408a8003001a002402185d7023213bc00285d90bc2174c1c7818901a605140418da105d9000e0068003054a094408c8e64800700340028021000603b42ee40038a26007400685fd1d0200240028ad7012604bc1e9800301f2048c14a8166803b09442b382d7001a00140108227045628ac076815b05a9005e0048042801f020c2bf8144801b32dc006400986760a5c0148009002e076409f89c50a9200744cb800e803b202c1a240178052397412889c4801f287c15a8952801b001404a4009806a03540ab4005800a00a4004800d04fa042a006c03f000900260028143003e0016128800d002e030c2b38005019a00241e182d705aa09ec13283450059002600680f1000b02fc0618045000a003400b80c30ace002416b82d504f60a4c1328267052a022c025815d07ae03e2004c0c3027a022c09780170a16144c2b385fd049202f41e1810b04f60af4080802f04e601340714005802e030c2b38023000a09441e18e810bfa0b5c16a827b04ca0a5407c858707ba00b41ef8344800b062400b800d030200240618567004603dc06b800504a200c2002c5bd08fa0a941288113001e02dc19086750dce042c00282bd01e5003600b800d005600742368375165100ae006837507a90076061802b028204f41288017022604ac00680230312088411d80dd017a007406d851f03a60bc200ec021016213ec286801d011900ae015800d0186005c2b3802307c20dd407083d51652063c08b868f01f2346c12884dc80570fac006c00d002e030c2b38e810046094416b82d506ee09ec6fc8267052a03e41d7802d068a0f7c05180b8801b005c28980c3004600840898073001a0884124821504a2044c01589430256008405884fb0bea143400e8da28057044c2b385fd04f60af41318222804f01844e889cf1392037c462401d804e2a1400e40279866154c6294017804e250c01380c3002e00ac01d81190bbe04740908417000e017c725825100ad017e05a82d080af030c1108023004213ec15c80ab02da021c5d2807102c900ee03a85d90bc200c624782d4805b020c286402b8bae094406180270266005c011802b00ea250c06685d91c960b5416b83c9066e0a8c23280e904ce02e406d402b8222177c08c814f019d009e0618111002e009c2ef8119023a13b4034802b06a6017c128802d077e04b2016c02105aa09a422d802c805701a401385df023a137c061812104420fcc08882a50046094405e802b01b6056428f402b84a213ec01d850d0056015c175803102f20ac46494069804e)) (q (ReplayFast.packedGroup 3 0x5c00783ed07ee399200bc2650432041407e4001801a00840008017057e0ce4018401786ee004e0848021057a00340098221002d004e010801d1c96003411382190472036c009812e803b008415e800d0002005e1e180308027392c13d8e6b07ce0d12008c0070016081c0148208801f001c053801d16e1001e003827b0041001e010827d0036008400382450022007c009800f05960ce4012400f8022007c0098007048a000c1528259067237a400580af001e38f454181df0cea234c12d899e802700441488de9001f003c0fa813a801f003c2d4400780860054006814d003e010400780b1015218dc36380071c96) (q (ReplayFast.packedGroup 2 0x1404281807f055e0272001c2c90016091401e84e1003e0aec16382a503be32b400c847300220164320838f0c9e33f437480548003007c0008005001e0004009800d0006008416a8155002e0fe400440179c960fb401f82fd07e626ca007c001001e00160948005007d003e01080011c96004c00682a505aa) (ReplayFast.packedGroup 1 0x86005400d800700420cec00082c9003e0aec163800b048a00f40018ba50066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19560 : (runProg 6 (evenMask 217) (s19560,get4 s19560 0) p19560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h82 h84 h86 h88 h94 h100 h106 h108 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19560 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4512,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z985,(R (R Z5780 u36 36) u100 100),Z985,Z985⟩,⟨Z2401,(R Z7190 u82 82),Z2401,Z2401⟩,Z3372⟩,⟨⟨(R u1 Z201 1),(R Z4780 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1344,(R Z6106 u74 74),Z1344,Z1344⟩,⟨Z2658,(R (R Z7642 u94 94) u122 122),Z2658,Z2658⟩,Z3635⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5148 u36 36) u38 38) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1516,(R Z6500 u94 94),Z1516,Z1516⟩,(R u40 Z2871 40),Z3882⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5546 u26 26) u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1984 40),Z6776,(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u127 Z3164 127),(R Z4154 u38 38)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4560 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5813 u38 38),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u49 Z2515 49),(R (R (R Z7251 u82 82) u98 98) u105 105),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3452⟩,⟨⟨(R Z268 u22 22),Z4920,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1392,(R (R Z6168 u74 74) u122 122),Z1392,Z1392⟩,⟨(R u49 Z2707 49),(R (R Z7756 u98 98) u105 105),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨(R u79 Z550 79),(R (R Z5231 u26 26) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1631 u24 24),(R Z6560 u98 98),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2953 113),(R Z3982 u84 84)⟩,⟨⟨(R u15 Z762 15),(R (R Z5614 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z6837 u94 94),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,(R u63 Z3247 63),(R (R Z4218 u38 38) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R Z4604 u38 38),(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1168,(R Z5962 u82 82),Z1168,Z1168⟩,⟨(R u113 Z2540 113),(R Z7322 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3508⟩,⟨⟨Z295,Z4991,Z295,Z295⟩,⟨Z1426,(R (R Z6211 u82 82) u105 105),Z1426,Z1426⟩,(R (R Z2777 u22 22) u38 38),Z3764⟩,⟨⟨(R u108 Z610 108),(R Z5267 u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1765,(R Z6663 u105 105),Z1765,Z1765⟩,(R u127 Z3050 127),Z4032⟩,⟨⟨(R u79 Z794 79),Z5706,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6921 u94 94),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u63 Z3267 63),(R Z4378 u26 26)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4710,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1259 u26 26),(R Z6030 u74 74),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2597 49),(R (R Z7361 u98 98) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3575⟩,⟨⟨Z349,(R Z5069 u84 84),Z349,Z349⟩,⟨Z1465,(R Z6310 u98 98),Z1465,Z1465⟩,(R u63 Z2815 63),Z3849⟩,⟨⟨Z682,(R (R Z5454 u36 36) u100 100),Z682,Z682⟩,⟨Z1899,(R (R Z6738 u74 74) u98 98),Z1899,Z1899⟩,(R u108 Z3114 108),(R Z4088 u38 38)⟩,⟨⟨Z922,(R (R (R Z5755 u36 36) u38 38) u100 100),Z922,Z922⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z7066 u74 74),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,(R u127 Z3299 127),Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4522,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z992 u24 24),(R (R Z5784 u36 36) u100 100),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7227 u82 82) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3380⟩,⟨⟨(R u65 Z221 65),(R (R Z4849 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,(R Z6124 u74 74),Z1362,Z1362⟩,⟨(R Z2671 u36 36),(R Z7650 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3642⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z5155 u36 36) u100 100),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6532 u94 94) u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u88 Z2889 88),Z3902⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5550 u26 26) u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2024 u104 104),(R Z6782 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3177,Z4170⟩⟩,⟨⟨⟨Z35,(R (R Z4576 u36 36) u100 100),Z35,Z35⟩,⟨Z1129,Z5853,Z1129,Z1129⟩,⟨(R u113 Z2525 113),(R Z7269 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3460⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4927 u36 36) u84 84) u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1400,(R Z6176 u82 82),Z1400,Z1400⟩,(R u113 Z2732 113),Z3706⟩,⟨⟨Z562,(R Z5243 u84 84),Z562,Z562⟩,⟨Z1659,(R (R Z6566 u98 98) u122 122),Z1659,Z1659⟩,(R (R Z2988 u26 26) u42 42),Z4000⟩,⟨⟨(R u15 Z766 15),(R Z5623 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2108 u42 42),(R (R Z6884 u74 74) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3251 127),(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4618 u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5972,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u49 Z2544 49),(R Z7332 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3521⟩,⟨⟨(R u15 Z309 15),Z5008,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1433,(R Z6226 u82 82),Z1433,Z1433⟩,(R u86 Z2783 86),Z3794⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,(R (R Z6671 u105 105) u122 122),Z1808,Z1808⟩,(R u127 Z3061 127),Z4042⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5711 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6935 u94 94),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u63 Z3271 63),(R Z4398 u26 26)⟩⟩,⟨⟨⟨Z158,Z4724,Z158,Z158⟩,⟨Z1265,Z6040,Z1265,Z1265⟩,⟨(R u113 Z2621 113),(R Z7396 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3593⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5105 u26 26) u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1490,(R Z6346 u122 122),Z1490,Z1490⟩,Z2829,Z3861⟩,⟨⟨(R Z694 u46 46),(R (R Z5472 u36 36) u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1918,(R Z6752 u82 82),Z1918,Z1918⟩,(R Z3119 u122 122),Z4110⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5759 u36 36) u38 38) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u110 Z2383 110),(R (R Z7134 u74 74) u98 98),(R u110 Z2383 110),(R u110 Z2383 110)⟩,Z3318,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4538,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,(R (R Z5788 u36 36) u100 100),Z1038,Z1038⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7236 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3415⟩,⟨⟨(R u65 Z232 65),(R (R Z4863 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,(R Z6140 u74 74),Z1369,Z1369⟩,⟨(R Z2695 u84 84),Z7685,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3663⟩,⟨⟨(R u15 Z517 15),Z5191,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6538 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u88 Z2900 88),Z3931⟩,⟨⟨(R u79 Z753 79),Z5587,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2029,(R Z6819 u98 98),Z2029,Z2029⟩,(R Z3198 u46 46),Z4184⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4580 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R Z5886 u82 82),Z1148,Z1148⟩,⟨(R u113 Z2530 113),Z7295,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3488⟩,⟨⟨(R u86 Z285 86),(R Z4968 u26 26),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1404,(R (R Z6190 u82 82) u94 94),Z1404,Z1404⟩,(R u113 Z2743 113),Z3739⟩,⟨⟨Z577,(R Z5254 u84 84),Z577,Z577⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6590,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3018,(R (R Z4010 u36 36) u100 100)⟩,⟨⟨(R u79 Z786 79),Z5660,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2214 u44 44),(R Z6901 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3256 127),(R (R Z4332 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4648,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5994,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u49 Z2548 49),Z7341,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3539⟩,⟨⟨(R u15 Z318 15),(R (R Z5013 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1442 u84 84),Z6243,(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u86 Z2792 86),Z3820⟩,⟨⟨(R u79 Z645 79),(R (R Z5277 u38 38) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1813 u100 100),(R Z6710 u122 122),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3071,Z4050⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5716 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2321,(R Z6990 u94 94),Z2321,Z2321⟩,(R u127 Z3291 127),Z4422⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4747,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1286,Z6068,Z1286,Z1286⟩,⟨(R u113 Z2632 113),(R Z7436 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3614⟩,⟨⟨(R u88 Z396 88),(R Z5129 u38 38),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1494 u94 94),(R Z6454 u98 98),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u127 Z2841 127),Z3868⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R (R Z5522 u26 26) u36 36) u100 100),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1923,(R Z6761 u82 82),Z1923,Z1923⟩,(R u63 Z3137 63),(R Z4122 u84 84)⟩,⟨⟨Z969,(R (R Z5764 u36 36) u100 100),Z969,Z969⟩,⟨(R u110 Z2388 110),(R Z7175 u82 82),(R u110 Z2388 110),(R u110 Z2388 110)⟩,Z3323,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1051 86),(R Z5794 u38 38),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u49 Z2509 49),(R (R Z7240 u82 82) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3434⟩,⟨⟨(R u65 Z239 65),(R (R Z4867 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1376,(R Z6159 u74 74),Z1376,Z1376⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z7695 u94 94) u98 98),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3670⟩,⟨⟨(R u15 Z531 15),(R (R Z5223 u26 26) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1627 u24 24),(R (R Z6547 u98 98) u105 105),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u49 Z2920 49),Z3959⟩,⟨⟨Z758,(R (R (R Z5608 u36 36) u38 38) u100 100),Z758,Z758⟩,⟨(R u40 Z2050 40),Z6827,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u110 Z3217 110),(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4587 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1158 88),Z5954,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u113 Z2534 113),Z7304,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3495⟩,⟨⟨(R u86 Z290 86),Z4980,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1414,(R Z6200 u82 82),Z1414,Z1414⟩,Z2753,Z3759⟩,⟨⟨(R Z590 u44 44),(R Z5260 u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6608 u105 105),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u63 Z3036 63),Z4017⟩,⟨⟨(R u79 Z790 79),(R (R Z5671 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6914 u82 82),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R u127 Z3261 127),Z4364⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R Z6006 u105 105),Z1235,Z1235⟩,⟨(R u113 Z2568 113),(R Z7350 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3553⟩,⟨⟨(R u79 Z335 79),(R (R Z5020 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1447,(R Z6272 u105 105),Z1447,Z1447⟩,(R u86 Z2798 86),Z3832⟩,⟨⟨(R u79 Z658 79),(R Z5303 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,Z6715,Z1871,Z1871⟩,(R Z3096 u44 44),Z4078⟩,⟨⟨(R Z887 u22 22),Z5747,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2347 u105 105),(R (R (R Z7042 u74 74) u82 82) u94 94),(R Z2347 u105 105),(R Z2347 u105 105)⟩,(R u127 Z3295 127),(R Z4436 u38 38)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4764,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z6098 u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2636 113),(R Z7450 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3619⟩,⟨⟨(R u1 Z415 1),(R (R Z5138 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1499,(R Z6492 u122 122),Z1499,Z1499⟩,Z2855,Z3878⟩,⟨⟨(R u15 Z735 15),(R Z5538 u26 26),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1973 u98 98) u104 104),Z6766,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,(R u127 Z3153 127),Z4144⟩,⟨⟨Z978,(R (R Z5774 u36 36) u100 100),Z978,Z978⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z7180 u82 82),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,Z3327,Z4502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4514 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,(R (R Z5781 u36 36) u100 100),Z986,Z986⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7191 u82 82) u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3375⟩,⟨⟨(R u1 Z206 1),(R (R Z4803 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1355,(R Z6108 u74 74),Z1355,Z1355⟩,⟨Z2665,(R Z7644 u98 98),Z2665,Z2665⟩,Z3637⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R (R Z5149 u36 36) u100 100),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z6511 u94 94) u105 105),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,(R u40 Z2873 40),Z3884⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5547 u26 26) u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1989,Z6777,Z1989,Z1989⟩,(R u127 Z3165 127),(R Z4156 u38 38)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4568 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5816 u38 38),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u49 Z2518 49),(R (R Z7254 u82 82) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3455⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4923 u26 26) u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1393,(R Z6170 u82 82),Z1393,Z1393⟩,⟨(R u49 Z2719 49),(R Z7766 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3699⟩,⟨⟨(R u79 Z555 79),(R Z5236 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1649 88),(R Z6562 u98 98),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u113 Z2956 113),Z3992⟩,⟨⟨(R u15 Z763 15),(R (R Z5615 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2104 u42 42),(R Z6845 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3248 127),(R Z4234 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4606 u38 38),Z88,Z88⟩,⟨Z1181,(R Z5964 u82 82),Z1181,Z1181⟩,⟨Z2541,Z7324,Z2541,Z2541⟩,Z3510⟩,⟨⟨Z300,Z5001,Z300,Z300⟩,⟨Z1427,(R (R Z6212 u82 82) u105 105),Z1427,Z1427⟩,(R (R Z2778 u22 22) u38 38),Z3765⟩,⟨⟨(R u108 Z611 108),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1786 u36 36),(R Z6664 u105 105),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z3051 127),Z4034⟩,⟨⟨Z810,Z5707,Z810,Z810⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6922 u98 98),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u63 Z3268 63),(R (R (R Z4382 u26 26) u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,Z4714,Z139,Z139⟩,⟨(R Z1260 u26 26),(R Z6032 u74 74),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2598 49),Z7375,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3579⟩,⟨⟨Z353,(R Z5070 u84 84),Z353,Z353⟩,⟨Z1467,(R Z6312 u98 98),Z1467,Z1467⟩,(R u63 Z2821 63),Z3854⟩,⟨⟨Z688,(R (R (R Z5464 u36 36) u38 38) u100 100),Z688,Z688⟩,⟨Z1900,(R Z6745 u74 74),Z1900,Z1900⟩,Z3115,Z4092⟩,⟨⟨Z923,(R (R (R Z5756 u36 36) u38 38) u100 100),Z923,Z923⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z7079 u74 74),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,(R u127 Z3300 127),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z995 u24 24),(R (R Z5785 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7228 u82 82) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3395⟩,⟨⟨(R u65 Z225 65),Z4855,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1363,(R (R Z6130 u74 74) u98 98),Z1363,Z1363⟩,⟨Z2678,(R (R Z7651 u98 98) u122 122),Z2678,Z2678⟩,Z3644⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5156 u36 36) u100 100),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6534 u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u88 Z2892 88),Z3903⟩,⟨⟨(R u79 Z749 79),(R (R Z5551 u26 26) u38 38),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2025 u104 104),Z6790,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3182,Z4174⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4577 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,Z5875,Z1141,Z1141⟩,⟨(R u113 Z2526 113),(R Z7290 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3463⟩,⟨⟨(R u86 Z281 86),(R (R Z4928 u38 38) u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1401,(R Z6182 u82 82),Z1401,Z1401⟩,(R u113 Z2733 113),Z3719⟩,⟨⟨Z565,(R Z5245 u84 84),Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6567 u98 98) u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2989 u26 26) u42 42),Z4002⟩,⟨⟨(R u15 Z767 15),(R (R Z5653 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2203,(R Z6885 u74 74),Z2203,Z2203⟩,(R u127 Z3252 127),(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4620 u38 38),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1216 88),Z5978,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u49 Z2545 49),(R Z7333 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3522⟩,⟨⟨(R u15 Z314 15),Z5010,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1436,(R Z6228 u82 82),Z1436,Z1436⟩,(R u86 Z2788 86),Z3810⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,(R (R Z6672 u105 105) u122 122),Z1809,Z1809⟩,(R u127 Z3062 127),Z4044⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5713 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2312,(R Z6972 u98 98),Z2312,Z2312⟩,(R u63 Z3272 63),(R Z4406 u26 26)⟩⟩,⟨⟨⟨Z162,Z4726,Z162,Z162⟩,⟨Z1267,(R Z6062 u98 98),Z1267,Z1267⟩,⟨(R u113 Z2622 113),(R Z7412 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3595⟩,⟨⟨(R u88 Z385 88),(R (R Z5106 u26 26) u38 38),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1491,(R Z6348 u122 122),Z1491,Z1491⟩,(R u127 Z2834 127),Z3863⟩,⟨⟨(R Z695 u46 46),(R Z5509 u26 26),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1919,(R (R Z6753 u82 82) u94 94),Z1919,Z1919⟩,Z3124,Z4112⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5760 u36 36) u38 38) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z7149 u74 74),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,Z3320,(R (R Z4474 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4542,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1045 u22 22),(R Z5790 u38 38),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2454,(R (R Z7237 u82 82) u122 122),Z2454,Z2454⟩,Z3417⟩,⟨⟨(R u65 Z233 65),(R (R Z4864 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,(R (R Z6147 u74 74) u105 105),Z1370,Z1370⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7688 u94 94) u98 98),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3665⟩,⟨⟨(R u15 Z518 15),Z5192,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6539 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u88 Z2903 88),(R Z3938 u38 38)⟩,⟨⟨(R u79 Z754 79),(R (R Z5598 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z2038 40),Z6820,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R Z3200 u46 46),Z4186⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4584 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),(R Z5915 u98 98),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2531 113),(R Z7296 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3489⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4969 u26 26) u36 36) u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1411,(R (R Z6194 u82 82) u98 98),Z1411,Z1411⟩,(R u113 Z2744 113),Z3741⟩,⟨⟨Z579,(R Z5257 u84 84),Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6596,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3024 63),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5663 u36 36) u38 38) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 Z2223 108),(R Z6905 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3257 127),(R Z4336 u38 38)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4676,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5996,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u49 Z2549 49),(R (R Z7343 u94 94) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3540⟩,⟨⟨(R u15 Z320 15),(R (R Z5017 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1444 u84 84),(R Z6254 u98 98),(R Z1444 u84 84),(R Z1444 u84 84)⟩,(R u86 Z2794 86),Z3823⟩,⟨⟨(R u79 Z646 79),(R (R Z5281 u38 38) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1814 u100 100),(R Z6712 u122 122),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3082,Z4052⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5717 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u110 Z2329 110),(R Z6998 u98 98),(R u110 Z2329 110),(R u110 Z2329 110)⟩,(R u127 Z3292 127),Z4426⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4756,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1287,(R Z6078 u105 105),Z1287,Z1287⟩,⟨(R u113 Z2633 113),(R Z7441 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3615⟩,⟨⟨(R Z401 u104 104),Z5134,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1495 u94 94),(R Z6456 u98 98),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u127 Z2846 127),Z3873⟩,⟨⟨(R u15 Z728 15),(R Z5528 u26 26),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u110 Z1958 110),(R Z6762 u82 82),(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R u63 Z3140 63),Z4138⟩,⟨⟨Z972,(R (R Z5765 u36 36) u100 100),Z972,Z972⟩,⟨(R u110 Z2389 110),(R Z7176 u82 82),(R u110 Z2389 110),(R u110 Z2389 110)⟩,Z3324,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4554 u36 36) u38 38) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1057 86),(R Z5802 u38 38),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u49 Z2510 49),(R (R Z7245 u82 82) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3437⟩,⟨⟨Z247,Z4909,Z247,Z247⟩,⟨Z1388,(R Z6160 u74 74),Z1388,Z1388⟩,⟨(R u49 Z2701 49),(R Z7703 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3689⟩,⟨⟨(R u79 Z539 79),(R (R Z5224 u26 26) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1628 u24 24),(R (R Z6548 u98 98) u105 105),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u49 Z2921 49),Z3974⟩,⟨⟨(R u15 Z759 15),(R (R Z5609 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z6829 u94 94) u98 98),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,(R (R Z3225 u94 94) u122 122),(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4588 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1161 88),Z5956,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u113 Z2536 113),Z7305,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3496⟩,⟨⟨Z291,(R (R Z4981 u36 36) u100 100),Z291,Z291⟩,⟨Z1421,(R Z6202 u82 82),Z1421,Z1421⟩,(R Z2774 u38 38),Z3760⟩,⟨⟨(R u108 Z600 108),(R Z5264 u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6618,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u63 Z3037 63),Z4018⟩,⟨⟨(R u79 Z791 79),(R Z5676 u38 38),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6917,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u127 Z3263 127),Z4368⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4692,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1247,Z6018,Z1247,Z1247⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),(R Z7351 u94 94),(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,Z3557⟩,⟨⟨(R u79 Z341 79),(R Z5061 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,Z6288,Z1452,Z1452⟩,(R u86 Z2799 86),Z3842⟩,⟨⟨(R u79 Z660 79),(R Z5309 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1893 u38 38),Z6719,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u108 Z3105 108),(R (R Z4082 u36 36) u100 100)⟩,⟨⟨(R Z888 u26 26),Z5749,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R (R (R Z7043 u74 74) u82 82) u98 98),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,(R u127 Z3296 127),Z4450⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z4773 u84 84),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R (R (R Z1339 u74 74) u82 82) u94 94) u122 122),(R Z6100 u122 122),(R (R (R (R Z1339 u74 74) u82 82) u94 94) u122 122),(R (R (R (R Z1339 u74 74) u82 82) u94 94) u122 122)⟩,⟨Z2645,(R Z7586 u94 94),Z2645,Z2645⟩,Z3620⟩,⟨⟨(R u1 Z421 1),(R Z5139 u38 38),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1503,(R (R Z6494 u94 94) u98 98),Z1503,Z1503⟩,Z2859,Z3879⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5542 u26 26) u36 36) u38 38) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,Z6767,Z1977,Z1977⟩,(R u127 Z3154 127),Z4146⟩,⟨⟨Z979,(R (R Z5775 u36 36) u100 100),Z979,Z979⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z7185 u82 82),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,Z3352,Z4504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4516 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z990,(R (R Z5782 u36 36) u100 100),Z990,Z990⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7199 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3376⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4816 u26 26) u36 36) u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1356,(R Z6112 u74 74),Z1356,Z1356⟩,⟨(R Z2668 u36 36),(R (R Z7646 u98 98) u105 105),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3639⟩,⟨⟨Z460,(R (R Z5153 u36 36) u100 100),Z460,Z460⟩,⟨Z1553,(R (R Z6512 u94 94) u105 105),Z1553,Z1553⟩,(R Z2881 u24 24),Z3885⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5548 u26 26) u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1990,(R Z6778 u122 122),Z1990,Z1990⟩,(R u127 Z3166 127),Z4158⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4572 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5824,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u49 Z2520 49),(R (R Z7255 u82 82) u98 98),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3456⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4924 u84 84),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1394,(R Z6172 u82 82),Z1394,Z1394⟩,⟨(R u113 Z2727 113),(R (R Z7767 u98 98) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3701⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1650 88),(R Z6563 u98 98),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R (R Z2961 u105 105) u122 122),(R Z3994 u26 26)⟩,⟨⟨(R u15 Z764 15),(R (R Z5616 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2105 u42 42),Z6881,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3249 127),(R Z4236 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4614 u38 38),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5968,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u49 Z2542 49),Z7330,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3515⟩,⟨⟨(R u15 Z305 15),(R (R Z5002 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1430,(R Z6222 u82 82),Z1430,Z1430⟩,(R (R Z2779 u22 22) u38 38),Z3773⟩,⟨⟨(R Z612 u74 74),(R (R (R Z5269 u36 36) u84 84) u100 100),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1788 u36 36),(R Z6667 u105 105),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3056 127),Z4038⟩,⟨⟨Z811,(R (R (R Z5708 u36 36) u38 38) u100 100),Z811,Z811⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6924,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u63 Z3269 63),(R (R (R Z4384 u26 26) u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,Z4718,Z141,Z141⟩,⟨Z1262,(R Z6034 u82 82),Z1262,Z1262⟩,⟨(R u49 Z2610 49),(R Z7376 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨(R u40 Z357 40),(R Z5072 u84 84),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1470,(R Z6328 u105 105),Z1470,Z1470⟩,(R u63 Z2824 63),Z3858⟩,⟨⟨Z692,(R (R Z5469 u36 36) u100 100),Z692,Z692⟩,⟨Z1905,(R Z6748 u82 82),Z1905,Z1905⟩,(R u108 Z3116 108),Z4104⟩,⟨⟨Z935,(R (R (R Z5757 u36 36) u38 38) u100 100),Z935,Z935⟩,⟨(R u110 (R u106 Z2381 106) 110),(R (R Z7108 u74 74) u98 98),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,Z3316,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4530,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5786 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7230 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3397⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4859 u36 36) u38 38) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1364,(R (R Z6132 u74 74) u98 98),Z1364,Z1364⟩,⟨Z2684,Z7657,Z2684,Z2684⟩,Z3651⟩,⟨⟨Z512,(R Z5164 u38 38),Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6535 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2896,(R Z3907 u84 84)⟩,⟨⟨(R u79 Z750 79),(R (R Z5555 u26 26) u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2027 u104 104),Z6815,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3188,Z4178⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4578 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,Z5879,Z1142,Z1142⟩,⟨(R u113 Z2527 113),(R (R Z7291 u82 82) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3465⟩,⟨⟨(R u86 Z283 86),(R Z4933 u84 84),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1402,(R Z6186 u82 82),Z1402,Z1402⟩,(R u113 Z2738 113),Z3733⟩,⟨⟨Z567,(R Z5247 u84 84),Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6568 u98 98) u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2990 u26 26) u42 42),Z4006⟩,⟨⟨(R u15 Z768 15),(R Z5654 u38 38),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2204,(R (R Z6891 u74 74) u98 98),Z2204,Z2204⟩,(R u127 Z3253 127),Z4320⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4634,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1218 88),(R Z5990 u98 98),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u49 Z2546 49),Z7335,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3524⟩,⟨⟨(R u15 Z315 15),Z5011,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1439,(R (R Z6230 u82 82) u122 122),Z1439,Z1439⟩,(R u86 Z2789 86),Z3813⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1810,Z6703,Z1810,Z1810⟩,(R u127 Z3063 127),Z4046⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5714 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2318 u46 46),Z6979,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u63 Z3273 63),(R Z4410 u26 26)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4732,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1268,(R Z6063 u98 98),Z1268,Z1268⟩,⟨(R u113 Z2623 113),(R Z7424 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3602⟩,⟨⟨(R u88 Z391 88),(R Z5111 u26 26),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1492,(R Z6410 u98 98),Z1492,Z1492⟩,(R u127 Z2837 127),Z3864⟩,⟨⟨(R u110 Z706 110),(R Z5510 u26 26),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1920,(R (R Z6754 u82 82) u98 98),Z1920,Z1920⟩,(R u63 Z3127 63),Z4114⟩,⟨⟨(R Z966 u84 84),(R (R Z5762 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R Z7171 u74 74) u122 122),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,Z3321,(R Z4478 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4544,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1046 u22 22),(R Z5792 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R (R Z7238 u82 82) u94 94) u98 98),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3418⟩,⟨⟨(R u65 Z237 65),(R (R Z4865 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1371,(R (R Z6148 u74 74) u105 105),Z1371,Z1371⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z7689 u94 94) u98 98),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3666⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6540 u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2906 u104 104),(R Z3939 u38 38)⟩,⟨⟨(R u79 Z755 79),(R Z5599 u38 38),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z2039 40),Z6821,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R Z3201 u46 46),Z4188⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4585 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1154 u24 24),(R Z5931 u105 105),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2532 113),(R Z7297 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3491⟩,⟨⟨Z288,(R (R Z4970 u26 26) u38 38),Z288,Z288⟩,⟨Z1412,(R (R Z6195 u82 82) u98 98),Z1412,Z1412⟩,(R u113 Z2745 113),Z3756⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6600 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3025 63),(R Z4014 u38 38)⟩,⟨⟨(R u79 Z788 79),(R (R Z5668 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z2224 108),(R (R Z6906 u82 82) u94 94),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3259 127),Z4340⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4678,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1228 88),Z5998,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u49 Z2550 49),(R Z7344 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3542⟩,⟨⟨(R u79 Z328 79),(R (R Z5018 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1445 u84 84),(R Z6256 u98 98),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u86 Z2795 86),Z3827⟩,⟨⟨(R u79 Z647 79),(R (R Z5283 u38 38) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1815 u100 100),(R Z6713 u74 74),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3086,(R Z4066 u26 26)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5723 u38 38),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u110 Z2330 110),(R (R Z7037 u74 74) u82 82),(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R u127 Z3293 127),(R (R Z4432 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4757,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R Z6079 u105 105),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R u113 Z2634 113),(R Z7442 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3616⟩,⟨⟨(R u1 Z411 1),Z5135,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1496 u94 94),(R Z6472 u105 105),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u127 Z2849 127),Z3874⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5532 u26 26) u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u110 Z1959 110),(R (R Z6763 u82 82) u122 122),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u127 Z3151 127),Z4140⟩,⟨⟨Z973,(R (R Z5766 u36 36) u100 100),Z973,Z973⟩,⟨(R u110 Z2390 110),(R (R Z7177 u82 82) u94 94),(R u110 Z2390 110),(R u110 Z2390 110)⟩,Z3325,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4556 u36 36) u38 38) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1058 86),(R Z5807 u38 38),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u49 Z2511 49),(R (R Z7246 u82 82) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3439⟩,⟨⟨Z249,Z4910,Z249,Z249⟩,⟨Z1389,(R Z6164 u74 74),Z1389,Z1389⟩,⟨(R u49 Z2705 49),(R Z7730 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3690⟩,⟨⟨(R u79 Z543 79),(R (R (R (R Z5225 u26 26) u36 36) u84 84) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1629,(R Z6558 u98 98),Z1629,Z1629⟩,(R u49 Z2926 49),Z3976⟩,⟨⟨(R u15 Z760 15),(R (R Z5611 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z6831 u94 94),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,(R u63 Z3234 63),(R (R (R Z4214 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4592 u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1162 88),(R Z5958 u74 74),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u113 Z2537 113),(R Z7306 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3498⟩,⟨⟨(R u86 Z292 86),(R Z4982 u38 38),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1423,(R Z6204 u82 82),Z1423,Z1423⟩,(R Z2775 u22 22),Z3762⟩,⟨⟨(R u108 Z601 108),(R Z5265 u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6619,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u127 Z3045 127),Z4020⟩,⟨⟨(R u79 Z792 79),(R Z5679 u38 38),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6919,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u63 Z3265 63),(R Z4370 u26 26)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4704,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1248,Z6024,Z1248,Z1248⟩,⟨Z2594,(R Z7354 u98 98),Z2594,Z2594⟩,Z3559⟩,⟨⟨(R u79 Z344 79),(R Z5062 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1455,(R Z6290 u122 122),Z1455,Z1455⟩,Z2800,Z3847⟩,⟨⟨Z669,(R Z5311 u84 84),Z669,Z669⟩,⟨(R Z1894 u38 38),Z6728,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3106,(R (R Z4084 u36 36) u100 100)⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5751,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u110 Z2376 110),(R (R Z7050 u74 74) u82 82),(R u110 Z2376 110),(R u110 Z2376 110)⟩,(R u127 Z3297 127),Z4452⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R (R Z1340 u74 74) u82 82) u94 94) u122 122),(R (R Z6102 u74 74) u82 82),(R (R (R (R Z1340 u74 74) u82 82) u94 94) u122 122),(R (R (R (R Z1340 u74 74) u82 82) u94 94) u122 122)⟩,⟨Z2647,(R (R Z7633 u94 94) u98 98),Z2647,Z2647⟩,Z3632⟩,⟨⟨(R u1 Z426 1),Z5144,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1504,(R (R Z6495 u94 94) u98 98),Z1504,Z1504⟩,Z2860,Z3880⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5543 u26 26) u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1978 40),(R Z6768 u94 94),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3162 127),(R (R Z4150 u36 36) u100 100)⟩,⟨⟨Z980,(R (R Z5776 u36 36) u100 100),Z980,Z980⟩,⟨(R u110 Z2394 110),(R Z7186 u82 82),(R u110 Z2394 110),(R u110 Z2394 110)⟩,Z3357,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4518 u38 38),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z991 u24 24),(R (R Z5783 u36 36) u100 100),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7216 u82 82) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3378⟩,⟨⟨(R u1 Z213 1),(R (R Z4828 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1357,(R Z6122 u74 74),Z1357,Z1357⟩,⟨(R Z2670 u36 36),(R Z7649 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3641⟩,⟨⟨Z470,(R (R Z5154 u36 36) u100 100),Z470,Z470⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6522 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2886,Z3895⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5549 u26 26) u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2016,Z6781,Z2016,Z2016⟩,Z3175,Z4168⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4574 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5828,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u49 Z2524 49),(R (R (R Z7256 u82 82) u98 98) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4926 u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1399,(R Z6174 u82 82),Z1399,Z1399⟩,⟨(R u113 Z2731 113),(R (R Z7768 u98 98) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3703⟩,⟨⟨(R u79 Z557 79),(R (R Z5238 u38 38) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1655 u94 94),(R Z6564 u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2966,Z3998⟩,⟨⟨(R u15 Z765 15),(R Z5621 u38 38),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2107 u42 42),(R Z6882 u122 122),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3250 127),(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4616 u38 38),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5970,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u49 Z2543 49),(R Z7331 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3517⟩,⟨⟨(R u15 Z308 15),(R Z5003 u38 38),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1432,(R Z6224 u82 82),Z1432,Z1432⟩,Z2782,Z3792⟩,⟨⟨Z618,(R (R (R Z5272 u36 36) u84 84) u100 100),Z618,Z618⟩,⟨(R Z1789 u36 36),(R Z6668 u105 105),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3057 127),Z4040⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5709 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2287 108),Z6929,(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u63 Z3270 63),(R (R Z4386 u26 26) u38 38)⟩⟩,⟨⟨⟨Z146,Z4722,Z146,Z146⟩,⟨Z1264,(R Z6036 u82 82),Z1264,Z1264⟩,⟨Z2619,Z7395,Z2619,Z2619⟩,Z3591⟩,⟨⟨(R u40 Z366 40),(R (R Z5092 u36 36) u100 100),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1471,Z6338,Z1471,Z1471⟩,(R u63 Z2826 63),Z3860⟩,⟨⟨(R Z693 u46 46),(R (R Z5470 u36 36) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1911,(R Z6749 u82 82),Z1911,Z1911⟩,(R u108 Z3117 108),Z4106⟩,⟨⟨Z940,(R (R (R Z5758 u36 36) u38 38) u100 100),Z940,Z940⟩,⟨(R u110 Z2382 110),(R (R (R Z7118 u74 74) u94 94) u98 98),(R u110 Z2382 110),(R u110 Z2382 110)⟩,Z3317,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4534,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1037,(R (R Z5787 u36 36) u100 100),Z1037,Z1037⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7235 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3412⟩,⟨⟨(R u65 Z227 65),(R (R Z4860 u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1366,(R Z6136 u74 74),Z1366,Z1366⟩,⟨(R Z2694 u100 100),Z7664,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3661⟩,⟨⟨(R u15 Z513 15),Z5189,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6536 u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u88 Z2898 88),Z3914⟩,⟨⟨(R u79 Z751 79),(R (R Z5558 u26 26) u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2028 u104 104),(R Z6818 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3195,Z4182⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4579 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1145,(R Z5883 u74 74),Z1145,Z1145⟩,⟨(R u113 Z2529 113),(R (R Z7292 u82 82) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3467⟩,⟨⟨Z284,(R Z4935 u84 84),Z284,Z284⟩,⟨Z1403,(R (R Z6189 u82 82) u94 94),Z1403,Z1403⟩,(R u113 Z2739 113),Z3735⟩,⟨⟨Z576,(R (R (R Z5248 u36 36) u84 84) u100 100),Z576,Z576⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6580 u105 105),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2991 u26 26) u42 42),Z4008⟩,⟨⟨(R u79 Z785 79),Z5659,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2212 u44 44),(R Z6898 u74 74),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3254 127),(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4638,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5992 u98 98),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u49 Z2547 49),Z7340,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3536⟩,⟨⟨(R u15 Z317 15),(R (R (R Z5012 u36 36) u38 38) u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1441 u84 84),(R (R Z6232 u82 82) u122 122),(R Z1441 u84 84),(R Z1441 u84 84)⟩,Z2791,Z3817⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1812 u100 100),(R Z6708 u122 122),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z3068,Z4048⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5715 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2319 u46 46),(R (R Z6982 u94 94) u98 98),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u63 Z3274 63),(R Z4418 u26 26)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4740,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1283,(R Z6064 u98 98),Z1283,Z1283⟩,⟨(R u113 Z2624 113),(R (R Z7434 u94 94) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3613⟩,⟨⟨(R u88 Z393 88),(R (R Z5128 u36 36) u100 100),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1493,Z6438,Z1493,Z1493⟩,(R u127 Z2840 127),Z3866⟩,⟨⟨(R u110 Z712 110),(R (R (R Z5511 u26 26) u36 36) u100 100),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1922,(R Z6756 u82 82),Z1922,Z1922⟩,(R u63 Z3128 63),Z4120⟩,⟨⟨(R Z967 u84 84),(R (R Z5763 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z7173 u82 82),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,Z3322,(R Z4480 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1048 u22 22),(R Z5793 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u110 (R u108 Z2493 108) 110),(R (R Z7239 u82 82) u94 94),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,Z3420⟩,⟨⟨(R u65 Z238 65),(R (R Z4866 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1375,(R Z6158 u74 74),Z1375,Z1375⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z7694 u94 94) u98 98),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3668⟩,⟨⟨(R u15 Z530 15),(R (R Z5222 u26 26) u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1606,(R (R Z6546 u98 98) u105 105),Z1606,Z1606⟩,(R u49 Z2917 49),Z3954⟩,⟨⟨(R u79 Z757 79),Z5606,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z2040 40),Z6826,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u110 Z3211 110),(R Z4204 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4586 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1156 88),(R Z5950 u122 122),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u113 Z2533 113),Z7299,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3493⟩,⟨⟨(R u86 Z289 86),(R Z4975 u26 26),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1413,(R (R Z6196 u82 82) u98 98),Z1413,Z1413⟩,Z2750,Z3758⟩,⟨⟨(R Z588 u44 44),(R (R Z5259 u38 38) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6607 u105 105),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u63 Z3031 63),(R Z4016 u38 38)⟩,⟨⟨(R u79 Z789 79),(R (R Z5669 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2241 u105 105),(R (R Z6907 u82 82) u98 98),(R Z2241 u105 105),(R Z2241 u105 105)⟩,(R u127 Z3260 127),Z4352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6000,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u49 Z2551 49),(R Z7345 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3543⟩,⟨⟨(R u79 Z331 79),(R (R Z5019 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1446 u84 84),Z6260,(R Z1446 u84 84),(R Z1446 u84 84)⟩,(R u86 Z2797 86),Z3830⟩,⟨⟨(R u79 Z648 79),(R Z5288 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,(R Z6714 u82 82),Z1817,Z1817⟩,(R Z3094 u44 44),Z4070⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5724 u38 38),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u110 Z2331 110),(R (R Z7041 u74 74) u82 82),(R u110 Z2331 110),(R u110 Z2331 110)⟩,(R u127 Z3294 127),(R Z4434 u38 38)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4758 u36 36) u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z6080 u105 105),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R u113 Z2635 113),(R (R Z7443 u94 94) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3618⟩,⟨⟨(R u1 Z414 1),Z5136,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1497 u94 94),Z6482,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u127 Z2852 127),Z3875⟩,⟨⟨(R u15 Z732 15),(R (R Z5533 u26 26) u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u110 Z1970 110),Z6764,(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R u127 Z3152 127),Z4142⟩,⟨⟨Z974,(R (R Z5767 u36 36) u100 100),Z974,Z974⟩,⟨(R u110 (R u106 Z2391 106) 110),(R (R Z7178 u82 82) u98 98),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,Z3326,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4557 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,(R Z5812 u38 38),Z1075,Z1075⟩,⟨(R u49 Z2514 49),(R (R (R Z7247 u82 82) u94 94) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3451⟩,⟨⟨Z258,Z4917,Z258,Z258⟩,⟨Z1390,(R (R Z6167 u74 74) u122 122),Z1390,Z1390⟩,⟨(R u49 Z2706 49),(R Z7745 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3691⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5226 u26 26) u38 38) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1630 u24 24),(R Z6559 u98 98),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2932 49),Z3978⟩,⟨⟨(R u15 Z761 15),(R (R Z5613 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z6836 u94 94),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,(R u63 Z3241 63),(R (R (R Z4216 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4598 u38 38),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R Z5960 u74 74),Z1167,Z1167⟩,⟨(R u113 Z2538 113),(R Z7321 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3505⟩,⟨⟨(R u86 Z293 86),Z4989,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1424,(R (R Z6210 u82 82) u105 105),Z1424,Z1424⟩,(R (R Z2776 u22 22) u38 38),Z3763⟩,⟨⟨(R u108 Z609 108),(R Z5266 u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6628 u122 122),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u127 Z3049 127),Z4028⟩,⟨⟨(R u79 Z793 79),Z5704,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 Z2274 108),Z6920,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u63 Z3266 63),(R Z4374 u26 26)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4708,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1256 u26 26),(R Z6026 u122 122),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2595 49),(R Z7359 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3572⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1464,(R Z6292 u122 122),Z1464,Z1464⟩,Z2806,Z3848⟩,⟨⟨Z671,(R Z5419 u26 26),Z671,Z671⟩,⟨(R Z1896 u38 38),(R (R Z6731 u74 74) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u108 Z3107 108),(R Z4086 u38 38)⟩,⟨⟨Z917,(R (R (R Z5753 u36 36) u38 38) u100 100),Z917,Z917⟩,⟨(R u110 Z2378 110),(R (R Z7058 u74 74) u98 98),(R u110 Z2378 110),(R u110 Z2378 110)⟩,(R u127 Z3298 127),Z4454⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4775 u38 38) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1343,(R (R Z6104 u74 74) u82 82),Z1343,Z1343⟩,⟨Z2656,(R Z7640 u94 94),Z2656,Z2656⟩,Z3633⟩,⟨⟨(R u65 Z446 65),Z5145,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,(R (R Z6496 u94 94) u98 98),Z1510,Z1510⟩,(R u40 Z2865 40),Z3881⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5545 u26 26) u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1983 40),(R Z6769 u98 98),(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u127 Z3163 127),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨Z984,(R (R Z5779 u36 36) u100 100),Z984,Z984⟩,⟨(R u110 Z2398 110),(R (R Z7187 u82 82) u122 122),(R u110 Z2398 110),(R u110 Z2398 110)⟩,Z3359,Z4510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19560 ok19560)
