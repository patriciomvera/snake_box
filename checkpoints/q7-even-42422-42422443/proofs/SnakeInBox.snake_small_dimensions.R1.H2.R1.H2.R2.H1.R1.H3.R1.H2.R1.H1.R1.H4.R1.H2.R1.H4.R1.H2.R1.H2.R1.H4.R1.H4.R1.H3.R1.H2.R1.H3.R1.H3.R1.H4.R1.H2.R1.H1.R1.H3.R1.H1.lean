import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s35292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 882782497342259212) (lf 57349)) (node (lf 1315106069256880132) (lf 100059182383120) (lf 9002956957358282653738) (lf 1315106069256880132)) (node (lf 131405532717199) (lf 113263120351310) (lf 131405532717199) (lf 131405532717199)) (node (lf 8657969257) (lf 882810542271004722) (lf 8657969257) (lf 8657969257))) (node (node (lf 5033287691) (lf 3187075) (lf 9003001976861882023948) (lf 5033287691)) (node (lf 16443220153) (lf 918820096091324440) (lf 8707836083671761879100) (lf 16443220153)) (node (lf 135804116164807) (lf 105014500835336) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 945864786217418822) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1946361877) (lf 107212585173016) (lf 945866977925742612) (lf 1946361877)) (node (lf 9224227824150620029082) (lf 6863008536317934354460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510666272924) (lf 1044912086343737356) (lf 121510666272924) (lf 121510666272924)) (node (lf 9445872513900345131196) (lf 1099005865245966440) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569877) (lf 119860190797914) (lf 990900775847247908) (lf 51131384569877)) (node (lf 127008023060679) (lf 927841584031465526) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 122608834625572) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 891813885987192840) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138823) (lf 3293521) (lf 9002758782482003574796) (lf 1138823)) (node (lf 32438747488267) (lf 102258876825616) (lf 7231970454783723536440) (lf 32438747488267)) (node (lf 6107586579) (lf 117661435166806) (lf 6107586579) (lf 6107586579)) (node (lf 16309182643) (lf 1004418177973239864) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559941) (lf 89620667195420) (lf 134148203511828) (lf 15944059559941)) (node (lf 65424633159703) (lf 819738701508034584) (lf 8560235113882099269700) (lf 65424633159703)) (node (lf 8120901657) (lf 115455096930312) (lf 8120901657) (lf 8120901657)) (node (lf 9187586568371679461560) (lf 945866978798223434) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12282159251) (lf 89620667432988) (lf 1098999263142838292) (lf 12282159251)) (node (lf 16980091067) (lf 109961632677916) (lf 16980091067) (lf 16980091067)) (node (lf 942181) (lf 105014769303572) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 1044912086343319560) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 113260637192270) (lf 1099005860212703268) (lf 270351)) (node (lf 118760746303684) (lf 963870383332311094) (lf 118760746303684) (lf 118760746303684)) (node (lf 15638257865) (lf 129755190755364) (lf 15638257865) (lf 15638257865)) (node (lf 3178789) (lf 891820483057057800) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 8707691942095406694412) (lf 4630618117)) (node (lf 1941693) (lf 13422559248) (lf 7969903268128231079992) (lf 1941693)) (node (lf 5973368853) (lf 1135020364117311566) (lf 5973368853) (lf 5973368853)) (node (lf 8121147507) (lf 1044940129527726140) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140973579) (lf 102265520603152) (lf 1062942977795899412) (lf 1140973579)) (node (lf 66524279136281) (lf 112163609051160) (lf 9003002008747719229510) (lf 66524279136281)) (node (lf 104575551798932480008470554) (lf 134155384815624) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315707) (lf 1004421478253002834) (lf 16846315707) (lf 16846315707))) (node (node (lf 119309428072601) (lf 100066497658934) (lf 972870983906312228) (lf 119309428072601)) (node (lf 96718788228421268288241696) (lf 1116978477548830748) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925283) (lf 115461539381268) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 134148203380744) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826971) (lf 13087146080) (lf 7748515307749944885286) (lf 1826971)) (node (lf 129207314784459) (lf 927843785336537146) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726091) (lf 909832139229970470) (lf 15906726091) (lf 15906726091)) (node (lf 3457327) (lf 1098989367538040840) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 8560181039900245147660) (lf 13355901063)) (node (lf 11289920815357227327522) (lf 1135020364117164048) (lf 7969876248729490063420) (lf 11289920815357227327522)) (node (lf 7852302357) (lf 12818571300) (lf 7852302357) (lf 7852302357)) (node (lf 16577650871) (lf 1004421477313478724) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 136350381572112) (lf 972880879511109652) (lf 1204243)) (node (lf 33539064487979) (lf 9298086838244058185752) (lf 8707908153360427843666) (lf 33539064487979)) (node (lf 6510321755) (lf 882782499154460684) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658419772) (lf 1062968272133914712) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 102265521045562) (lf 909830483788398628) (lf 12550643867)) (node (lf 125907571875973) (lf 13691125806) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 134153237331988) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 1098969576328445960) (lf 3285391) (lf 3285391))) (node (node (lf 6509830161) (lf 981868287690473488) (lf 6936804527508742930474) (lf 6509830161)) (node (lf 130305886871693) (lf 113256140750912) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 860290894329774122) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391803) (lf 76968230027276) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 990868890009763852) (lf 548869)) (node (lf 56628540137479) (lf 13690585104) (lf 8707908131370195288106) (lf 56628540137479)) (node (lf 1071978770998050958) (lf 119860189986906) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 909832140035276850) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 3416479) (lf 91262015537172) (lf 9597722763)) (node (lf 16376103090) (lf 702645112269930520) (lf 8707908141265799938108) (lf 16376103090)) (node (lf 9076798002144061571222) (lf 122607894986760) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283625) (lf 1004421477447696454) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677910035) (lf 107212853067804) (lf 1098989367538040852) (lf 1677910035)) (node (lf 35738222026781) (lf 837755296893321244) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 1062926485121654796) (lf 1826911) (lf 1826911)) (node (lf 9445872510601273245884) (lf 1099008059235991647) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736280084) (lf 136352865214584) (lf 990907372917112868) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 112163609296950) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 115461539381284) (lf 16577781927) (lf 16577781927)) (node (lf 3408153) (lf 990893079265738760) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3424597) (lf 9002776796880513089548) (lf 1204363)) (node (lf 10994736874783047434250) (lf 1135009369000722448) (lf 8560136028093227171896) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 1135026966556016730) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389599349) (lf 1044940129259290680) (lf 8389599349) (lf 8389599349))) (node (node (lf 1206980094371930122) (lf 13691805731) (lf 945847186716147732) (lf 1206980094371930122)) (node (lf 101717107957927) (lf 7600896311467144855576) (lf 8560262135479863541828) (lf 101717107957927)) (node (lf 119311441666201) (lf 122610042732552) (lf 119311441666201) (lf 119311441666201)) (node (lf 8389615707) (lf 1004421477716131914) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 10939531310) (lf 846767993437601828) (lf 14429905047)) (node (lf 16980091037) (lf 112160655802396) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 101161445556244) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 91262015406088) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 1135020368882270286) (lf 9002776811174164250662) (lf 778267)) (node (lf 127557845983428) (lf 1135007169977778230) (lf 127557845983428) (lf 127557845983428)) (node (lf 1117020816129425608) (lf 134148203995172) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309861) (lf 990899676335603720) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 8117414146134136815628) (lf 13221601413)) (node (lf 25841409253391) (lf 113263388508176) (lf 8117513249515194957880) (lf 25841409253391)) (node (lf 7852417093) (lf 9150566962934502342742) (lf 7852417093) (lf 7852417093)) (node (lf 7986896983) (lf 1098983325056270396) (lf 7986896983) (lf 7986896983))) (node (node (lf 3154239495) (lf 13423370256) (lf 846777889042399252) (lf 3154239495)) (node (lf 1405189058262908952) (lf 1117002668952191000) (lf 8117540281008563880010) (lf 1405189058262908952)) (node (lf 138003542139091) (lf 105012755988492) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 1044950569250971730) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 118759605084310) (lf 1135014320695902262) (lf 882803388063301668) (lf 118759605084310)) (node (lf 565315) (lf 109963377033262) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 118753631862804) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 107756703219720) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 138551552344160) (lf 9002893904764476096550) (lf 1564815)) (node (lf 120410416439435) (lf 1135009369001033786) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 1004421475300212774) (lf 16846250187) (lf 16846250187)) (node (lf 3195187) (lf 1062964968028782600) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13745036271621) (lf 3342701) (lf 9002920912068589207564) (lf 13745036271621)) (node (lf 12550856883) (lf 1135024762163740688) (lf 9002893916859104002108) (lf 12550856883)) (node (lf 48934106587207) (lf 118760074371160) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393785) (lf 1044942878508122180) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3422773267) (lf 734172511369134104) (lf 1098981670956531732) (lf 3422773267)) (node (lf 67623924949035) (lf 981868288093667352) (lf 8707854113463434182744) (lf 67623924949035)) (node (lf 6241869853) (lf 1004411577950584844) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 1098997064119607384) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 13691543616) (lf 1044938474622779428) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 119853210615854) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 122606686879780) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 945849385739436040) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 1134990677302771728) (lf 9002839863767970807850) (lf 1335331)) (node (lf 130306960629901) (lf 1117010363385823296) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 891817740988891178) (lf 15906676941) (lf 15906676941)) (node (lf 3178813) (lf 846753699786293260) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 6567788564747913576460) (lf 155659)) (node (lf 15503646887) (lf 136347495284752) (lf 8560136024794692288562) (lf 15503646887)) (node (lf 7583948817) (lf 136352864600160) (lf 7583948817) (lf 7583948817)) (node (lf 16577896691) (lf 1004423675128807474) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 3359103) (lf 107756703219732) (lf 11476787339)) (node (lf 31339772796951) (lf 83570400280600) (lf 8560181070686570725444) (lf 31339772796951)) (node (lf 6510288983) (lf 107758515421192) (lf 6510288983) (lf 6510288983)) (node (lf 136905641238713) (lf 1044957722384859206) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838659603) (lf 89620667170844) (lf 1062964968028782612) (lf 5838659603)) (node (lf 1423172670715281436) (lf 9150422815860589019164) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 778319) (lf 1098983321835044876) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 747674506507681800) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730829) (lf 13691543648) (lf 990910671452045348) (lf 121508719730829)) (node (lf 8486430125394151096454) (lf 1117002670965456950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 118753631862820) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375389) (lf 882808885621522440) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 8560090967907697573900) (lf 7158066364012550996100)) (node (lf 15771984011) (lf 6442975248) (lf 7969876246530466807864) (lf 15771984011)) (node (lf 1089990970954113218) (lf 136353133035632) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114419) (lf 882810542942093372) (lf 16712114419) (lf 16712114419))) (node (node (lf 112710479093899) (lf 89620398407696) (lf 1098969576328445972) (lf 112710479093899)) (node (lf 7010591510958326464662) (lf 109961363849240) (lf 8707854102468317904964) (lf 7010591510958326464662)) (node (lf 119311374549144) (lf 127556167467016) (lf 119311374549144) (lf 119311374549144)) (node (lf 8255266907) (lf 1044946177043005514) (lf 8255266907) (lf 8255266907))) (node (node (lf 31338296188949) (lf 138551552344110) (lf 972868784883023908) (lf 31338296188949)) (node (lf 516155) (lf 927827291588378652) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 107764957872148) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 107756703088648) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 117660831318102) (lf 7231970444888118886438) (lf 1319067)) (node (lf 12175328519692063694914) (lf 102262098100282) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742763) (lf 1004400584578973734) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 972886377069330440) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 7748515293456293724172) (lf 1543577607)) (node (lf 11142328850567594852390) (lf 13691125776) (lf 8707836081472738623544) (lf 11142328850567594852390)) (node (lf 7852499033) (lf 119854284406874) (lf 7852499033) (lf 7852499033)) (node (lf 16712130803) (lf 909834889686761540) (lf 16712130803) (lf 16712130803))) (node (node (lf 113259295359110) (lf 117658683621392) (lf 972878680487821332) (lf 113259295359110)) (node (lf 16711622839) (lf 112160387366936) (lf 9003056054142271029322) (lf 16711622839)) (node (lf 120410684874907) (lf 1004393985764278284) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558125) (lf 1098993770618060882) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 927843788759089210) (lf 891813885987192868) (lf 3959660571)) (node (lf 1614019) (lf 102261024309294) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 122610311200788) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 120952453365768) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830105) (lf 702645106632753168) (lf 8707836071577133973542) (lf 2214830105)) (node (lf 8634004080183119200394) (lf 13422559296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 1044957720237375526) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 1062968266563715080) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188963496369373188) (lf 3277173) (lf 8707809035685718540300) (lf 1188963496369373188)) (node (lf 16308986035) (lf 136347495694352) (lf 8707755018878469062716) (lf 16308986035)) (node (lf 103367511432038939215151174) (lf 76972189384712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528306077753) (lf 1062957277017636932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 109964250251288) (lf 972885277557686292) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 83570400690200) (lf 9003074076237361938520) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 945832893937762316) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 1044957723861254236) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 10939662400) (lf 909834881834975268) (lf 1286173)) (node (lf 56630687883271) (lf 138546787385390) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986815079) (lf 105015708942372) (lf 7986815079) (lf 7986815079)) (node (lf 3260681) (lf 1098971775351734280) (lf 3260681) (lf 3260681))) (node (node (lf 417827) (lf 109961631989776) (lf 8560136020396645777450) (lf 417827)) (node (lf 1062970472097464460) (lf 138546787385408) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449960495) (lf 1004423674591936554) (lf 7449960495) (lf 7449960495)) (node (lf 3408193) (lf 945832893064839180) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 7748380185467472363532) (lf 1138821)) (node (lf 1908903) (lf 109963377033232) (lf 8707746006181656166450) (lf 1908903)) (node (lf 184725470298128) (lf 1135043458961997944) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577880275) (lf 1098983324385181746) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 3473791) (lf 118753161674772) (lf 13624500363)) (node (lf 65424767508503) (lf 900819991233216536) (lf 7969903274725300846660) (lf 65424767508503)) (node (lf 53332287348761) (lf 122608834625544) (lf 53332287348761) (lf 53332287348761)) (node (lf 136904835801273) (lf 1098987173548294214) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10268893331) (lf 927831143905607708) (lf 1062968266563715092) (lf 10268893331)) (node (lf 1548475) (lf 1116978477548437532) (lf 1548475) (lf 1548475)) (node (lf 6510321753) (lf 6375637012) (lf 6510321753) (lf 6510321753)) (node (lf 909407) (lf 891789696731021320) (lf 909407) (lf 909407))) (node (node (lf 8117414157133615939724) (lf 13691805808) (lf 1044956066809085988) (lf 8117414157133615939724)) (node (lf 128106595147973) (lf 1117004869988712502) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598311524) (lf 122610311200804) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359007) (lf 990895278289027080) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 7748461250260765179916) (lf 2483101701)) (node (lf 1941675) (lf 13691846672) (lf 9002893914660080746552) (lf 1941675)) (node (lf 8929206034056095482002) (lf 981897974907617358) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114405) (lf 945860937725395004) (lf 16712114405) (lf 16712114405))) (node (node (lf 13758472325) (lf 107212852920336) (lf 909820588183601172) (lf 13758472325)) (node (lf 9076653868811560468630) (lf 83569326686232) (lf 9003074065242245660740) (lf 9076653868811560468630)) (node (lf 1794139) (lf 129749620613128) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 1062960569982378058) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846089) (lf 112163273752630) (lf 828755793682972708) (lf 48932092846089)) (node (lf 1564855) (lf 981870488190664732) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 122608834625556) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 118753161543688) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826977) (lf 119859854442586) (lf 8560136018197622521894) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 1117002671233892410) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266859) (lf 882810541465698342) (lf 8255266859) (lf 8255266859)) (node (lf 3260715) (lf 972888576092618760) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4765048839) (lf 3228009) (lf 8707745985290935238668) (lf 4765048839)) (node (lf 1466419) (lf 981897974504865808) (lf 8707908139066776682552) (lf 1466419)) (node (lf 7852466197) (lf 136347495825504) (lf 7852466197) (lf 7852466197)) (node (lf 16577880279) (lf 945863680263340100) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140957193) (lf 10939531280) (lf 1098979471933243412) (lf 1140957193)) (node (lf 2039993) (lf 8043708241229526974488) (lf 9002984000946279481426) (lf 2039993)) (node (lf 9224371956933029675162) (lf 860288693293219852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 1004423677678944344) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 981886984287633466) (lf 1062950674377408548) (lf 6107389979)) (node (lf 1613893) (lf 7516717102) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 129749620350996) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 828753594659684360) (lf 3195139) (lf 3195139))) (node (node (lf 2214797329) (lf 109961363521552) (lf 9003056034351061729318) (lf 2214797329)) (node (lf 130305886871749) (lf 13690994752) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639371844329750628) (lf 1098969576328912934) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3522871) (lf 1098999263142838280) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1006739467) (lf 3424633) (lf 8707836057283482812428) (lf 1006739467)) (node (lf 8929061901273685835922) (lf 6715317487938654404632) (lf 8117513251714218213436) (lf 8929061901273685835922)) (node (lf 135804250415315) (lf 14965440520) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943288) (lf 1098986069003329604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 945853788618670227) (lf 981891931351760920) (lf 1098986069003108372) (lf 945853788618670227)) (node (lf 138001260109995) (lf 9298275989428408090648) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733389981) (lf 1004421473555382284) (lf 121510733389981) (lf 121510733389981)) (node (lf 139104664527037) (lf 1062977068226936936) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537319477269) (lf 13691846851) (lf 1044942872669356068) (lf 33537319477269)) (node (lf 12027736550504384708614) (lf 837769592691966006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 107758515421220) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 1044932977064558600) (lf 3244301) (lf 3244301))) (node (node (lf 160531180961796) (lf 85768349646864) (lf 8707746001783609655338) (lf 160531180961796)) (node (lf 5302214727) (lf 13691846752) (lf 5302214727) (lf 5302214727)) (node (lf 131407344877774) (lf 1062954526829281322) (lf 131407344877774) (lf 131407344877774)) (node (lf 3547567) (lf 1062926485121302540) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 891789696731217932) (lf 90117)) (node (lf 1368103) (lf 102258474074128) (lf 8707836073776157229098) (lf 1368103)) (node (lf 131405532684431) (lf 117661166731350) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242088) (lf 1004410480989077554) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885902347) (lf 3219847) (lf 8707908114877520871436) (lf 2885902347)) (node (lf 12617973938) (lf 7600761203478323494936) (lf 9002983988851651575868) (lf 12617973938)) (node (lf 118211661586583) (lf 122606686879752) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 1004418178912763974) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677893637) (lf 1116982327987077144) (lf 972888576092618772) (lf 1677893637)) (node (lf 9224227824150619963546) (lf 819740898383806492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553297944732) (lf 1044940126306500620) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445872513900345000124) (lf 1099005860212703327) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569869) (lf 13423108192) (lf 1062958370958917668) (lf 51131384569869)) (node (lf 118210990497927) (lf 100062001102902) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 111063492804644) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 909828284765110280) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3342673) (lf 6789167508031340363788) (lf 1204359)) (node (lf 58827831894059) (lf 109963645501456) (lf 7305757431078695960632) (lf 58827831894059)) (node (lf 63228026216531) (lf 117661435297878) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 972882535221231672) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887580933094851559428) (lf 13086605347) (lf 828753594659684372) (lf 9887580933094851559428)) (node (lf 93696104730989123407855654) (lf 819738702581776408) (lf 8707809066472044118084) (lf 93696104730989123407855654)) (node (lf 66526963769369) (lf 122609640030216) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302006923448) (lf 1004418179181199434) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14429642899) (lf 107212853477404) (lf 1062977062656868372) (lf 14429642899)) (node (lf 139100906021021) (lf 1117002669220626460) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 122606955347988) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 1062926485121237000) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 113262784675918) (lf 1099008059235991588) (lf 778273)) (node (lf 127556839325892) (lf 981884780768084022) (lf 127556839325892) (lf 127556839325892)) (node (lf 16712016101) (lf 129749620613156) (lf 16712016101) (lf 16712016101)) (node (lf 3195173) (lf 909834881834975240) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 9002839847275296391180) (lf 2483200005)) (node (lf 1941645) (lf 13422690320) (lf 8707773031077955321912) (lf 1941645)) (node (lf 6241804357) (lf 1117005965339525198) (lf 6241804357) (lf 6241804357)) (node (lf 8121147495) (lf 1044938474623066172) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973575) (lf 107214866432016) (lf 1098971775351734292) (lf 1140973575)) (node (lf 66524816023577) (lf 963880281621315608) (lf 8707908146763358076998) (lf 66524816023577)) (node (lf 104576584825608357357961242) (lf 105012755857420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 990907379560972370) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165808427158) (lf 107214598307894) (lf 990885382684229668) (lf 101165808427158)) (node (lf 11806492703664705601568) (lf 1134992876326748188) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990851) (lf 115455096930324) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 91262015537160) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237135) (lf 136350381572192) (lf 7969876236634862157862) (lf 1237135)) (node (lf 120410282221707) (lf 963872581281824826) (lf 120410282221707) (lf 120410282221707)) (node (lf 15906726059) (lf 945860936248999974) (lf 15906726059) (lf 15906726059)) (node (lf 3506479) (lf 972892974139195400) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 8707754992490189996044) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 117654187327504) (lf 8117450201319434911804) (lf 11289920813158002606098)) (node (lf 12544308438262711205956) (lf 105014501302310) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 9150697582724241866934) (lf 990899682979577924) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 136352529055760) (lf 990895278289027092) (lf 3422724115)) (node (lf 67624059232307) (lf 963853889584152600) (lf 9003056058540317540434) (lf 67624059232307)) (node (lf 68725987057755) (lf 1004410478438940684) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 1062968266563772504) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 107214866874426) (lf 945859281344233508) (lf 14698127515)) (node (lf 125907840311429) (lf 113257214492718) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 134148203995156) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 828755793682972680) (lf 3293443) (lf 3293443))) (node (node (lf 6510092321) (lf 83569326358544) (lf 7231952432688632627242) (lf 6510092321)) (node (lf 130306960629957) (lf 113257214492736) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484331) (lf 882810541734133802) (lf 16980484331) (lf 16980484331)) (node (lf 3473723) (lf 747674506507747340) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 90119) (lf 3293511) (lf 1044912086343516172) (lf 90119)) (node (lf 10847144907794593103878) (lf 117653515911184) (lf 9003056036550084984874) (lf 10847144907794593103878)) (node (lf 1071978770998018190) (lf 119860190117978) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896947) (lf 945860937054306354) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 3441021) (lf 93461307228180) (lf 10403029131)) (node (lf 16376103096) (lf 9150287705672744402968) (lf 9003056046445689634876) (lf 16376103096)) (node (lf 9076798002144061472918) (lf 105015977410568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283609) (lf 990900776048754758) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3691192343) (lf 878301993364799516) (lf 972892974139195412) (lf 3691192343)) (node (lf 68723839311931) (lf 900822190524940316) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 1062954524816015372) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 1099008066416705644) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280076) (lf 138551888470140) (lf 1044950569250865188) (lf 85837127663781805736280076)) (node (lf 127008023044231) (lf 981894682144096310) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 115455096930340) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 1044936275599491080) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3359063) (lf 6789203536828359393292) (lf 1335435)) (node (lf 10994736881380117200906) (lf 13422297104) (lf 8707709980683172020280) (lf 10994736881380117200906)) (node (lf 120410953375891) (lf 13691125856) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121131109) (lf 1044957721445335096) (lf 8121131109) (lf 8121131109))) (node (node (lf 1206980094170578948) (lf 13691543619) (lf 972868784883023892) (lf 1206980094170578948)) (node (lf 135802102669491) (lf 837753100017549336) (lf 8707836088069808390212) (lf 135802102669491)) (node (lf 136903762043033) (lf 120959097602056) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389615675) (lf 990902981514461258) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 13087014958) (lf 882796790993436708) (lf 1253401)) (node (lf 16980091037) (lf 112160655933468) (lf 16980091037) (lf 16980091037)) (node (lf 942147) (lf 122607894986772) (lf 942147) (lf 942147)) (node (lf 2056415) (lf 93461307097096) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 117658683703382) (lf 6936777503711955402790) (lf 188431)) (node (lf 1663051) (lf 1116992771199991862) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 134155384815652) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 1044942872669356040) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13154484357) (lf 3162467) (lf 8560136003903971360780) (lf 13154484357)) (node (lf 61026049810471) (lf 117661435084816) (lf 8560235107285029503032) (lf 61026049810471)) (node (lf 5570600981) (lf 117655261151318) (lf 5570600981) (lf 5570600981)) (node (lf 7986896951) (lf 891820491177246788) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301985295) (lf 13691543568) (lf 882806686598234132) (lf 5301985295)) (node (lf 1405189058732695576) (lf 1135017067461705752) (lf 8560262138778398425162) (lf 1405189058732695576)) (node (lf 138003542139083) (lf 76972189581324) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 1044957723190165586) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454294) (lf 109964250529850) (lf 972875381952888868) (lf 972878685320454294)) (node (lf 581699) (lf 100062001020974) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 122610042732564) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 108856349065224) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826959) (lf 136352529055856) (lf 7969885243834116915238) (lf 1826959)) (node (lf 129206509461643) (lf 1135009369001164858) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 990896932522786854) (lf 16846250155) (lf 16846250155)) (node (lf 3227955) (lf 1098993765584617480) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 7969939272735994298380) (lf 9739988966106397196292)) (node (lf 12282388627) (lf 119853210615824) (lf 7748524327043827548220) (lf 12282388627)) (node (lf 65426915254343) (lf 122610311200831) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440295481) (lf 1044942872669577284) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570256915) (lf 819744752580083736) (lf 891820483057057812) (lf 5570256915)) (node (lf 67623924883483) (lf 981868289167409176) (lf 9003002018643323879512) (lf 67623924883483)) (node (lf 68725718605853) (lf 909832137485139980) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 1099000919121363032) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111115) (lf 117658683621440) (lf 1062952873400696868) (lf 14698111115)) (node (lf 1026930679425286276) (lf 119854284357678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1099008067021611204) (lf 105014769303588) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178761) (lf 972870983906312200) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 85764994203664) (lf 7453331375972059414570) (lf 303139)) (node (lf 1062970472097464516) (lf 119853210615872) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980484301) (lf 909832139498405930) (lf 16980484301) (lf 16980484301)) (node (lf 3277117) (lf 882782497342128140) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 6936723446222775697420) (lf 548883)) (node (lf 15503515783) (lf 138546786975760) (lf 8707709977384637136946) (lf 15503515783)) (node (lf 7584096273) (lf 138551887888480) (lf 7584096273) (lf 7584096273)) (node (lf 16846332147) (lf 1044940128856637490) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 3383707) (lf 108856349065236) (lf 13624270987)) (node (lf 65424767508531) (lf 1116976278525034520) (lf 8707755023276515573828) (lf 65424767508531)) (node (lf 8120901719) (lf 122608700391432) (lf 8120901719) (lf 8120901719)) (node (lf 136905641107641) (lf 1062958376529264710) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3691175943) (lf 85766403784732) (lf 1098993765584617492) (lf 3691175943)) (node (lf 1423205656265465914) (lf 109961632284700) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1827035) (lf 1098955282677751820) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 828739301008310280) (lf 1007711) (lf 1007711))) (node (node (lf 846764701413228684) (lf 13691805792) (lf 1044953867785797668) (lf 846764701413228684)) (node (lf 8486466154191170060422) (lf 1135017069474971702) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860044900) (lf 122610042732580) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 909830483788398600) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3277145) (lf 8707664920497642422284) (lf 1089541)) (node (lf 1053944578863022218) (lf 7516717072) (lf 8117450199120411656248) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 138552156323952) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549875) (lf 882808887433527356) (lf 16980549875) (lf 16980549875))) (node (node (lf 13758472331) (lf 107212584452112) (lf 828755793682972692) (lf 13758472331)) (node (lf 9076653869361651925158) (lf 112160387104792) (lf 9003002007648207601732) (lf 9076653869361651925158)) (node (lf 136354006220952) (lf 127550328922120) (lf 136354006220952) (lf 136354006220952)) (node (lf 8255266875) (lf 1044946171204460618) (lf 8255266875) (lf 8255266875))) (node (node (lf 31337759285257) (lf 837769597188259894) (lf 1044926379994693668) (lf 31337759285257)) (node (lf 516151) (lf 927827292662120476) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 107758515421204) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 108856348934152) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 1117010368419266646) (lf 7305757421183091310630) (lf 1319063)) (node (lf 12175256455500754599946) (lf 1116994970222854202) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960523) (lf 860288695038050342) (lf 7449960523) (lf 7449960523)) (node (lf 3326247) (lf 990900775847247880) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 7969876222341210996748) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 136353133035536) (lf 9002983986652628320312) (lf 11142328850567594852366)) (node (lf 6241853461) (lf 1117012562409160794) (lf 6241853461) (lf 6241853461)) (node (lf 16712130791) (lf 909834883244310596) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973581) (lf 117660831105040) (lf 990893079265738772) (lf 1140973581)) (node (lf 12416639129) (lf 112160387498008) (lf 9003074068540780544074) (lf 12416639129)) (node (lf 138003407855771) (lf 860280996711710732) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558077) (lf 1099000918718709842) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6107144219) (lf 927848738104918074) (lf 972878680487821348) (lf 6107144219)) (node (lf 1630403) (lf 102262098051118) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 127556167467028) (lf 7852630117) (lf 7852630117)) (node (lf 17249042680) (lf 127550328438792) (lf 17249042680) (lf 17249042680))) (node (node (lf 2214830097) (lf 819738698689216528) (lf 9002983976757023670310) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 13422690368) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930661) (lf 1062954526560845862) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 1098997064119549960) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188963496839159814) (lf 3252619) (lf 9002956940865608237068) (lf 1188963496839159814)) (node (lf 16308920467) (lf 138546787385360) (lf 8117477222917199183932) (lf 16308920467)) (node (lf 103367511432038939215151126) (lf 122604941836296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305946681) (lf 1062957271447494724) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013756563) (lf 112161126023192) (lf 990899676335603732) (lf 12013756563)) (node (lf 103916399648939) (lf 1116976278525444120) (lf 8707908158857985982556) (lf 103916399648939)) (node (lf 8389369885) (lf 1004418175020449804) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719037) (lf 1062970465587028060) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15944730714125) (lf 13087146048) (lf 945863679390810148) (lf 15944730714125)) (node (lf 12027736550504854511682) (lf 136347495825454) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 122607894986788) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 846774590507466760) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 112160655245328) (lf 7305793452179133595690) (lf 1368227)) (node (lf 8707854107422429315212) (lf 136347495825472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 1044940128319766570) (lf 7449731119) (lf 7449731119)) (node (lf 3440961) (lf 972854491231715340) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 8117315066942334484492) (lf 1204357)) (node (lf 1908921) (lf 112162400288784) (lf 8560199075189475590194) (lf 1908921)) (node (lf 1728595) (lf 963883583645859918) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 882810542673657912) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 120952453365780) (lf 7453250302387237781643)) (node (lf 30239992635415) (lf 918834389742698520) (lf 9002920942854914785348) (lf 30239992635415)) (node (lf 66526426882073) (lf 111063492804616) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360920) (lf 1098987168514957382) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10268893319) (lf 963877533110681628) (lf 1098997064119549972) (lf 10268893319)) (node (lf 12685107357) (lf 1134992876326354972) (lf 12685107357) (lf 12685107357)) (node (lf 106390194929471084095537184) (lf 14965571604) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138689183988937637950) (lf 945832893064773640) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990895282651873420) (lf 138552156905596) (lf 1062970465587003428) (lf 990895282651873420)) (node (lf 128107668906183) (lf 927841585239539766) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098150) (lf 127556167467044) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3408159) (lf 1044938474622779400) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 7969822179145682452492) (lf 4630585349)) (node (lf 12684976269) (lf 113263120072720) (lf 7748524324844804292664) (lf 12684976269)) (node (lf 6241853523) (lf 981897975981359182) (lf 6241853523) (lf 6241853523)) (node (lf 16980549861) (lf 972882535489667132) (lf 16980549861) (lf 16980549861))) (node (node (lf 13758603405) (lf 10939121680) (lf 945849385739436052) (lf 13758603405)) (node (lf 1515577) (lf 83570400428056) (lf 8117513257211776352326) (lf 1515577)) (node (lf 51133398278219) (lf 129757338238984) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 1099000918181838922) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054144109948558278664) (lf 927848737836482614) (lf 846770192460890148) (lf 84628054144109948558278664)) (node (lf 70922862567481) (lf 9298140883638609985564) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990887) (lf 111063492804628) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 120952453234696) (lf 2105473) (lf 2105473))) (node (node (lf 1269911) (lf 119859854573658) (lf 8707709970787567370278) (lf 1269911)) (node (lf 120410416455883) (lf 112162669068346) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 1004410480183771174) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 990902974870536200) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 9002893890470824935436) (lf 11208351879)) (node (lf 32439284424723) (lf 113256140750864) (lf 9003056044246666379320) (lf 32439284424723)) (node (lf 7852499013) (lf 138546787516512) (lf 7852499013) (lf 7852499013)) (node (lf 16577880247) (lf 1004418178778546244) (lf 16577880247) (lf 16577880247))) (node (node (lf 2214731789) (lf 13087014928) (lf 882808885621522452) (lf 2214731789)) (node (lf 16711622809) (lf 927825092565123096) (lf 8560280157574954451026) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 1004403881369075724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 1044953873624399960) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85232590957988797898440714) (lf 981891933633462330) (lf 1098979471933243428) (lf 85232590957988797898440714)) (node (lf 1459221259480481796) (lf 13422559278) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852564517) (lf 129755190755348) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 882796790993436680) (lf 3219847) (lf 3219847))) (node (node (lf 4362346521) (lf 112160386777104) (lf 9003074048749571244070) (lf 4362346521)) (node (lf 112713566560397) (lf 13691125824) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639378441600868458) (lf 1099000915765919782) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3211577) (lf 1062977062656868360) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1812045835) (lf 3449251) (lf 9002983962463372509196) (lf 1812045835)) (node (lf 12685090995) (lf 6862891440528599253016) (lf 9002956967253887303740) (lf 12685090995)) (node (lf 119311441748119) (lf 12818087944) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 1099000917779185732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944596496403) (lf 89620398997528) (lf 990900775847247892) (lf 15944596496403)) (node (lf 138001260109979) (lf 85766202310684) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766813) (lf 990896930777956364) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664395965) (lf 1062977062656868447) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537319477261) (lf 113263121031246) (lf 1062957271447273508) (lf 33537319477261)) (node (lf 118211393167559) (lf 837769593765707830) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040927463) (lf 122608700391460) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 1062947375842476040) (lf 3293453) (lf 3293453))) (node (node (lf 160535408844834) (lf 85769423388688) (lf 7969939289228668715050) (lf 160535408844834)) (node (lf 7449731147) (lf 13691846768) (lf 7449731147) (lf 7449731147)) (node (lf 7584211053) (lf 1062942977796333610) (lf 7584211053) (lf 7584211053)) (node (lf 3178821) (lf 1098955282677137420) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 945832893064970252) (lf 155653)) (node (lf 30239724199943) (lf 4295344144) (lf 9002983978956046925866) (lf 30239724199943)) (node (lf 1071978770998051014) (lf 117661166862422) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 891817741525762098) (lf 1990771) (lf 1990771))) (node (node (lf 5033385995) (lf 3375485) (lf 9003056020057410568204) (lf 5033385995)) (node (lf 134153036562610) (lf 8043483061248158040088) (lf 8560280145480326545468) (lf 134153036562610)) (node (lf 9076798002144061571270) (lf 105014769303560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554777) (lf 972886383981690950) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10182728842672787832836) (lf 1116999920173121560) (lf 1044946171204288532) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 900819991501651996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763637916) (lf 1044912086343999500) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9445872513899808129212) (lf 1099005867393450088) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85835946946058649289785356) (lf 13423370336) (lf 972888576092618788) (lf 85835946946058649289785356)) (node (lf 127007083520135) (lf 100063074844726) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911015) (lf 111057050353700) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 945857082320945160) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335431) (lf 3162451) (lf 8560054939110678544396) (lf 1335431)) (node (lf 10994520702000933650442) (lf 112162668757008) (lf 7969840217733447778360) (lf 10994520702000933650442)) (node (lf 63228026183699) (lf 1117010369023246422) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007157) (lf 1004421476508172344) (lf 2007157) (lf 2007157))) (node (node (lf 9887580933094851559428) (lf 107214866432035) (lf 846767993437601812) (lf 9887580933094851559428)) (node (lf 93696104730989123407855638) (lf 837753097870065688) (lf 9002956971651933814852) (lf 93696104730989123407855638)) (node (lf 12691900407449987498008) (lf 118760074313736) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 9445854496202495295672) (lf 972888583004946506) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12282159239) (lf 89620667564060) (lf 1099005860212703252) (lf 12282159239)) (node (lf 1548445) (lf 1135017067730141212) (lf 1548445) (lf 1548445)) (node (lf 942183) (lf 122607492284436) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 1098955282677071880) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 113257214492707) (lf 6936741474914936373286) (lf 221207)) (node (lf 1044953874296258756) (lf 100063075106870) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241481) (lf 129757338239012) (lf 15638241481) (lf 15638241481)) (node (lf 3227941) (lf 945863679390810120) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 7231970430594467725324) (lf 4630683653)) (node (lf 15906349197) (lf 136352864600080) (lf 9002920936257845018680) (lf 15906349197)) (node (lf 7852499027) (lf 1135020364117442638) (lf 7852499027) (lf 7852499027)) (node (lf 8121147479) (lf 1044957721713770556) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 10939269136) (lf 1044932977064558612) (lf 3154255887)) (node (lf 1405158271937331224) (lf 109961364111384) (lf 7969939306820854759498) (lf 1405158271937331224)) (node (lf 104576584825608357357895706) (lf 76972189450252) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 1004423677276291154) (lf 16846250171) (lf 16846250171))) (node (node (lf 118757994471574) (lf 100066497790006) (lf 1098971775351734308) (lf 118757994471574)) (node (lf 11806492703664705568800) (lf 9298275991627431346204) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990819) (lf 122609640030228) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 101158828146696) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564823) (lf 136352529055840) (lf 8560172046994641551398) (lf 1564823)) (node (lf 129206375243915) (lf 981886979791339578) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943819) (lf 1004418176765280294) (lf 16040943819) (lf 16040943819)) (node (lf 3522863) (lf 990907372917112840) (lf 3522863) (lf 3522863)))) (node (node (node (lf 891803995751956615) (lf 3260781) (lf 9002902897670079692812) (lf 891803995751956615)) (node (lf 11289920815357025861650) (lf 117655261069328) (lf 8560172059089269456956) (lf 11289920815357025861650)) (node (lf 12544308438262711205908) (lf 107764958093380) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2039929) (lf 990899676537126980) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 138549404860432) (lf 1044938474622779412) (lf 5570207763)) (node (lf 67624059232299) (lf 963853890657894424) (lf 9003074072938827055186) (lf 67624059232299)) (node (lf 53332555816989) (lf 891817738975625228) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 1062972122102333528) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 1116994973108994106) (lf 972880879511109668) (lf 12550627475)) (node (lf 1026932878649893058) (lf 117654187327534) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443613413) (lf 134155384815636) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 846770192460890120) (lf 3318163) (lf 3318163))) (node (node (lf 10805813401) (lf 83570400100368) (lf 7748461266753439596586) (lf 10805813401)) (node (lf 121509793800333) (lf 1117005965339246656) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 882798991828877354) (lf 15906726093) (lf 15906726093)) (node (lf 3506491) (lf 765688905285664780) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 1062926485121433612) (lf 155655)) (node (lf 10847144912192639614982) (lf 6442827792) (lf 6936804531906789441586) (lf 10847144912192639614982)) (node (lf 7584096335) (lf 1117012567778066522) (lf 7584096335) (lf 7584096335)) (node (lf 8255332403) (lf 972882534818578482) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476770955) (lf 3506557) (lf 101158828146708) (lf 11476770955)) (node (lf 1499191) (lf 9297861658262689251352) (lf 7969885260326791331908) (lf 1499191)) (node (lf 9076798001593970114710) (lf 107756703440904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 1004423676470984774) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838675991) (lf 837759151358033948) (lf 990907372917112852) (lf 5838675991)) (node (lf 68723570860061) (lf 837755299040804892) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 1062926485121916940) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 76967156219912) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230797) (lf 117661435977814) (lf 1062964968028782628) (lf 121506572230797)) (node (lf 8486466157489772093634) (lf 109963377377334) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266164902) (lf 122609640030244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 1062950674377408520) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3408215) (lf 6936777489418304241676) (lf 1597579)) (node (lf 12550758539) (lf 13690732560) (lf 7305793459875714990136) (lf 12550758539)) (node (lf 133605092909203) (lf 136353133035616) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250681444) (lf 1098979471933562936) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1206980094371930116) (lf 10939531331) (lf 990883183660941332) (lf 1206980094371930116)) (node (lf 100617327796375) (lf 9150422813661565763608) (lf 9002983993249698086980) (lf 100617327796375)) (node (lf 136903761928345) (lf 120952655151112) (lf 136903761928345) (lf 136903761928345)) (node (lf 8255332443) (lf 990902975072010314) (lf 8255332443) (lf 8255332443))) (node (node (lf 13745439023113) (lf 10939662382) (lf 891803990382395428) (lf 13745439023113)) (node (lf 1564735) (lf 1135019266753396764) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 105015977410580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 101158828015624) (lf 2056383) (lf 2056383))) (node (node (lf 778263) (lf 117660831187030) (lf 6936804525309719674918) (lf 778263)) (node (lf 50033081278475) (lf 109963645550650) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255283307) (lf 860280998456541222) (lf 8255283307) (lf 8255283307)) (node (lf 3162407) (lf 1062957271447273480) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3195235) (lf 8707709956493916209164) (lf 1105927)) (node (lf 61026049810447) (lf 119860458373136) (lf 8117540271112959230008) (lf 61026049810447)) (node (lf 7852417045) (lf 1117010363385905238) (lf 7852417045) (lf 7852417045)) (node (lf 7986798647) (lf 891820484734795844) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706443) (lf 13691805712) (lf 891813885987192852) (lf 13892706443)) (node (lf 1515703) (lf 963882480644571160) (lf 8707836091368343273546) (lf 1515703)) (node (lf 121510733373595) (lf 122604942032908) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 1062964973599031378) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 118759605141657) (lf 112162669617210) (lf 846777889042399268) (lf 118759605141657)) (node (lf 614467) (lf 100063074762798) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 120959097602068) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 115454224138248) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 138549404860528) (lf 8707755006783841157158) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 9298276008120105762874) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15772246187) (lf 1004423674323501094) (lf 15772246187) (lf 15772246187)) (node (lf 3277107) (lf 990910671452045320) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 8117513225325939146764) (lf 9739988966106397196292)) (node (lf 16308953267) (lf 119854284357648) (lf 8117459208518689669180) (lf 16308953267)) (node (lf 65426781003847) (lf 127558314950719) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926621122665) (lf 1044957722250641476) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570453523) (lf 878304192119652376) (lf 909834881834975252) (lf 5570453523)) (node (lf 94902964506261946789871642) (lf 9150566928849641881624) (lf 8707908156658962727000) (lf 94902964506261946789871642)) (node (lf 8389402717) (lf 909804096918732812) (lf 8389402717) (lf 8389402717)) (node (lf 139105067180253) (lf 1044956072647655516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 10939531328) (lf 1098981670956531748) (lf 14698373275)) (node (lf 1026932878448541828) (lf 7516979246) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 122606955348004) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 1044928579017981960) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 837755296490422288) (lf 7969840210036866383914) (lf 319523)) (node (lf 990904631520952460) (lf 7516979264) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1135037413930598604) (lf 945860936517435434) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3350935) (lf 891789696731086860) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 7231871351402665394188) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 837769590141796368) (lf 7969876243231931924530) (lf 1035927981061849222)) (node (lf 184725470445646) (lf 136352864600176) (lf 184725470445646) (lf 184725470445646)) (node (lf 16443662547) (lf 1044957721042681906) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 3408255) (lf 111055640756244) (lf 11476885643)) (node (lf 31339772698647) (lf 6863008534118911098904) (lf 9002902928456405270596) (lf 31339772698647)) (node (lf 5973401625) (lf 108864469516296) (lf 5973401625) (lf 5973401625)) (node (lf 141303956185305) (lf 1062958370959122502) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5838659591) (lf 112161126055964) (lf 990910671452045332) (lf 5838659591)) (node (lf 1423205656064114716) (lf 85768349941788) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1827031) (lf 1099000914021089292) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 846753699786227720) (lf 974959) (lf 974959))) (node (node (lf 990879889489084556) (lf 13691543664) (lf 1062968266563715108) (lf 990879889489084556)) (node (lf 8486466157489704943750) (lf 112162400632886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 120959097602084) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 945859281344233480) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3359067) (lf 6936804511016068513804) (lf 872488965)) (node (lf 1548459) (lf 136347495432208) (lf 8560172056890246201400) (lf 1548459)) (node (lf 1089988771729391762) (lf 963883576398102606) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028069) (lf 1004410481660166204) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537246853) (lf 89620666875920) (lf 846770192460890132) (lf 10537246853)) (node (lf 9076653869361651925142) (lf 927825091357048856) (lf 8707908145663846449220) (lf 9076653869361651925142)) (node (lf 1117012018962432152) (lf 127558314950664) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8255135803) (lf 1044957722653294666) (lf 8255135803) (lf 8255135803))) (node (node (lf 48929945329673) (lf 878304194132918326) (lf 1062940778772611108) (lf 48929945329673)) (node (lf 516143) (lf 963856088607408156) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 122608700391444) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 111055640625160) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 1135024766928781398) (lf 7453331373773036159014) (lf 1319055)) (node (lf 12175328513094792527882) (lf 109963645812794) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960491) (lf 1004403883113906214) (lf 7449960491) (lf 7449960491)) (node (lf 3162411) (lf 1098987168514752520) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 8117450174931155845132) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 138552156323856) (lf 8560280143281303289912) (lf 11142328850567594819598)) (node (lf 7852466245) (lf 1135026961187078234) (lf 7852466245) (lf 7852466245)) (node (lf 16712130775) (lf 1004413780731969604) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973577) (lf 119857706909712) (lf 1044936275599491092) (lf 1140973577)) (node (lf 16711622839) (lf 1117004867975446552) (lf 8117540285406610391122) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 765688908842614796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889492541) (lf 990910678095855704) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3959644179) (lf 963872585778118714) (lf 990893079265738788) (lf 3959644179)) (node (lf 1663171) (lf 1116994970222805038) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 127550328922132) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 129749620129800) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 837753097467133968) (lf 8560280133385698639910) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 136352864600128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 1062972118746890278) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473719) (lf 1044956066809085960) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1188963496839159812) (lf 3375481) (lf 8117540246923703418892) (lf 1188963496839159812)) (node (lf 133602945163411) (lf 136347495825424) (lf 8560199080687033729084) (lf 133602945163411)) (node (lf 103367511432038939215052822) (lf 12817956872) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 1062972120760156228) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161240211) (lf 112163273506840) (lf 1044942872669356052) (lf 14161240211)) (node (lf 103916399648923) (lf 1134990677303361560) (lf 9003056064037875679324) (lf 103916399648923)) (node (lf 12839492374438441861148) (lf 972882532268441612) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653533) (lf 1062972122370768988) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537051025429) (lf 136350381572160) (lf 972885277557686308) (lf 33537051025429)) (node (lf 12027664488512300269574) (lf 138546787516462) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 105015977410596) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 882803388063301640) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 927827290380009488) (lf 7969876238833885413418) (lf 1400995)) (node (lf 1062970472097415308) (lf 138546787516480) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943823) (lf 1044928579018416170) (lf 16040943823) (lf 16040943823)) (node (lf 3506497) (lf 990868890009632780) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 8560036924712169029644) (lf 1335429)) (node (lf 15570763942) (lf 100062001020944) (lf 8707836078174203740210) (lf 15570763942)) (node (lf 6107619411) (lf 113263388655694) (lf 6107619411) (lf 6107619411)) (node (lf 16846315731) (lf 1004410481391730744) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 3539327) (lf 127550328438804) (lf 1155085)) (node (lf 65424633258023) (lf 7600878297068635340824) (lf 7969939303522319876164) (lf 65424633258023)) (node (lf 8120967257) (lf 122609103093768) (lf 8120967257) (lf 8120967257)) (node (lf 9445854497302812360888) (lf 1099000917913403462) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282175639) (lf 981874339434151964) (lf 1044956066809085972) (lf 12282175639)) (node (lf 16980091067) (lf 927851484870721564) (lf 16980091067) (lf 16980091067)) (node (lf 843877) (lf 105014500835348) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 972854491231649800) (lf 2105595) (lf 2105595))) (node (node (lf 990895282853224588) (lf 963883583041880142) (lf 1098999263142838308) (lf 990895282853224588)) (node (lf 128107668906181) (lf 9150512902146787754038) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361844068098148) (lf 127550328922148) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3440927) (lf 1062952873400696840) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 8117396131735627300876) (lf 1409392645)) (node (lf 15906201741) (lf 117661166649360) (lf 7969885253729721565240) (lf 15906201741)) (node (lf 5973368901) (lf 113257214640206) (lf 5973368901) (lf 5973368901)) (node (lf 1135043461982863588) (lf 990896933999181884) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 918820095354028164) (lf 100066497314832) (lf 972870983906312212) (lf 918820095354028164)) (node (lf 35737953558553) (lf 1116976278525181976) (lf 9002956972751445442630) (lf 35737953558553)) (node (lf 67626072694859) (lf 134153237331976) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 972892981051457618) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107210772) (lf 963877534855512118) (lf 882798990016725028) (lf 84628054252200188107210772)) (node (lf 11806208975238779568160) (lf 85769423945756) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 111057050353684) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 127550328307720) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269903) (lf 1135026965952036954) (lf 9002857875967457067046) (lf 1269903)) (node (lf 129206509478091) (lf 112162669199418) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040960235) (lf 891817740720455718) (lf 16040960235) (lf 16040960235)) (node (lf 3359023) (lf 1044946171204288520) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 7969885229540465754124) (lf 13355835527)) (node (lf 63225878470707) (lf 113257214492688) (lf 7305793462074738245692) (lf 63225878470707)) (node (lf 6241689621) (lf 1135043453861691504) (lf 6241689621) (lf 6241689621)) (node (lf 16577781975) (lf 972885284470063172) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 10939662352) (lf 891816085010481172) (lf 2214731785)) (node (lf 16711622809) (lf 927825093638864920) (lf 8707854110164899299410) (lf 16711622809)) (node (lf 9224371956382669815962) (lf 860290892316508172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 1044953867785855064) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 102265520914490) (lf 882808885621522468) (lf 10537361555)) (node (lf 125907840344261) (lf 136352864600110) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 129749620613140) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 972868784883023880) (lf 3227907) (lf 3227907))) (node (node (lf 6509830169) (lf 927825091356721168) (lf 6936777505910978658346) (lf 6509830169)) (node (lf 130306960629963) (lf 136353133035584) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639378441399517284) (lf 860285396771553322) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277113) (lf 1099005860212703240) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2885787659) (lf 3506553) (lf 8560280119092047478796) (lf 2885787659)) (node (lf 16443187379) (lf 702645109048705048) (lf 8117540273311982485564) (lf 16443187379)) (node (lf 135804250415303) (lf 6375637000) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643491687329514818043960) (lf 909835989198389318) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1677893651) (lf 107212585041944) (lf 1062958370958917652) (lf 1677893651)) (node (lf 7010609527555859234970) (lf 85768349794332) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053652125) (lf 990868890211549196) (lf 139103053652125) (lf 139103053652125)) (node (lf 139104127525053) (lf 1062977070374420584) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537050976269) (lf 117661167542358) (lf 1098986069003108388) (lf 33537050976269)) (node (lf 127007486189767) (lf 109963377115190) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577798375) (lf 108864469516324) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 846777889042399240) (lf 3326221) (lf 3326221))) (node (node (lf 1315106069256880132) (lf 1116978477548142608) (lf 8117513241818613563434) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 136353133691000) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194665) (lf 1098983323848310826) (lf 7584194665) (lf 7584194665)) (node (lf 3195205) (lf 828739301008506892) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 972854491231846412) (lf 286725)) (node (lf 56628540203047) (lf 13422149648) (lf 9003001993354556440618) (lf 56628540203047)) (node (lf 999912930287337614) (lf 1117010368754810966) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 1004411580500721714) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 3391869) (lf 9003074034455920082956) (lf 5033517067)) (node (lf 16376070322) (lf 702645111196188696) (lf 8707854098070271393852) (lf 16376070322)) (node (lf 8191327264458147414166) (lf 105015306240008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 972886377539240006) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 1135014318682636312) (lf 1062960569982205972) (lf 1237015)) (node (lf 1548349) (lf 9150404801462079504412) (lf 1548349) (lf 1548349)) (node (lf 138553297830044) (lf 1044957718492545036) (lf 138553297830044) (lf 138553297830044)) (node (lf 9335178535360133824700) (lf 1099008064269221996) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127537679366701088780) (lf 13423370352) (lf 972892974139195428) (lf 85837127537679366701088780)) (node (lf 127008023109831) (lf 1135007169977516086) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 122609103093796) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 972878680487821320) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597575) (lf 3227987) (lf 8707628891700623392780) (lf 1597575)) (node (lf 10994736881380318601250) (lf 102261024309264) (lf 8117414170323392626744) (lf 10994736881380318601250)) (node (lf 102158438020456222074355730) (lf 119860458422362) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121131123) (lf 1004423675531460664) (lf 8121131123) (lf 8121131123))) (node (node (lf 1206973497100812292) (lf 13423370275) (lf 882796790993436692) (lf 1206973497100812292)) (node (lf 93696104730989123407757334) (lf 900822190256504856) (lf 8117540277710028996676) (lf 93696104730989123407757334)) (node (lf 136903762043081) (lf 118753631862792) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056315) (lf 972888576562495562) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 1135014318951071772) (lf 1099008059235991572) (lf 14429642887)) (node (lf 2072765) (lf 981896879422521372) (lf 2072765) (lf 2072765)) (node (lf 843811) (lf 105015708942356) (lf 843811) (lf 843811)) (node (lf 2056439) (lf 2416082952) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 113262784806990) (lf 7748398214159633039398) (lf 221199)) (node (lf 127557845983430) (lf 1116992771199860790) (lf 127557845983430) (lf 127557845983430)) (node (lf 16712016073) (lf 134153237332004) (lf 16712016073) (lf 16712016073)) (node (lf 3260709) (lf 972885277557686280) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 7969840193544191967244) (lf 4630814725)) (node (lf 129754989936780) (lf 138551887888400) (lf 7969939296925250109496) (lf 129754989936780)) (node (lf 6241804309) (lf 981902372954128470) (lf 6241804309) (lf 6241804309)) (node (lf 8121147447) (lf 1062954528037240892) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239499) (lf 13086752784) (lf 1062947375842476052) (lf 3154239499)) (node (lf 1405189058732695606) (lf 109961364242456) (lf 9002956974950468698186) (lf 1405189058732695606)) (node (lf 121510733439179) (lf 122604941901836) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 1044950575089516626) (lf 16846119099) (lf 16846119099))) (node (node (lf 972878685320454294) (lf 107214598438966) (lf 846774590507466788) (lf 972878685320454294)) (node (lf 1597507) (lf 837769590141796398) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 118760074313748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 103358119837704) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826967) (lf 138549404860512) (lf 8707745999584586399782) (lf 1826967)) (node (lf 129207314800843) (lf 102262098362426) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 972882534013272102) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 1044950569250865160) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271623) (lf 3309933) (lf 8560199054298754662412) (lf 13745036271623)) (node (lf 92487031319406406267060242) (lf 1117010363385823248) (lf 8707746011679214305340) (lf 92487031319406406267060242)) (node (lf 1761367) (lf 122608834625599) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 1004423676336767044) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422740499) (lf 138551552344080) (lf 1062952873400696852) (lf 3422740499)) (node (lf 32439015923739) (lf 9150548914451132366872) (lf 8560280160873489334360) (lf 32439015923739)) (node (lf 8389369947) (lf 891789698409218060) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245805) (lf 1098997069152944216) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111123) (lf 1135014320964337722) (lf 990895278289027108) (lf 14698111123)) (node (lf 918844288368394372) (lf 117655261069358) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676933) (lf 105014500835364) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 882798990016725000) (lf 3326211) (lf 3326211))) (node (node (lf 10805805208) (lf 1116976278524854288) (lf 7969822195638356869162) (lf 10805805208)) (node (lf 130305886822541) (lf 117654187327552) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 1004410480452206634) (lf 16980484325) (lf 16980484325)) (node (lf 3522875) (lf 828739301008375820) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3162443) (lf 1098955282677268492) (lf 548871)) (node (lf 12282290311) (lf 7516569616) (lf 7305757427780161077298) (lf 12282290311)) (node (lf 6510206993) (lf 13422690400) (lf 6510206993) (lf 6510206993)) (node (lf 7718199347) (lf 990896933328093234) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 3539325) (lf 103358119837716) (lf 13624254603)) (node (lf 31339772796967) (lf 83569326538776) (lf 8117459212916736180292) (lf 31339772796967)) (node (lf 1777753) (lf 107764957872136) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 1044943978019749958) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3691175955) (lf 878304192388087836) (lf 1044950569250865172) (lf 3691175955)) (node (lf 68723839311901) (lf 837755300114546716) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 1062972117002059788) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 76968229961736) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682637) (lf 119860459233370) (lf 1098993765584617508) (lf 121506840682637)) (node (lf 7896134315035445444742) (lf 109963377508406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 118760074313764) (lf 1908841) (lf 1908841)) (node (lf 3277083) (lf 1098979471933243400) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3424599) (lf 7305712370893166362636) (lf 1597587)) (node (lf 15772115115) (lf 113254932676624) (lf 7748515317645549535288) (lf 15772115115)) (node (lf 133605361344659) (lf 138552156323936) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028083) (lf 1099000916973879352) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537246859) (lf 10939662403) (lf 1062940778772611092) (lf 10537246859)) (node (lf 135801968418983) (lf 9297996766251510611992) (lf 8560280149878373056580) (lf 135801968418983)) (node (lf 136354006221000) (lf 122610311200776) (lf 136354006221000) (lf 136354006221000)) (node (lf 8255332411) (lf 1004423676739420234) (lf 8255332411) (lf 8255332411))) (node (node (lf 18143619751945) (lf 13087146030) (lf 945847186716147748) (lf 18143619751945)) (node (lf 532543) (lf 8043708243428550230044) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 122608163454996) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 103358119706632) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 117658683834454) (lf 7969822193439333613606) (lf 86441664369572614215221262)) (node (lf 58829174300683) (lf 102261024358458) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315742795) (lf 860285396503117862) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 1098986069003108360) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 7305793435686459179020) (lf 1006706695)) (node (lf 11142112669538808283150) (lf 13690994704) (lf 8560262128882793775160) (lf 11142112669538808283150)) (node (lf 6241853509) (lf 1135024762163822678) (lf 6241853509) (lf 6241853509)) (node (lf 7986667575) (lf 1004411581708681284) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 113262784528400) (lf 909828284765110292) (lf 13892706439)) (node (lf 12416639129) (lf 981896879154085912) (lf 9002983996548232970314) (lf 12416639129)) (node (lf 138003407855819) (lf 860278797688422412) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019261) (lf 1062972121699680338) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269787) (lf 112163273785402) (lf 882806686598234148) (lf 1269787)) (node (lf 680003) (lf 102258876825646) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 120952655151124) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 118753161674760) (lf 8657838145) (lf 8657838145))) (node (node (lf 1318945) (lf 138551552344176) (lf 9002956955159259398182) (lf 1318945)) (node (lf 8043708269824413548682) (lf 13691846720) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023324234301610) (lf 1044940128051331110) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326259) (lf 1044953867785797640) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1188959098322862084) (lf 3539313) (lf 8560235083095773691916) (lf 1188959098322862084)) (node (lf 12550824083) (lf 1135026961187029008) (lf 8560181066288524214332) (lf 12550824083)) (node (lf 47834326425623) (lf 105012755791880) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077785) (lf 1062957271447273535) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013723795) (lf 89620398735384) (lf 945863679390810132) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 9298140881439586730008) (lf 9003056061838852423768) (lf 94905178124558541550665754)) (node (lf 6510321693) (lf 945860934504169484) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719085) (lf 1044956066809110620) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618171440365453450) (lf 13087014976) (lf 891820483057057828) (lf 8043618171440365453450)) (node (lf 1630279) (lf 136347495694382) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 105015306240036) (lf 7449944167) (lf 7449944167)) (node (lf 3227913) (lf 1062942977795899400) (lf 3227913) (lf 3227913))) (node (node (lf 352291) (lf 85766202163216) (lf 8117414162626811232298) (lf 352291)) (node (lf 1062962225558880396) (lf 136347495694400) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210991) (lf 972882534281707562) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 909804095509004300) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 7305658327697637818380) (lf 1106053)) (node (lf 1515687) (lf 100059853537296) (lf 8560172053591711318066) (lf 1515687)) (node (lf 184724396556304) (lf 138551887888496) (lf 184724396556304) (lf 184724396556304)) (node (lf 16443662515) (lf 1062954527366152242) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 3441023) (lf 115454224138260) (lf 13624369291)) (node (lf 65424767508519) (lf 819738699360550936) (lf 7748542345840383574084) (lf 65424767508519)) (node (lf 66526963769431) (lf 108858027065352) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956054201) (lf 1062972120894373958) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5838921751) (lf 112163273539612) (lf 1044953867785797652) (lf 5838921751)) (node (lf 1423205656265465884) (lf 85769423683612) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1827023) (lf 12818087956) (lf 1827023) (lf 1827023)) (node (lf 974943) (lf 882782497342062600) (lf 974943) (lf 974943))) (node (node (lf 990895282853224602) (lf 13691125827) (lf 1098997064119549988) (lf 990895282853224602)) (node (lf 119310502125765) (lf 112162400763958) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621357445551800420) (lf 120952655151140) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522845) (lf 972880879511109640) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 7231952416195958210572) (lf 1409359877)) (node (lf 1400973) (lf 138546787123216) (lf 8707746009480191049784) (lf 1400973)) (node (lf 1089990970752647314) (lf 963883577471844430) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980582645) (lf 909832140706365500) (lf 16980582645) (lf 16980582645))) (node (node (lf 112710479093893) (lf 85766403489808) (lf 882798990016725012) (lf 112710479093893)) (node (lf 9076653869361651826838) (lf 963853888912883736) (lf 9003056050843736145988) (lf 9076653869361651826838)) (node (lf 136354006106264) (lf 129755190755336) (lf 136354006106264) (lf 136354006106264)) (node (lf 16980599027) (lf 1062960575552520266) (lf 16980599027) (lf 16980599027))) (node (node (lf 48932092846101) (lf 109964250497078) (lf 1098969576328445988) (lf 48932092846101)) (node (lf 1564859) (lf 981870487116922908) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 108858027065364) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 115454224007176) (lf 1958079) (lf 1958079))) (node (node (lf 1564833) (lf 119857706958938) (lf 8117414160427787976742) (lf 1564833)) (node (lf 12175328519691862294538) (lf 109963645943866) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255266891) (lf 860290894061338662) (lf 8255266891) (lf 8255266891)) (node (lf 3244331) (lf 945866977925742600) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617434119) (lf 3211625) (lf 8560172032700990390284) (lf 2617434119)) (node (lf 91277957943849737030778894) (lf 963883575726948368) (lf 8707854095871248138296) (lf 91277957943849737030778894)) (node (lf 5973254165) (lf 1135026961187209306) (lf 5973254165) (lf 5973254165)) (node (lf 16712130743) (lf 945863686705791044) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143082815497) (lf 119859854393360) (lf 1062950674377408532) (lf 18143082815497)) (node (lf 1515673) (lf 1135019266484961304) (lf 8707836095766389784658) (lf 1515673)) (node (lf 8191345281055680184474) (lf 860285394758287372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 990910671653404760) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644171) (lf 963877535123947578) (lf 1044936275599491108) (lf 3959644171)) (node (lf 1728707) (lf 6442975278) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 127558314950676) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 134148203511816) (lf 3187075) (lf 3187075))) (node (node (lf 6509830173) (lf 83567178874896) (lf 8707854085975643488294) (lf 6509830173)) (node (lf 121509793849541) (lf 138551887888448) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788193594314408036) (lf 1098983323579875366) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506487) (lf 1062970465587003400) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1138699) (lf 3408249) (lf 8560262104693537964044) (lf 1138699)) (node (lf 133603213598867) (lf 138546787516432) (lf 7969939299124273365052) (lf 133603213598867)) (node (lf 119311441748167) (lf 6375505928) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950943320) (lf 1098986074036666436) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161436819) (lf 927848735823216664) (lf 1062957271447273492) (lf 14161436819)) (node (lf 102816351084699) (lf 1116976278525575192) (lf 9003074085033454960744) (lf 102816351084699)) (node (lf 139103053766861) (lf 972854491702034444) (lf 139103053766861) (lf 139103053766861)) (node (lf 139104664527069) (lf 1099000919389798492) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143888187405) (lf 13691846691) (lf 990899676335603748) (lf 18143888187405)) (node (lf 12027736546106338197510) (lf 900822192269770806) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986798631) (lf 107764957872164) (lf 7986798631) (lf 7986798631)) (node (lf 3178765) (lf 990889780730806280) (lf 3178765) (lf 3178765))) (node (node (lf 1466531) (lf 981870486713761808) (lf 8560172049193664806954) (lf 1466531)) (node (lf 1695823) (lf 1135043453861691456) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1044957720505810986) (lf 16040911055) (lf 16040911055)) (node (lf 3522881) (lf 1044912086343385100) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 8707610877302113878028) (lf 1597573)) (node (lf 1400875) (lf 1116992771199516688) (lf 8560280139982768406578) (lf 1400875)) (node (lf 7718264915) (lf 113263388786766) (lf 7718264915) (lf 7718264915)) (node (lf 16846315699) (lf 1004411580903374904) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559947) (lf 10939293712) (lf 129749620129812) (lf 15944059559947)) (node (lf 65424633258007) (lf 7896026202248525037592) (lf 8117513256112264724548) (lf 65424633258007)) (node (lf 6510288921) (lf 115461539381256) (lf 6510288921) (lf 6510288921)) (node (lf 9445854497302812229816) (lf 945866985240674378) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429659287) (lf 981891931620196380) (lf 1062970465587003412) (lf 14429659287)) (node (lf 12685107357) (lf 109961632546844) (lf 12685107357) (lf 12685107357)) (node (lf 876645) (lf 122606686879764) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 990868890009567240) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 981897981551394894) (lf 1062977062656868388) (lf 270359)) (node (lf 1044953874296258756) (lf 963870382258569270) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16712016103) (lf 127558314950692) (lf 16712016103) (lf 16712016103)) (node (lf 3490079) (lf 1098981670956531720) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 8560117989505461846028) (lf 2483134469)) (node (lf 1548429) (lf 119860189937680) (lf 9002902921859335503928) (lf 1548429)) (node (lf 7852466259) (lf 1117005965339394126) (lf 7852466259) (lf 7852466259)) (node (lf 2023543) (lf 990895278490615868) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 107214597963792) (lf 990885382684229652) (lf 1171471)) (node (lf 66524816023607) (lf 1134990677303099416) (lf 8707854103567829532742) (lf 66524816023607)) (node (lf 104576584825608357357961290) (lf 134148203995144) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315739) (lf 972892974609006674) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210760) (lf 981891933365026870) (lf 945849385739436068) (lf 84628054252200188107210760)) (node (lf 11806492703664705601592) (lf 1134992876326617116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 122609103093780) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 129749619998728) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564827) (lf 10939662432) (lf 7305793449980110340134) (lf 1564827)) (node (lf 113813212455051) (lf 927843784262795322) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846266603) (lf 1004411579695415334) (lf 16846266603) (lf 16846266603)) (node (lf 3440943) (lf 1062960569982205960) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 8117459182130410602508) (lf 11208417415)) (node (lf 11289668611578869858322) (lf 1117005965339246608) (lf 7748515319844572790844) (lf 11289668611578869858322)) (node (lf 7852498965) (lf 14965792788) (lf 7852498965) (lf 7852498965)) (node (lf 16577781943) (lf 972885278027612228) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035172900632860393480) (lf 13087146000) (lf 909830483788398612) (lf 10035172900632860393480)) (node (lf 1531963) (lf 9150512885654113337368) (lf 9003002015344788996178) (lf 1531963)) (node (lf 1810525) (lf 882810539720867852) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 1044957723592818776) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 107214866743354) (lf 891816085010481188) (lf 10537361547)) (node (lf 112713432342661) (lf 13690994734) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 129757338238996) (lf 15906709733) (lf 15906709733)) (node (lf 3252619) (lf 1062940778772611080) (lf 3252619) (lf 3252619))) (node (node (lf 4362346513) (lf 963853888912556048) (lf 8707664936990316838954) (lf 4362346513)) (node (lf 121509793849485) (lf 138552156323904) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441600868452) (lf 860288695306485802) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3359035) (lf 1099008059235991560) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033271307) (lf 3539321) (lf 8707854071681992327180) (lf 5033271307)) (node (lf 16443220147) (lf 900805697581842456) (lf 8560262131081817030716) (lf 16443220147)) (node (lf 119311441649815) (lf 14965571592) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445145505848) (lf 1004413780866187334) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946329107) (lf 89620399128600) (lf 1098987168514752532) (lf 1946329107)) (node (lf 9224227824150620029098) (lf 85769423536156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297944780) (lf 1004423672578670604) (lf 138553297944780) (lf 138553297944780)) (node (lf 9445872513900345131228) (lf 1099005860212703295) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237020685) (lf 119860190535770) (lf 972886377069330468) (lf 51129237020685)) (node (lf 113812943986823) (lf 112162400370742) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257863) (lf 108858027065380) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 882806686598234120) (lf 3490065) (lf 3490065))) (node (node (lf 1315106069256880132) (lf 1134992876326060048) (lf 8707809052178392956970) (lf 1315106069256880132)) (node (lf 113813078204559) (lf 113263120220238) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657969261) (lf 860290894866645042) (lf 8657969261) (lf 8657969261)) (node (lf 3227973) (lf 846753699786424332) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p35292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fa2a03c1590d6a107426154058d7a0bfaa01d3d722e642442239176a803145425753ff894212742498ae2a7fb0ce408e82b0a7f7142c3a393a90cee4fe6421887990f621e29fbc50b03ae13bc28d53f59f363c840be8f3ca7e74fcc9fa818103063c329facf3b02fa3c7a9f9cf2f1e2a05fc7cc52ada1f24ab422092a4a7e34484959844b25bd10d63108434a7df057c0578192a7db145432e83810915473e85891cf089647229f5cd651da6112c73d5269a1d249ec2259268886b03dc21a53e98a161d3c28d9355068542b61aa85cd0a8d406e856901b02fa46da9a3c049268d0c0619b8300a7cf06c40dd814286db0f5c1b653e58372071c0a153e3a7b607940dd819698934c3c624841d1899113e2278443087645d2227d187089e45ca9f0c51509654f7e289851508614f762c485850e71098e0f88262a7b707940a153d98d7a0c027e1cfc31f8a11047e64fc388a6111c7e153d7a7ae425c221909aa7af11742259188a7ab0d5c21a53d38ae601542cc807127a3216c3b9c83d0ee54f3e1a9839b0afe0e4294ad29507f24a6a9e6c0c504a91da62bb860b053a14b4106876910a50c0e19b8302a7970cdc35e8302a79305840cc53c78a9e16629e2c1ef00fa08929e1c1ef00fa08aa9e0c49b093230429dfd3bf027204d47f353bfa07604cc7f953bd9ec642cc09a91e6a7771c9c38e86a2a7731cfc37153b7823e122298fc34d0b764c7c9d953b5866e184c30b82fea76707bc043822a900320f440053b1836206ec0a54785907a1e129d7d3ad08be111c7e553ad9f8a11347ec53ab8a7214ec36453a9893a146a9d3c5ef066a031412953a58e860d029d1c3490aaa0d6a9d0c03903f94e7e03e9370a73b154c36c85dca737155c2d881ef00fa080411487b50f414e661a985170a2a0e529cbc139026a432a3e3c8810f8d4ae69cb855b0aae4ae29cbd17b0aa645f20a6c5470c5e17b20a4c149036605329cac0f708710a9619982a4a72700ec1ad806d27231d6c3fe5253865e494a9c7c03b06b509d6018811b04ea0ad29c6c08f079d4e2e0b1815f079d4e26209840d14914e1e3f787bd91261ef29c2c8410f2722243c946b9823e052a35bc6b90d6e151a9c0c5c50bf14de604783d0a6d3023c1e9535b89f60cac38353558fea21164238844a4a7078c1a249978d6a0564177419d8a260cdc36387388337066c0d8819c90c714b49b485dc83ff15440ff48578af201641bc476d83fa1d96037875f8f461d6e441876c8d4b1d6c352924f0f521d94400856324620d248a9804726a91d6e352924f0ac648c49ad91528d4b3e1c42b875b24821a942b392510a92454c0fe87a50ebe218c2d79253132d4d5e02a812b00e1494e7c3915310ae1524352856724a207f43d2875f0ef21d6c920935724a61b649129379047e40ea9bcc07f26dd265e2fe85d68d4b3e1c8a988570a9207f47c3923110ae1d6c920834d0a921ea43b2880106b51a86352871f0d41215e01c91528eb74d5c92985490eb60d24918856722a649449c085fd132d1d6e2a493792462159c8a9925103fa17f42a487a30f4a1d6c3af885710c64e0e2cb85230bb110661fb81fd0f461d6c40d8418a7030f5c92686d70bfa4dfe0fe85db26fb4d7c3d25379a6f24d529bdc7ad0ba920ae09e882b11261e1a20cc0d90bfa10629bcc54910021d943d481fd22a54dde0fe93758f4a1d7c3bc9370a6e71b5c2ee5371806a4dbe06c80a6a6db090c81d536b8a5a4da642f8881109507ee0f581fa840307ac01f8200a6cf16bc2ec53658b6217629b1c35b0bba4d863ff935f90e6218a9aec5fd0b2d4d5e9ab91530ad248c49adc04726a54d663d481fca6af1ea43b2880122a615a4918804706924d562a4835aa6a715240fe480f8cc204a415a4757901e1d5c9a8c7a103f94d3e40788810ff54d362fe85d8a697203c44087a0a693150c299934787ca0db29a2c55b04014d0e330812909114d063d3878390d61e0a99fc80f11021dda99ec6830d121ce299dc04906d14ce60bf80aca66f04fc33f88278f1a211c43e45df86aa209a2edc5df0a3e176a996c5af0bb9209e2e6809907a11ece1ed83d91ff11eb629185968e134cb43d6436786a20d9a383c7070e3a1c22004c0090006209a204c51708111da63b487b2a66b1ec4405c83d10154cce440880ea6630d441b648058eae2012997c805265b220442a531b86a24c6a3dac8810f694cae1728312a653201c4084007800e000c2d88228a64f047c0e6532580120004991c57306ed4c861f1836c8f9b1d6c42b47618ec21f32403c75b100d209e2d783b48f93204c439882686d70d441b547af8f5e220c3e4531f876a20543dd531d91061eba98dc56906d94c6611f915c902b1d9440a47cb91021eb23dbc7cb10e61eda98bc5750b314c5609181270061046e09281210061046608d811900614c4e35d816309b14c4628983bb08110d0e1978342a61f127c24e8ae789222b9a923d2470876113c9175247a462110c923530d836606ec0cc530b95aa30b424c8c24a613057c0b183d283fb07ac0fe5307883a2632982c7250e3a05841805303a45217f4915530197f2104c51c52ff80b6017c0e64c49989212742498c469893314c2488c48a5f7012497d52fda5fa4bfc01a80391fc14bfe97e8f27007e3c3297ec037007a010c78752fb87b60db297cc1e30681) (ReplayFast.packedGroup 6 0x52a605d8192a94713b40ee94a2a94f04a424554a5823e122aa51c49f26e7146c9b986e28fb30a943ec8890a9430d5c1aa84d6a93f193c152549d878605ac26d549b8776526638e8721292f136ca4ac1bd0811524e3cb818aa9231e543f2543d82a21aaca1e818aa91f1e2c3c7548d8f2e1b8aa45c11f263d52260a984c2a90f06f426d545fa8be0edaa42c0a729071df440154818f9a1ff2a3fc0d920e951f63968704a8f7012499054798d8a08bc181542d8d7650b2a3bc37f080d51d63c9818aa8e70d0c0c594718f2a1fd20afc15d02be00c2a37c161279551b638f87270e0951ae3be8868a8d308cc12354678cb21ce230dc61b0e7151962f98252a8c71664a30c7cd0f45517e40a8798a8bb1d549a85435861e50d2a2dc21f274d51662b4836aa64f1454993545790d61fc2a2ac6bb28a7058ca1654518f9a2182a27c04906cd51363d58802a897070c0a1544986824ea409f544782360adaa22c6c709b9510e327811708e9510608e82b4a87f0eac1f8543d8dca1e5e3cb888ea87706d40e18144a873047415b54378ace0d92a1ac743068550ce0b184daa863162c1c9542f82a613ac35484c4a85b0eec26d542b8aae50a6a0c9427a6fa1772a12c3bf0135508e1dd942182da1b1c26d541f86f6101aa0ec1010311506e0ea94078e9a0d0a9fdc74f06854f36120823f07e921be3fb886ea7531e343fa53a582a61aa420e84c2a72717cc12a538f8386052a9b9c86b10814d8e3fc88010f314d161fa83ef0776140a99cc84d107d4c8e0d78850a63f0dec24552f99e4e11347ab435b8a960d6a13ac33904e905362b2814ca55b0d249b1419f8c8a067a624c49d27f522769ff8c488ed307b43b4489b86924e4a44cc0390ed9225e8e092ac912b1d1c9d44893807a4ce2444c55326e5221e28694069107021c98f436d86aa0db2440c335279921ee19793a490e70d249c7486d86964c8a423c043268920f62ad81fc83ff07ac0ff425f83e2097a0fcc1eb03f10d16197834484a70cd4129422783de089a115c1ef045508a60f7822887730d341dc437386960dca1bcc34b06f10a9e19982a6841b07b4106420b83da082a12ac33504a9093e19a824e876b0d341da42a386660a8a12bc33504ad094619a8250844b07bc112426783e2099a132c1f104c909860f8826090730cbc97c4341865e0d0219fc32f067d0cf6197833c8ff30d241ad437586960dd21bbc34b06ed109e1a784268983143426044c58a1a131225fc50d097d1fde3fc87f68fcf1fe43f347d98ff21f623e2c7f90f8906be42381ae8f2b211c3ca47ed908e20e23bfc8470efd1e36423878c802b1fb400a47ab8fda1eaa3bec7ed0ef91dd63f687748f9f1fb43e74763907a1d8a410c83d10411dee41e877a8f8321b43e0482990f620a2417c87b105d21ae4448886906f222441b47e191121f82426c89310991d9e4498766906b224c41a47df91261f7a3e8c8930fa1056e435815a90e321ac438483b90d620ea419c86b10651fae43587ea8fbb21ac3ee481d90e62072409c87310251de643987789037220c40d47db91061f6a3cfc8810f3d1d564408754904b2204412471b91321c6a448c89d0e35214e44a871a90a3226c38d484f912e1c6a426c8910e3514b6427852c90972134296479f909614b23cec8530a591e66428852c835f1e7c0d7478f8f3a06ba3b3c799035d056e3c7815a802b1d9c00a47638ec600523aec75d00291d663ac80148eab1d5400a42ed86620bb2177c33105dd0bc619882f08987143426144718a1e11c2239c50f08e511d6287847487670d341d943b7869a0eda1d8c34d0761146e285851aa6430d44990541583c65052a02c33728094d1e1a89346a76f14549db50ad83ea42b29ecc33727b1494e3a79252a76716ec9d9538b86aa4e2a9c6c35527194e563109394a6d30d549b454198aae08024cbc331132d4de61aa937890af0d2c42b534980924d2299dc35126754c4e27d9312a5f70d5497d436986a20da226ac51309a90d961a8836487ab0d541ea43cf86aa0f3a1e6c3550799101e28b8406880b145c202440b8a2e102a159c33905650ade19c82b685730ce415c443186ae10c2182c33706090bfe19b82fe85fb0cdc17e421583e6085221cc357087110ce1ab843287270d4c1c9448d8a2a1232245c5150915122628a848885630ce415842b586720ad213cc1f704f108ce0fa8232872b0d4c1ca439186a60e421c6c35307190e3e1a9838e87a30d541e843d386aa0f4a21bc357086d121628a8484890f145424344dd8a26137226cc51309b1135e28984d689b7144c26d530986aa4c22a0bc353282d50462549410a7bf0d5c9ef53438a2a4d0a407c339101d474e09e88430f1721ec3c551c9a29e11848ad479b8f3606ba855d0ab2162474c22b91c88fa721ec3e951cf82fa407a854d0a9239d4c862b39320a82f018c2c58394a82b142c3a7851aa70b1d3c24f84ef02024fdc9c2940ea383470421f845908aa43ba8e1c309282547068e0844d089243c28e0d10b08c24a7221ac357086942ae8e091c308c242aa8e0c45908aa429a854d415215211848e05415889a1124853541389de4fa2a08c11f27d9503e0ea8309281b05440c4540b889a4a7aa04c461089a4a820cfc7470a1e501c20e8835106e224c444883f105a4ea40cf84728f2f1fe43cb53e983c6)) (q (ReplayFast.packedGroup 6 0x373c3d2935f1ace156c9a64c81898e4da257dc2511bae117c6e584611b72244c3d4877308b2371c6b38043268e333c6408afb06ca0e5c6de80551b5b03640374afb84a2375c2308db91902117c6e59347199e244c3d4877b1b590946aa18d670086071439681b7037e2bec1288dcb08ba36e42b489130f521e14082818102fe13bc2748db7199e0a0497d814309b62ba2128cafb2a86359c021825112261e843d487c70f0a04146e08dc31b660a0413e86931b6e36bc184830f04ca148430295510c79370e2b485651b72374c48987a91002359c02193a29b6736cc6dc844b1b8654dc14186fb2a960872a84c0870b760eda6d9c9130f521dcc57d8d67008636ca6e0cafb1ace010c48987a90ee6371c22b8db91b67554c6679511190136b61eb8dc118c701fc9b84afb95f654ec6e34b1b80fe02aa57dcafb050236dc13e8daf0202359c39687250d2653dc3d387eb1636372c22e84471b72370c2b486150c7a1b2c382950d06292c6e57d8b1b0436373a58dc12b15f61a4c6b382811b6e53dc3d0880519021e949af87c704fa36bcaa182511636370c30782650616318c22582e11ba636e4aac8dac98c7359c2a8954e963754242594afbaa7236ca489d4f71acd0b8e0fe87a526be4d32128cd671636373c2a88d1d008607f43d2935f04a2374ca8c934c84a3543c68e8337036e06fc183954d1b5e5554667819302fa2c241708dad047255346d78d1d036e06fc183955503260cdc667817d16120b841718339160609746b38b1b1b9e154402181fd0f4e1fac18b891315f61e840f58c63065a374ca8c86d50f3e15bc2b88250aab30cdc2e19321003208caaaad54d1b5e55641709554aab33474183954d0506359c58d8dcf0aa2010c0fe87a70fd60cdc18881012aaf0b5c5525555846e36b2aa6cb1b2a9a375c13e821caaa715a49a3554d860e347431282892a6e11346e155458f4e21c431653cf87ce4cc23c1c7830f4e53da58dcd672a8a155c6e9855b1bae347458d93cf0dee1be46e581811b6d4f3e0b88d670aae374c2ae8db91a3a4f3c6e583e30a0d4f3e6b385571ba615746dc817f09e62f7c1f38cce9637359caa2855d1b721524aa68b1b064a06dc0df8193268e065a58dcd670aae374c2ad8dd70aba36e42a48d1d038a06dc58d9553279e0f8c53e8365073a0512aa9cdcb09da2c52aa6cd672a8a155c6e9855b1bae15746dc85491a3a1bdc6e584531b8e17acaa3c39d06c955166b38d1d008607f43d387eb2a8a375caa695472aa20c5c1938db6aaa3359c02181fd0f4a4d7caa98db70302372c37b9550aaa71be4aa8cdd32a9f54642ee554d8d96551eaa28dd70ac2359c68e804303fa1e9c3ee87a90f0a550caa58db92a9a371c229953b1b9604149a39546aa9b3474aa28dd72a9636e42b08d67008607f43d387dd0f521dec19b868f073a18f41b5853f003201241198ccf2a8e546c6d6554b8ac2115c2258dc71b861a3caa4c6150c794f3e2b081c50e6e0724399812b2a76371c347863d0c2a370c2258db9073a0d9425a836b07ae123400b8409279d551e66785611a3a04040be8db7050236ccaa38dc70882370c30a863d0cca0b2aaa3cd1d0ac21a3c31e853b0c2a370c2258db9073a16a2aa2cd1d2a8a117c6e555459ace347402181fd0f521dec2308db92a83158caa0934707ae333c6e0807f26e23202aa1c0e501c6370ca9b8daeaa8311642308dc71b7254fe1ce953d8ac60d92a9dc135190154e60998c80aa6f0cdc19c953581ee188413c55338b8217b2a98c23f051554be2b1839d267554b60249330aa3316c4a8c8dacaa574d7c2eb552983f2549ea8980a6aa4b0f9c1b455238006001411587b704c954865f982c117090946128951f8f8a2242a8ed46b0155546e03e80aaaa330cdc2d585af046602646e0551785c254562d893c2aa271de43d2551181b201d2a87c2411b6d543617082391b5916562ec85230b29542e2b383e306c9542623384771b7a541e2b9805506f154160e281b70285540e2b993c6aa0311dc1cd857f072553fe0e281b70295538e24d94e2a9fb0cc4355884ca95306d40de94a8a9f71f443f74a3ba9f628ec5ff8411148128ee209840d147553ee5218c01081e303aa7cc42d0919186e30f861aa9ef010c0fc54f583761372a79c11f028953c601c855b29df01c4a76c75f03f953ae2c783a2a9d305b436384d8a6e71d049b954e782a21aac177432186424f2aa72c64f022e0a9aa71c10d0c8a11caa70c2590c4a0a22a1ec30d2879537e08d803104d60ad2a6ec26f0601536e2068b20a9b30b040858647054d4f0656293c11805535e24e8ac8a9ab06040c18ff2a9a704a424654d189c62a32a67c1dd027d5336a668c0709462b0aa66c49709322b22a65c6450cf553260ae8192a98f128c98540f181ea03c40e654c595ae13c454054c382c20c6c0c954c1866e05840e6547f82c20c0a621c1630782136a53ac4ed093e4fa2538d47f1f99297e52f8c5914ea103c6214a5f94be104c2088c3e94bf29c42068a5ea84b0334a12549f822e527aa5fc413182152f617894bb8fc21fc2a37c32328dd4fee0f193faa8ab13dca2a54b9a96252de05d94b6a96352c452954b7865652d627e819aa96705849ec54b1985a104c61854af83be4e9c3a687bd295b1fbc1a254ab80a60832a48d49103114f2605d831f2791) (ReplayFast.packedGroup 6 0x375c1288dcf1d1e16043d087a9266620049ba8e6907b23ac41fc957380fe0ed29bacd7d00721fe264fcdd71a0632c464f8eb100fe4dd46be85572741327e6eb8d7d1a06155c6588039193e37cc0fe807d26e955663bd9370aa4716c42d78df3193e3ac26becd7d2af54c96170952280130fe40049329264935f6ac195730002375c2c082511b9e0cdc39b81c91b3635f4aac8d772af20f6c6b5840b1b0608ec2fe83f9017635d45e08be306122ccaac1d5730b0255ecaac9586aaf755cc664803518f555ce2c095732af6560cac3cd7707ce3682ac1d57b2ae6375c2c082511b9e366c6be8d7707b6560aac2c5730b2d55eeabd8da11bae366c1288dcf1afa56146b595818b625602ac2cdd71b3609446e78d7d193e560e6c185af2b03152c2b985fd0b2e51442ec557baaf608e46b5557f87f221b2abecc6f00aa3392abdd5731bae16041288dcf1b3635f46bb8cc907b201f46c183f90b760ed4408880710da015463d557987b60f9c6c18da10b5e0fe4043886d2aef4ca41da5575802e0daaab9cdd71b36153c1288dcf0ff21ff43e688030eea1fec4028d7d18f637f602a85731bf955c63af94f6aadf010c7408c74aadb18549ea4dc78dba371a2c0c25104321602aacc0472ab155ae5be82c117a955a629f8232aacf1a3c2d4556581c603946b795371b11555603e807f1bc6327c728553b8076200c3fe87750f9a01c416093c68b031604a9d9551aaa215442a78d76aaa339a42ae8d9aaa77160412895512aaa54ec73455638fa61e3aa9dc0472a7555861208284aabf14e42f6555b87f20ddaaaac2510b025544aaa8db99b722172aaac2510b0255446e7955b1c9615cc2cb8c8f007209442c0955103f61ea43b987a1100a373c72585732aa9553e2b2954eaabb00e4647555b84a216046d79550aaab0154037841106ed209e413813caaa335dcaaa88050ff65542aaacd771b365554aac8dcf1afa15ccaa888030eea31ec02a8dfcaab300ec63d555590b62004aa8c87318f5553e31e853f0bd955362b286f70c79552e02a8070aa87010c09994eeaa8301540998070aa77543c6585539811a08caa87c1fd2a1b1ea44008872a61701f40534f019b821e7274cc5fd17f5386629c82149c2f00ec705c7a910024e8a702c1fd0f421ea43d188050ee61f346fec86d00de37e620885969bd700e43d081fe993f0cdc643c5cd013208ca2c0c2511b9e0cdc19c85810a5e152429885330ac615a42b38215009a0084011823304f2321c64f8e991e0238646d38f071bfa0d2c2b981f1007216c40fe87a1100a1e7c1bc860f08ce4f547684c9f866e0ce413c8233193e38146b78e131bba385c1a5857303d600e42d881fd0f4220143cf83790c0e382a64fc33704661cdc0e4930b193e366c77c8df3007216c420581fd07a21e84758933307f2021c1da4c9f869618240f88337046615cca8688050f3e327c4368df907ee16bc1e88deaaa1b1e8442a8597298e17f46d054c7807207fa64fc5730696327a985c33704663a3c6be8e931bd217f401c85b103fe32f63d2935f0bb1327e402879f10da16ec2d883f707a23ada643ccbd196e32546588c7b190a321c2d8834b0ae607ac304879f0f4207ea526d4610b2d16061288a4d0b021ccc6e781c5091e122c19c9331002e006c10a8c750a764f542208c9e9a4f349c61094c71599375e10c82508b0329341288339194a375c2c0839d042a3b6e00b83689baf29341288cb11b9e32540e4873708160cdc19c933118f6005c00c8033009208540ff8c6f0a721e841e882332666326c64283f900fe30962dd83b4949b09446128a4d1bad3a1656a8bdd97ba2e62740c039006e345a6ebcdcf038a0cdc39b81c90e4a06dc19c87330816375c99d8369028a005c00c801b0066085429c853b0b0208cc1e882792a1e543410b86a31a4e3b6c7424dd79b9e54e2693c4672616125c24d8ad0949b09446e7873703920ce42058a4d2662005c00c82150a720f42526c2511b9e072439b836508160e7461284670e5a0cdc0df83392662005c00c801b0066012410a85390a7608cc13c93d51bae1374a868edb1d02036420e8a4c984b30941288dcf038a1cb419b8737039206fc19c873326620d9400b8019003600cc024839d042a102c29c853b07a208cc13c8dd71a4e1234253843709b6085c14382830df618f25eec2bd05822f7276dc0d907f22922693c0d9149530961288339184a160410a8017266130961288dcf184a3b6c742857300aa0de440687ab2662363c01981fe984b30940e281b70289309639982511b9e07142458acd026a04e469384a105b23092a31c55128c607faa9cc219074d54664038758aa23274c15f89d6aa1f0cdc1198d0319ca31bc6648dd700aa0f440ff83f70f4220144364e0b88ce4f54705550d9a7639f46f58c9b1b0638241a581ef00fa01540718dd329ed375e6818cc319ca335c6758c6f1992334c1a581f101c6015404381ff1ba71d8c3d44dcf8672372e2c58063042934762e0936884a3094468e4dc78aae07f49be932c9b87008405e4dc18f5607f26dec5d910d236e63d581fa9b6f1e843d487a526661dec9af83b5014e10442ec4db38aba36be02381fd1acf1ea4667c8010ff12bee03f89138f521dec05543738ae60dca128c2511bae11846dc8afb0ace374ca8c845f1b96244c3d4877b2a82))) (q (q (ReplayFast.packedGroup 6 0x5c42824e398ae601541bb42518ae6094271bc575295538162b985989bff14949ae4de180224dc26e7c7270e3e18ec3804d898cc2534a6b7c03f00723c5a640c0ed04ca32040fe47b980860b84071822b0f721ed43b087a104ca14840fe4a95a63a1e8a0bac7bb0cf5056e0ad8175152933762ad860903fa098c640c7c70f412a5611f8cde82eb056c0ba8d410012011c2ae823f19ae330c0718c81152a3362667c0290465320623082811a212d563b387ee952b0a3c0fe87a10f961f1c1318525041a014c637435b83aa51ca12fc55d044f011c0fe415b82ea35040ad8e3119ba089c11b8de0844f34b42308e49089638e430a84571c76089c72380470aba07f43d2935f0f5220041a485b10bba1b2c14186930c7a15841ad8e40844f34b4023855d1bfe038c0fe87a11916373c6f08349001207b40298755010e38dc2e0844b08ba38e45a78e3c82b705d40ad8db319bd056e0ba8d411b66056a0bcc28f0591056e69880431c02319414182431ce2155c0fe87a10f521e9c3d287b50f8e1e149af955b0fd60aec0718009065a0b842d8817904ca097c113822b0daa1b3c305829b049609240418851152a06bc0e8815a968f04d4038417981c6002419682e10b62089c115826506260c5412f85d704960924041860b0c1a1d340bc829b2645056e17087eb0622076c3a183450fea1fbc0d7884d01d2020c354815a952b0cdc082830f2aad1fa62ae80470ff11eee3fb887e82eb35046bb8cc91cba55e468b8d751ae235bc0db81bf051205d40b881970f76115c6c747bb8d261fa43658ed1168e36842aa804501c60d2400481ed05c216c454a863d0a6215846cd85750f9e183c6c48b4f1b064ecc66787ba969f0f7c64047cf84ca1f3c3ce4b478aca18f454ac615089636223f4c0e3152a36846e785650dee35ac31e82e10c0a0c5413287c70fd12a5654a85ab0b62398a54ac555008a4ab20bac625008a35d46b8844b08ae36246c786150d2605d46b58dcf1c0a36842d585310aaa18f436592ac82eb35c4004833706720b840ba8b0116122c4414e87490cf621fc16b87f714f6076c1a2417585c2002419b8339020205e40ba8a95168e2d3c5aa829d2afb1d24630c67b10fe1fdc1a24a959ae23184004833706720924abe82d7152955f60048337065a0a6c0d787f505ae2a94556957b8e920d12abcc23f1991397672e8cc89da335ac7028ec78a6214fc31e4ec38b621772731ce051ad5397615d8e51847e0a0a6b3c52504c53506a9b8d411aee359c6c44dedaa6e11246c44d678896345a6a0d5371a821524aa8855d0ab6155c72b8e771ce2185c69884470882398cabc8e5c9a8354dc6b38e511a8233bc2258cc29a8335046f6953708963b1a6f6cded08c254dc22b844b1d7a1a3c7684ded808e54dc225845d08c23b4476185610c2e18f436586f703fa3b343d2935f0bba16ac2d88e051bd954e6192828a9ac314ec29985a89a83354ca9b8d412a7211246b05539aa6e350430b804703fa090c6ad82371a4216c42b087a526be177421e86cb2a72351aabcc6f72a731a3c31e4e5199be3944698552380a604cc0354e51848639c4728823f1c61394602195371cae0cdc19c81fd0f421ea43d287b50f0a4d7c2268e770c2e09f413c8e1b003600a4a918171030202f473183df1ca254e4aadc2371bc554e62d885dd061a4ecaa91c0e5020a04cc6474e7d8b62175a702c3372a7135f66be80089bd7014c0384d7d840608726b3cd7d008e359c0ff4d1d803600a405e43e187c234726bec1fb19be35f41218e709b9f0cdc2e195389afb00242ba87a30f9a4d72655c7ab03fd22262d88888993f12ec1db45818f421ea43d188050ee61f346fe425180aa556a004cd7d193e1544004825103fa1e8c3e693a11c0a160465583db07ce37ac65b42519c0a160465583db07ce00246be8c9f0aa209446e78e931cfa17f42d7944d8bb233966e08868995732ac0048d7d193e15440fe87a30f9a33949d0c57326b933966be8009193e154412881fd0f521dec3b98dcf192a33946f4d37101b2002c0374cab995600246be8c9f0aa209446e78d0b1d264e8465b4ceb8f521dcc6d64cab9c0a160412882391bd20f641f180091afa327c2a88dcf048207f43d087a9100a1dec6558ce52afa55fc6754caba616546c06c8cab0306322a6f4c0091afa327c2a882511b9e334c6f48c85274301543b6c0d90ed94dd603793d10b2d37ae64f8d7d04a2373c7498deb1d6e15cc02a83f9100a0dda725c6750b3138160049375191e327c1288dcf1c9615cc6be855100aa38129bac0091afa327c2a881fd1afa327c2a88d669baf51340ff40099afa011c01f803918de323c2c083e71afa00e401f8047193e16041288dcf191e31bc64a8cb707b6002464d4c9f9bae35f42c08cb10072327cabc93751df20f9cac153759bae32c464f95792a4639a49ba88030f564e846be55239bae548c64f957904a2373c7478cb11afa00e42c083db1d620fe4ac38df3010e55ec1da5587846e327aabdc7571af955e66be8dd70b0255442ab83e71df1327e6eb8cb11a06327c77c95790a3e55eaabccdd7193e3be46be8cb100721604abc82391be616ec75883d92b0739a40fe944d26e955ee6eb82511b9e3a3c02a85810a3a55441ec8eb107f201fcabb8376aaf3375c64f8ef91a0635f4658803903fa) (ReplayFast.packedGroup 6 0x3c14540947b08c239b2540ce451aae06e40e08d07032605f4540558b95de0f8cac4d5831cd9546628b8ae115ea103c4f44aef95de3bc42768ef10a26139c5744aef9de2144ca8c8aef09c22bd29bfc5150a264dfaa8cd5191de21cac39195892b22562c38155918df2563e782845f1aad562639587230e0a0a0437f55199de21cac39187310a26562434e95190e060ca4ac7959115da139454555919c561c8c39895890d3a3c1433993e11dbd563e2898a8709d22ba2ac6c2b5056e09b4ac3c2110a8d546677895191de2144cac355899de2144cac4958b150b2a14ac68ae909e22bbaac6c4e509d62bd2ac5c5150c6e18cc9ef84b32b163b2aac4cef103720704ac48196ab1710ec76f55898a260ca4a8c958795d213b4577551989c2139c57a546581965192532c5150a2e2994a8c4c1b8a2a292c28a85172b0e103c60d55878a2a3082ac1c46108963c14abfd4731d9555e603680a52ab71de43b75557814e1de43ae55198a2a145c61a8c4b0822298a532ca6529b710342098a5694cb145428b8c37081e2992a69c053113553463a6833ea8af515c3715481a9da01d2a39c61527bd50c60c98500a7f31a4c259537f86ae4e52668cce9282e33429b5c5130a2e4d662e083cca6a7144c37e84fea5f31b1c0b68302954b0c3c1868aa4a417018ca1851d98a1613b4314889527f219ea84ac31d27b12c76a6d8b1c950b2a14a688a869f830b4c15b4c9fa902165a3ecc0f127a9082e02c820a8eaf082c10685f10c8e1f62333c07f193d14b6019841b0cce14b43ab8f57275e0f8c1eb8fdf1f82155c832c1fd1b6f01fc2d78db69ee315fc1c84f018ef64d6277fc2351ee11d5e226852d8cce0d7c0198017069e3c9c7a081eb0ab6181c77f8f3d1e020f8c1eb8f3f1e6a14b43ab8e4707ee0fe41c88f328a5b16bc2b6857f0a5a3ccc40983f91c8d3c067808f409dff3d043338eff1e7e0f8c780c4451e753bfe7a086671e4e181c2ad81eb00660d3c2fe8eff212a16bc79a83d71e761b5c9bf4eff8ab6148c171466785520d943338f411dfe3ccc1cb8f009dff3c9c77f906500663cf420c8f3ea12b4dac9a6506585520d941ce8f01887e3ce277fc2a906ca3bfc11c8f2a9dff10fc79c83971e660e7479e85730c0e3c9c2ad81eb00660d3c78080331e4e10fc79c839d1e7a0e5c7998573003216ac2dd8f3507a20fdc41e87a10f4620143e6837700b23ca42ad85990ce2085c7964667889a199a6ffc6bb09a9199e33380331eae37fc7ee81ff0f521dec77f82391ee13bfea8d817d04823e7a731c5c107a137fe1548365073a37fa333c2a906ca199c1ce844d1bff11047e94667889a199a36ac5cd07a5199e154836500663f7c7ee8f5708823f4c1cb8fb50833152c9d0946103f90d8e09584b285530124019801b0032005c29785490a6215a42b3836306c2158c15484470882113420c86671fbe4be479294190f4a4d7c36a852926991b56a0c87a30f9a1e949af87a1104a039472e8fc107a612e4213846707264e847da4667802e006400d80330552111c220844d0832199c843844d0a92403c29881fd0f461f342978dff0da9378616c84b68dab07f43d088050f521dcc3d187cd1bfa41941c984670f4a4d7c41280e5084e12e41e98e5d20d1199e00b8019003600cc15484470882113420c86671d32468a333c0170032006c01982a90a9207f43d487730ef6036403a806f00160404321c0670145190606c80ac883314c42a4852f25ee468484284191fb9131603f80a6883350643d387eb0f521e143d081eb01ca00cc1a7841923b2014c075875500fa01e49058f031dfe00cc00c823305be08d4945817d0622041418a81db025a04cc36a81af0fea0d1220cc01728321e9c3ee87a90f0a1e8441281eb01ca00cc1a78215051a085c92d8133058a041416481d50e9205f40b983430fe61fd443c87ed0cee1c3c32286410c86109c3cf85af09890aa61549123213a3cf47fb94190f521dcc3bd8de91fed03ae1a780eb00f61d52154c2a91e7e3c9c7a08f0d28320bce3d287a326be1f349a942a98a6614c42a4852f1cc60aa417986672142442420c83d08ccf14c42a48667212a0f4c1e884b907ee181c297947326a6217c6f08866a8e70fdc42a885b1bc32014412877b1c72424c1c984671bc2109a9a9c5490bfa176c314859c9da313fc0b185069ab313fc283876d82c61372333c1fd0f521dec2d9c76d00164dc2210c4b70caa12c2179d127213e441c30381fd07a60f443d087a909720fdc40288250ee638e487e839308ce109c06c800d00dd0aa603f8421224e427c30381fd0f421f1c76885230b6616dc2dd90c10552431c076826505be08ca154d127213e07f43d187cd0f421f2c0f58d5d1ab20d3c12c82a900a638dc3aa828d021e09e4179828b0576166433686670fb10aa68938599215e19c486b82a904293b460fe87a1266607ac303807f069e1e7c2b990fd07220fdc1da49778e924c8a210ced108424ccc42f8e5c884316bc03f834f1c8e0edc1fb841d08420e44849857300aa0de44bb95189da301fc9bb4e638a6215242978ff91fc23fec21f93531fe61e843d487a50f4620143b9935f0f9a398c6fe8fec9cc72094303839308ce39747f783d30972109c2fe800d0b3a01c4332812b096d39762d7934c9c9315d4029820a9c8f01fc2d783b49c7b)) (q (ReplayFast.packedGroup 6 0x108c69a854f00821fe43fd880507f238e463c4499837207042898d9e884b144c63686fb09fd108e1a680d51c2a1454289851707f210941f18d5f0a9616bc2fe8e471802269461d8c3710224ccc40a835d0f9a217c3cc85930baa181421186270cca1b2c9ef863d2225109663c851701b22922052cd3f0cce03540e381b91a721d5c0528d3518f210946af856707c628fc1cb8d4b028a03644ed8c1b0932293a51fc5150a2e3b6c1c744258a2e1454a0b8d1f18f2014c01a83711a8a07b403f834d1c2a152c2d7841f10aa4d7220fc755084a1e7a052c6671a7e1d5c28b85151a72505c68f81ed00fe0d3406a8e150a9e01043fc8801014a357c2d787990c0a4f7c20f8d44814b01042a787f910061df42898a3f0a0605c405280d918f128fe2a780410ff21ff43e68e150a2e1454a0b8d1f0b32199437b8d650cde352c9f08c7902560364a6947579a7206e40e0809d147e064c5368d3501aa31e4020854f0a2e145469c94171a3e07b403f834d1c2a317c28480531b5a1fe46b287fb0ffa51cc3e593330eaa1f346a2820d076e043c07685990b2e54ec2db87450ead29b628b8515282e347c0f6807f069a035470a851306e229b46a284ff26a61bec6af8d650a9616bc303945e947f144c51f8d350a0229b663c80d50a260f8c6af80d90bfa29b251fc0d5147e01fc2a780410ff21fec99983b70b5e357c6a585130a061bdc22a8d64947f145c28a8d39282e347c03f851318f200d451f8d351b5a153c3fc8d650ff64ccc28183b70dee37da6d6c54d1a4b014c01a87f910061dd46d646678cce354469f8d651a4a116c69a4e158a2a145c2ba85731a3e505c69c4d259aca035469284511a9534966928d45097628fa6fbc5af1abd28fe2898df7147e31e26fbc5130a2e0e5c69c958f18f134961a8807f069a145428993951a4a4f7c21981f10a760384011939918f234e401a83f900aa1d644038e38947f036451f4ddb8a2a145c2ba85731ba336eca0b8e4e9b93145428b8dc9282e3a22697c5150a2e376ca0b8e9c9a0f145428b85750ae632d66e694171d19199e33380d495df144c27484ef184d205e04e83ec8ccf51cc04e81b90382354469f81951a8a12ec5778d5f0a9616bc33388170f56080468d4aef95de060c1208d2e95df144c59b8b2709da17ac59d4aeb8aa2080244ec2e12765040e1ee936a81ab2bac76f810328e63b2c06a843b1de1035606a8aeb1dbe040ca3d8e6d28e63b2c09585150a2e554c6838ad91d6a22740b88aef1d22505c6e88cb500a6355e01a80d90c82556c0374aef88d20fe4577489d8a2a144c2818637113931b6aa981b90382144ca184aef8a2a145c24f8c3495d72bac6ab446f81b20fe42374aeb820603540958515096632d434981331c5529961ef938c94b301642bc837694af505c10e478f8092159c9e746fd80924c8406e43718a2a144c21993df004614ec9cc410386e239b41a88f0501aa04ac28a85131aae040c226845908be03f47658edf1de24e549ef843309622bbc70a85332692006c1cb8efd03e20db46838e91196a3ad41a5805500fe0fe43ae85279026391a237c5150a26145c52b841d14b10dc61b88f0488db20bc3c740d581aa51ec736437188c2355a06ec72b0e46144c1f284ff0a02064438040d581ba3b2c06a8f05089a355a06ecd5715d63ad428a851308664f7c011853b0a664e6474880dd07f203547828df715d63ad47238d07268e560a06ec5130a2a10cc01193df0a764e64748853300364cc406a8f051aae0d449ca8e1501c618240f88df70aa62bac75a85af069a299440a88130f32117c1b88ef107ca341c03f803d0eb90356abf862515d63ad41a686fd14ca31b428485172b223b7c65a8d5727ca039401b82bb0d2650041cb8e9108de11b41fc80552b2e205c4088775100e01b41bb80dd01aa149c52f80150cfa021443c878eab2f564476f86fd27ca1a4ca008aeb1d6a0e5c74883f91bee16bc1d88e470976341caa98ef0ab2b00e4ac9d4ed2a95564637e81c70372123c0a2558388be3bc26fbcefd1bee560c77894731d96111c6ab558f81b20fe452c55838a261bdca3d8e6d07c613faa3dd5831aad37de77e958f1de23c145778d569b3f14049a9819295df14542898461089a39b47659321003610ca575c5150a262bac765851715de0f54014843295df2bac765853f27bd2bae289851715de341c9c683df07b62baa577cd9f15de3bf4ac48df728f6562e3bd87a92831562628985172a3302642e683d4a8f700fc98580d919692bbe9b583d907ba2bae73684431de12b661eb8ad6959f1bec2814a818d96140a37eca650dfa3b2c5408513083a2b3c5744a818a26145c20e8ad88f0303641fc89dc8dfb2a045778d570dfa341c1f295888dfb144c9ef853f0a2e1454219802907aa3ad41a6853b00464e647488d57086a38540f880e115de1bf4365850302e200f403f81050f021d5402a8cb4959f10345754a818dfa1b2c577851309fd1bf654086fd15de299439587230a26140427f8acf083a3b2c9ef861506521c02722d5530e012b5e2898517079e0f3400c853126612a0657784df14ca145c6ab951909fa560c73683e507ae341c75a8a8115062b6c0be849127d22ad2540c3f91d222a04578841113c52a065328491081a3b7c1cb8ac68dfb355cac58ad71aae562c57786f70dfa) (q (ReplayFast.packedGroup 6 0x31b62fa854695cf185c31e4ad78ea21a6a536c6bd04d20c7418081bb0561297608c81428dfb075c0c4449983ae062a237c2bf057a2bca219c74729950ebe304826286f315a4a9640dd8b1e037451f4363aaa61bf207ec3e3093103761d7947308de010c2a880dd0872145407e8e5b192611040fe8e610f520de43b9869306c6552a07ed4730086154428a845708963b0465180fd03fa1a4c3d484b30ee64d5a1d7c46f0086037421c80c30a2a144c28b8a5d1cf6113472d843327be038401486050a7e0f5472a83af19252976237804301ba10e406185150a26145c23093eb08664f7c07080290c0a14fc1ea8ebb19820ebe2a881eb069601540fe87a1100a1d543cf83af1c7111be06e846f1af6164e2308daa88df11bca398d8c81fb388465193e501f911be06e844b1af50de61b785150b1e4f941d184b081fb4f84099866527a5037607e85330ad24f7c06e8dab089a363206ec43901fa14cc9ef85691baa159c06e8ad906f2113475d8d151a3e3c2a1bcc55119e63a8c6368ece81fb10e428a85130a2e0de49a38ad925fa11bca39843300364c842c980fd199a361c423ca5d1b49164e97e8c7f18e632746608cbb03d615446db884688df4bf456c846f194631cc2268cc1084a0f8c5368cba88df4bf456c80fd199a361c2378d8c81fb01541a585512b2615440f580c3025604d407e81fd0f421e8c3aa87cd0b3219949f08ea900fe33e21bccdb51ba237541bc84471b1a328c2a8803900aa164c038812b02662b9c71045938ed61dd4402885d1c724e841fc8ecf1d460f6456b43799b6a375406185131b323b1465785510072015466e876b0eea201442e8e3906f2165c9d0841d081a164c6134cdd995e015466e8ddb00e137566ea8ef7089a3b126eac45f088e3b4a6e8c5150a26145ca39843327be00a429f83d51baa117c6d58cc11ba23aea6eacd99195e3abc6e8c3f9298e38e46dfc80b0f5136d66da94731b7e3bdc22c8ed89b7f117c2298eea9b6b36d46ddc453088e3b026dacec508823b6266ece27195e320e01b954098cf1c8c28a873118cd297606c83f90bfa2972633d3e51b69164e6578ec51dea1e3c1ec8cff08de3aba21cc4390a2a145c2c944398872320a313c5150a2e374221ccdd50072154428a851718ce372421c8c99089a112c2238d2f0c4e505c6dd83970ad2306eaba838e8c4f393c74684252aa62b641f18cd11cfe3a5c0fe807f0b5e306a21cc4390a2a144c1ab939528e610cc9ef86271a5e008c29d8cdd27320a3410a8dbe887303940718439193218843134ddb82562b9a633c4590882319a655c03919562172526ca4d03f910e628a851301c2039421c8c989b63010c0fe46278a2a145c3134ae78a2a4fe2061c5730aea15b45738dc91b62376c6e28dbf042e030a6e2c5150a2e0e5c1c64db18ae615d464184610896319e6338d2e9a0f038c1314c67a8e63262573c5730aea319c697947315ce326421e8dda98cf163c22c8a3e95cf15cc2ba858f28e63264220843b014a341caa98cd08187163c0618a3e8c4f381ca0b8db08187071c0dc80c3028e15cc2ba8dc91b5a04dc398858f0e461a8c33a8af30a2a2b9a061c5750ae636b428a80c326fe37546338c8302664f9464c84b10896376c1cb85750ae6375401b851d088e341c313955303fa33a43d480d90ee601d264cc5150a2e3714a0b8e829907163c51f4c678e461cc42c7869d0a2a4f942594b558a2a12c2061c5731c2a2d5406180371931030e061862696ab15d42b685150a26145ca0b838d27320e5c0118ddb089610cc6e240c39c2a15d42b98dad0a3a15b428a851703fa1ea43b980c3282e320c0998df6818715d42b98dad0a3a07f43d187cd0f4e1f743d487730f0a1e843e393e51c2a14942848c671c0e038c132826305223754099810527c20544332859d059601d4aa1874d061207540618b55068537de9cc804d00e1375628a85171932505c6414db58d3a12ca6d6c5150a2e387ca0b8db499a3145428b8cd09b3f1f2c3b546278a2a145c3134a5794ae0e8a6b4c7751019357e01c805329dd331e2a88dae947f029406a8cc71a3628fc6af85510f1e36bc69a4c578ace0124a924a3f9a36035451f81ff007231e251fc5fd0aa23854526486780920daa3e7c5130a2e0f6c9c6475798ae2d0a171c0ed0c1e1f3a052c0a52b120b8c433936b07b21d5c6b68c7f26d60f6406a8d690efa200c51f8d7a93eb27e44fa840d13f535a606c930a99d7060c055486799d60b8c05280d52b1235b42d8854b269a219c3bd939f18fd33ae6d282e381aa35a4171803f1976269467581fe9a47014c44c42e39a4616c401f80d50aa20b8a62bcc5709ca316a691c0a52b12348a6b4c03f01aa15446cf88030ff235a26cfc03f195603526b4c513014a145c2e083d500ee4dac1ec8103007e03542a88e671e0200fc0558183048238d26b2c3f914b134fea4180aa9a3f152c6978c6d9cba0fe442f93331c8d317e2348e1e9837144c3d487a50ef6306a61dc54b26b9306e9af80ab0bba05c45404a6d8a96145464e8ca300fe16bc2fe8e5d10be219c999877b1c8e0edc262840f083a312a51fc54f0ff1269628a851700aa014c74b94171ba920562ba85968eaf010401a8c928ccf00fc65546278aea15cc2c9cd69282e3602211c1e30e9e0d149aa9414814b199c06a8d3f014a) (ReplayFast.packedGroup 6 0xb0c550562ba21a112487956298aa24faa405c80b2baa2b12b13c74d06892e7e3228b9eac4b127455c4a9b857e0b0c54d42a38c8e0a8ab11cba5057a2bc2b10c1f30439587e09a90c8ac3b18dc34e561b8aea518ab0cc6370d3d21be1dd84068c071d34301886f280d31863a486650c8e11bc630558d859a56f4ac65587859a56f409494352b4a561aaf8c3a32be20ea2b0bc35306a20e92afcc35306a20e825e4cbc906160c3c5864bc997920c2459f47978d5605443cb4bcd8d52054c27584c28f2f1e5c3724b07960e0af45454ba788de2e9a5a2cb4506160c3c5884b45968a0c245e6552baa560a2aa3dc58328f528de4f68a368e6b1cdc39a85c7046657e404881ccac2b18a424e84ed26e550763dd867c80b301641064a2189e650724f6c9ed13de0c345105613a7da151ab08c37b091957f63a495fcac1f1f043ea49ed86160c3c4f6560d8b7a17b2b05c319060558262f38546a91712a4a45560781ee10daa95c3192a55575e13495d70601581632382bf273154462098bda943f287ca8882c30582285a50fca3513ce0af450f560387120192aeac4a12ba958061bf80649b87005c6e155ff8826291aac8c7290e5e564253cca7d057e29e2afec73d17e157ee319826d050957e604a95e6abef12dc35255f5962a2ebc1868bf096170c2c58555f388ee0e8aaf8c37b096554863a3874917d94e663a4939895472a8c15f8aba97572eaca9055ef8aae550a3b2c0390eca07e202fc05f2bb5472e02a8053239557b65e98c1505862b1a5d0c6450c8e2e82af5c1e303ae077453e55e99ba2537aae2c50f2b89579e2e3823297eb1584adc4bb197ea2c5c1868bb0a99b2b141618c10a78353349e055e59ba209d2340d5ab0d01578e55c81d116292e7e3238b9eabc315549b555db8e6e1ca439a87212bb5577e0458089039957761d183a909520e52a52c4a92949576e9ee8214a7c70b5c9f155d984d24254aebc1bb0569575624f8c10aba30b04ae855cd858657523c3d5cd0f0d575625095caaba70d5ca7489bc904f209c33f55d18e7a074425081010c5257229abc31b04e24d5a3ebc2a50fae1f44422878d10ea225409e845f0cf5573e16b8148ab470b3cad1487b83aa0c3c43d87bb2b6557360a98766a7cb14ec29f85f8868307449f28340ab9704040ed830f09e621ec9f2c7f30fea1e2c3ca93e4ab93042c323958eab8f1f9417755c58c8a53f2171c1f105c5570e0ee8e14ab83058418d95bf84d20c02adec1f303ee0aca9f2d3e502793f062878fc10d5220dc42955bb89e65246778830d02a25242adcc57b0b5156de01c8765298d31b62fb8c6cab6b09c418055b38e7a18a433d55b1a22210f487b55af8f5e0992ad6c7210e5e0b64318869cab570d5c1a98484ab5307dc1ab86210a8d569e027806eab4b09b415a55a384da51028e9c49f03ba04048e993f68d034c54245467d8d021c2c33e55a18e421cbc31c82db0d39567e18586ab2b3b18a4371559b81a20732accc1d713dd565e27b84daa9db122ca768484ab274f5426e559189ba06ec24647978f2e06229c8c2d9272155fe166957ea86713eca19558f904e19eaac1c02900460342abfc269101d550609482b8aa77045c2394d6980aa541c6b4806eaa5709e414355258e8213b428d54f9894230525d5c2c3057a2eaaa76c123086d539e1349094a9af06ec15c54d382160a923acc75b0eb1532e26d84d502ce4f52a53c64508e9528ea0b83a2a91f15cca3140ad80aa02b4ac254838c8e0b0433f548180725202a3dc37b0bf1517ea47813c94bb14dc29a8a5ca8a705b40b28436a89300e4a6380550ec950d609482b6a86300e401f8f22a85b54ac3d2400790be21a43da87ab000e07f2105c579041550060ea830f10f54fe641b87f0a7d700fc780930a800700fc7808002a6974d2c1db53e5834a0622560cac1179e0b0c5fe53df97a62e3c15e8ac6a7a71d240ed9448a79f0f941b353a589ee1bfa9cad39515ee127c62c53a1957a127c5f7430582da0c12384c7090b2d2f8e5f1840f17d94e661a087bb0cfd4e56250849d15e1202e24f94d68ed71dac03747b18f62202c42b53918e421cbc31c85a30d394e3601b8f48905720ac23a40ada7a201ba054c693096d000e056800301514dae01d806f26bb4e44439535782c20c029a6c7d126994d5630480e304c9327e64f87f8a6a7038c1d7534d90ea19ea035c03900d50b8e1a782e29b7b155c6de4c818c1e32023ecd4730fb109d62a18274a55b15549564e918cb23a42989c03f0831385639e8e148c8300d4320530f8a964d3224bc7412945067e24b819e9bb715ec6ed4d1fa7fe347a8ecc54b274139762a58e5c9f8313a49d248958a1622526e8c1251ba13c1608e8fc09adf011c6b74efd8cb253e2778c30d29cd310e27c8c429dbf0754a1a4edb89ee50b2769c4f928a520e63a788389d9f144c9894ecb8a9e21ca75ac07d045316c41144e9d898e0f4a321c34d00fe190c3aa4e918a8a150c98a80310706122a744c3bf019a101a736c661294d38ae2bd857d0e71389e2b1933a9c2b12748ec42a58c8e0a92703c16309b137de0dd81b30329376e2de855f0a8d375602e81cc9ba3083c15b406ba9da01aa6dac1db027936ae0ea81df03b62742219c49708653696285850f1899347e9878af3261e12546264cdd8b9a026427e84fb07a5))))) (q (q (q (ReplayFast.packedGroup 6 0x2fec1eb8d970dae13d40bf8d18894b143c285839718fa364433784a5026a3462411c5671a0a34342fe85110a16105441187ab298e31c2682c5671a0a14442858aeb0f522084721c4171beb036465c4d058a22142c2fe96df08292196412856310ca34142b185671b3a3beca0c85630a22142c3d488211bea105a719c50d0a1613e46044df581b232ca432c8250ac6159c77d8549197e21941f283db1dde3acc36b96d52666217c9964865904a158c2b38efb0a9232fc71981711bea21947774df58a1606447748e430db230ba432c50d0a161b5c27a883b10ca08dc2ee85b11be938ce41280490ac6159c77d8cbf0a22143405e8077011e3acc2d783b92666217c9ce823f1c85209673c88252da235e42af8e6b0a22142cb6e8aea904b5b6473c8cbf1ce65b6c412885f2dc2394c2d7823f273a38cab70c531169e37667168e58904b14c499988252daa394c5a78dd91cb15b6e73c8e732db63382b6ed6dd0f515b6e6bc96db0a22142c20b96df90461eaca0c56dd9042105cb6dc0d919215b6673c96d79a6632fa6dfcdbf06e5199e333880c9a6734cc73256d184863382699c45f1a6539e673c8cbead9f116c6a756cd8a22142cb674f038486332a73cce791e055b265758d8a9e132bac6c84f0388c23462774c50d0a1613ec6134e9b8a221434b684e798a9236ba6fdc2371bf50ece288850d098e3acc43987fb26665b541d98efb00fe021c682823d1be938b62268d329bb3181c286850f084e03946994da980464f526b1c0d92d81344e00c9330997f32fc74d8e2d1ac6344c7818da92ae204cc01b807100a608646ec4d139d3638b46b181332d9239e477488230eea1eac00080d91a261e3c7848da90a9636c274dce9b2d995b56288850d0b5e0ec2b66c21b1e0632fc774d6c91cf214442858415082e17f406c96cc9d373a6c10b8dd89d37086c7818819100a0dcc74d882110b6208c3ba8d63197e00dcb648e7900a615d403780711876036409a8f091a263ba41cb8c56ada71dd441143738a22143c1b956d180fe0ecab67c5fd08295b36784878f1a25584e1a8835d2c255b2e161958ead9336cc6d456b78a22142cb5b56c78f6a020c11581550ea95b163078262ad8719d42ce568789fa5a1a1dbc5af076d5b0601a806ead7f1b642a985d68c6b18bc31a8c6cad7b0ce432b87388dab026436a439180c60e4297fd2ff04290e462c58390ad77197424556b98fce0bc230cc61d0c321ce2b5bc7e9082a20743ff56b58c26184439c56b3a6d21b142e68302a7271aa427386dea65f313c1858bc29c4b032c9c94e239c4a388c0e6486d8fe620bca53840f2b0a4cbc43656b18abe16a2328c6530ca2151ab57c5ef11015ab638096098bc6582224dc645093619fab55c6552d530dec98f81c308154cfe262933f1c8d538e08686450e920d143f9878b105e21e46da94e3089a19eaa53c10d0936529ab53c37b074d4ea69d4962680eb0b0c92940738caa122a000c075000201cab52c0492d47158c1b545c18b820f52b50c5870e715a7e71585a8ad3b077c1a1569b89ce107496f551f8a220cd42f9951f04a95a6608e8142a683010c0fe934102095a5e0ef8ba6ad2b086c0a15693a55e111c95056918c2a10c2b47c53b0b515a362bf85a8ad174b8c95b56898c2e09e2b43c32b0bd61c1a1e6c5c907995a161699440ad070c9c38340dd81ba0352b40c1eb00a6374e6e981f8acff06ec0e1809a8af715ecab3567d8ace0f8c2f655f586a659f2a6ec099190e53740184b4386162d0a5e4cbc92be959b66098bd1061e2c7aa91c0372a45067e270819eacab08b4b3656478b8e5992b19c55d2ca957f62e89632ab4b1d1cafe55218e8a5482ad1c65b2b49534e16094d2a967196cad153578d824d5aa19c6bb286550d633094349dfb048c77e4c438d86310a191c3232965190e01a8642883f0d3c20f4c07ac8e30442488c06acfb160c2a3567b807e54a2b23c49d2c8d59e65ed8bbd06122caab3bc9b1083a26eab3ad2611b664592b39c37b1cd959c644b91c108ae10f4889413f827e4ea419e566f8e521cbc24681bb09b141462269050a5c74b8c2259124acdb05a4b05564dacda5934850566d8892118484b566b86122eeab34cb3106122efab33c269280959962c285f8868304041a056638c6e12da612c08718495986220845325bd443622c8451087e44328c4d189213611348ce565f8ebe07e2b2ec5592341596e0298055225959662ba8c3aacaf154497b56558aaa153c8cf56538aa2155c2ae92b4aca3120c26e564fac9e3cc479b84491e81593eb27846108963f2ab27cfaf089a3e92b26c44b231d592e8b99091089a45f2b24c16d2129591e2498c02ac8b12dc257811f0919590e601849515892e061848b80953b0afc54e56418aae152c8c9563fa13204cc8a9538187fa4e02b1ed0f1026648c280bc05500a6405a8e6c05500a64732b03c6212c0d54a603e9528ac77010c79856398aae07f2b1bc2830df60a1ab1ac85523b158ce2aa92b8ac633e74944916b24ce375e01d8dd71d95578e31d856a9b5736acaf1562f85862b42b16cc15057e2e3a5c0c15106b52c1e1608b8094f329e4583541da83a30b2b12c1db0586589aaf5c21b05054e869d084a12c49578eaf595e2a83b12845684ba78e9250741a24a79858629e2550c1e303b623ea237c46f174e) (ReplayFast.packedGroup 6 0x32fc34a8c410c52339a41dc16d28891a56288850b02760dcc1798cbf0d2a209e27b8c1c8d2b142c288943316621aec2878c35091e1c5c0d1942109aa136c0df8695095212ac43e8c3f17c259a4b02939917360aeca1a82110b511a56287850b0a2230d42478adb02021a542538c3f1076209a34ac50f0a16144461a842908f21aec4d189a10a1221f425b86950dfe376c39c4cad885231b264bc405081211dc1c381bd1032137240fd5910809206635f86c30a8d04ee09d837310323bbc40f8cbe903320641799547027632fc64b8cad2d9d325e09d96d690331444287850b10320eec61a85110a1620641dd8c9719cf30fc2538bfe992f04ec1b98cbf10fa20641dd83c102760d54247837305e632fc288850b1342218464b84a9073a2b6c65688270582561c5cd4cad88c2117c7324c97903232461dd8a3a904f1c5c0d181ad0e1a209a40cc50d0a1620646298789091e0dcc67e84a915d2142c2868c51169f2fac38b81a30e1a0b0c33f87bb2c4d21f6777881f88be355240cc50b0f12129c2868c088f131434285850f188d04ee286850f0a1604ec3c48c470a22143c28583bb18691e361cb839b103239aa3c4ccd5027714342858b4f184e04ec1b985110a1e142c1eb83df1cd633843c4839b1c9a324406c8055082e35e41ba4789969e33f2333d5b90b5215fc205413b969e04ec2548cfc82772d3c40f87890cce025c1e983df197e1564288850d0a1e142c574813b10e630243fd8a6b094a20140338375192d04ee286850b169e2ba43c486670376123c1b98cbf034606b43868cad01ea10dc230813b0f1a21f467e84a718a6339ca4182bb2b462e8a67ec50d0a163022656ccad197d1e265a785110a1a142c0d981b518721e245e2840b19db12946044ce78e2e068c0d6870d266d2f1639783fd09191e265a7850d0a16309c1798373169e1444286850b187211e40da847708161c843948cbf08c21e245e284a718112f16286850b18a618a462a84fd03cd1e260db8509291612acb4f8d548ccf2d3c288850d0a1630e433384770f12072439b840a8f132d3c333960708f6207c26f848f197e143428481a3035a142c0e680931d3a118460484a9094e2ba4629862918aa13f484a8b37178a1e2409e82bb19970b044078ba28f13143428587890f26503c5f54c9799ce036464b4667969e199c5a78cbf0a1a142c1ef844919e2328406c8a6a997311846a14b4f997e2d3c2638cad88c211246a14b4f898e32fc5a783d71bb12d3e65f82f306e6131c5a7954718ef3b242268d54969f376465f48618afa19642a3482381b2226240fc81f07820f1c411483b85862f82411c5110a16307240fc6670a22143428583bd187120662248ec88ccf14342858c2689eb14442858c3c86e732fc1b985fd0a9a1444285841510362084430885b27050dce65f837309ea346473944f584860dcc33384f5197e2d3c41d8cbe8ccf0dcc3338cbf07ba34cc2a6845b19fa01043fc87fd1036207a27acce11ca63a6c408881b09ea32421b9c66706e60f9c1f183d9197e208c40c933318ee3a6c67e845f198931de756845f1a79208e65f881f08be331427a8c76903f33f465684f58a22142c6764373903e3b8c33382f309ea343402483db06d63ae41cb8e9506e62024409882289eb32e43338cbf0a22142c06c841710324ccc74d8eb907ae13d240fc667197e1444285881f08a23bcc1f283d71a1a3ae474d88111036390a411c3b91bf5207e1f383e307b232fc288850b08a233f47568e9b1022206c20b80d91959199e411881f0cce332ca1b4d4f994e116463b4ccb8a1e142c61085110a160dec60e4c7d9a9e116476b4c7188a2117c6a446678cce163c1798833874e0d92333d4370f1e0e5c3338c7119ce20cc6654667a86e0e5c288850b0cce31f46bf80d906e6105c6bcc81d1011199e17985110a16199c1b98d79298e03643d48821082d35e61b28397192d33b606c8416903f32fc27a882305e632fc6ae881f08b23b8a40fc365268e368c40f8df51a19208e4118ced197e34662308d5c99db33b402380411e0533b665f854d08aa11243fc87fb100620143d58373048633b467b8cf11a32339a676cced1e125b2468cc47719a933b65758d7e99ab143c2858c20969f090c2a68865169e21cc6384b4f8ff64ccc1dc823919a921960208e9b269e1fe241dc24319da153402087f910061eac5758d849047208c7394825807e20f2411c24319c2324401a80d9047235e4a948de48773144428680870b760ee2252c5110a1a143c2858c4706f630e2179c8250a62152465f8865094a208c2fe883b1b7e36441798d85169e362c2268d189b2f012405e42f3a98e0bcc4114d918bfa36446cb94c70f4a1e8c9af87cd0b2e148c11f96bf1c7d36fe288850b2daa105440d88109b2317f4288850b0dae105440d882110c2216c9bd483b904a32fc432883b10ca32fc2478825104617f42b185110a1e142c6078c4b2d4e30f241dc83b104534161cb8366907717f441d8373100a58d241dc50b194e325c1cb8c0e9047159c6d184a510463b8c41d84f589ea3bca406cdc1101920ee02483e506ce0e5c65c8e95106736fca63482388b2357240fc50f072e32e474a80391ad113d622f8d5c894b159c288850d0a16208c6d18ccb0bfa105440c881f100a4ccc419883b06e63a6c6bf8d85094a)) (q (ReplayFast.packedGroup 6 0x264431a850699c3142c2038cc587762fe265fc5370a8a18f2653c5650bd931c62798c7098fb13cc1868c71a91a288240fc56906c91296252881f080d26de2b4836b003a151a252c4a502761434285835519fa0dec4db840b18da2d3e2b48561074525fe2b0863c903717dc1c3840a8f9315842d444a5873e04ec31287170a1a068c386850b0c2a33f424784a9094e0dec5748c531b1231445d182c10cf621fc3fb962717d5109e286850f1ca6396467080ed084e1f2474d439f82761434285839f12fe129430a8c970d2b0dec60444a58e5e56ac2fa813b29da0dec1fe84a50ad20dac00e95f4894b04ec286881b18da15942b086950c061294605497f873e102c40fc37b19f9206e286897e8f1b0d542b4836b06ca00743c646959ce63b8c22b8d5c87735ad430a83b8873f0e7c20483bb081610be1bd8cec877318440e28488873f04ec285842f0ad215841dc83bb07fa0e7c5fc44a58bfa39aa217c13b094a185439795ab0bea17dc2178546877304ec2b485610772180c7298e6b0bfa36fa301c6032daa3acc6c285fd2d6d180e99987fb1022206cb6687e91b390ee609d85610aca15a42a48eb91ce63bec6d187e910ca1fec4018d0d26661eac11b83b9298e3dba252c72f1af2325a217c7290a1610bc0dd899107765944203442f8e5e142c98f898286e70e641b242f38e421c7cb54413b8276180c40f842f094a0dec21a8cbf06e60bcc5a7821b050d129609d82f30742180a217ccbf0d2a0bce63e8cbf0276129440f8c710c060dcc6aa8399080a101c39781c3019a033c98f881f06a2180c25282f30a1e142c4d58c6d085e00c41af8c2099430deca45872f080931f665f82f30276129440f8c710c060dcc287850b10fa4d1c6628ca7087e3b2463e8ca0994f207c301813b06e6143c2858edd194e31f61cc80d9192e298a638cc7118fa131c6788459089a3afa678cd49087e350a662ccf1087e33da52dc3bb1841207e3018d7f0b42207c3018d7f0732144428582f306e604ec252850f186a26844d18a5b197e143440c8d190852151c2d58cc51d0e329c69b8ea6998b32fc09d8d4f0a22142c179837302761294301850f186a26844d1881f14b632fc22c84511032346421485470b5635fc1cc850d198a3ab47458d3780aa0dd440488130761331628882f30a1e180c40f8a5b1afe0e649a38cc51a6e34f474d805526520dd26bfc373027632fc6aacedd08b2355268cc4dd0376121c1cc8edd087e3b2265cc1670061296e252813b06e632fc52d8edd087e32e47644a5b894a04ec65f8cb9197e0bcc301881f07324bec288850b0a1e30d409d8487090a047c32a8adb14b630fc2508d4f01b233da65cc4c718e231f240fc4a5027632fc40f8cb908aa114421f8e65098e396265cce5f0892116c75f84c71dad31de16d8148903f144428589a30c0604ec1d083a90afe2684179850f186a129463b84290a8e32fc65c8c41103e307265cc5110a1632e263bc5110a1632fc179813b094a180c1d483a10afe143c61a89a11346206426a84dd0376122432a8c3f0c5231dc6204b4f969e3b7265cc6290b4e30fa63bc4a50a22142c413481f878213dc2f083ea8c0714442858bff094a04ec1b982f30e32068c386850b103e0d5c68c8429130631b463b83871032151c1e3840916b606f426d8a41181e2fe47198edb17a259b4301969d0ba21fbc2e787bd28b531de636840508160f1c0e196bb0a8d207e2528cb9103e0eec66a481f9972129409d8cbf103e31dc26e81bd08121cbc39086291b4a0b6434f4c77894a143c2858cb9135626b41b982f3197e1ca440c84050afe31da65cc4a50276325c65c872f1af31ca41fe94f5091132e665c84a5038634ce20483bb19db142c5fc4cb98276325c1c38353094a0bcc28584890e4e19646568409078e32ce4c18546995b06f41ff84dc894b04ec288850d0a1e142c2528c47187233b464bc487090a070c397840a969f115473544a58a161434604850b0a1a04ec1798c270a1614342888c39094a143c62389b706ae3a245a7931506be0e825a7d6bb263e1cbc32c84050f1b0ef42a3413b86e61434287850b091e04ec6238c51181212a42538ae9169e314a34ac6951972396234ac4491c5911f620284070e5e0ece0e1848c827704ec1b98cbf0d2a11f41d9878d080a101c39481bd09b90ece34a813b0766101409d86950766339c1ab82f30a16325c27b8cad0852264463643b388fa0dcc65f839b072e39ac659855908b60ecc7774cad8a1e142c3118ce6992f0d5c23e869505e632fc287850b192e26ac6278c6d0c5236942d395ac992f0d5c21484a718da270c31489c688fb1a5409d82f30a1e142c23e8c9706ae34cc6bc8c4f138e32b26bcc695027611f464b8d3306ae0bcc2858d7919ce13dc66a8983195935e664b850f0a1611dc6014d338a1e142c2048405037a11dc6278edb1841325e34a813b08fa21f42858c1309ee2fe240fc87d0a1e142c627862389ee308223ec50f0a16300c09d8d3305e61a54285881f06a611f44c18c9688fb04ec34a8d33103e11f41a9883b197e18a417981a30a161ca43b6898318222c7c5da8c6d0956188c5628259020256ea699c2f302761a5428583571a3211dc2148405130631b268cc50f0a16300a673c405080e1ca4a43487d89aa135c39494948d2b1444285850f186a) (q (ReplayFast.packedGroup 6 0x15942418e731b461fa440187ab044e39ca241c13b0ad215842a484830bfa36746d78e6a89070bcc27a4403aba22b6a1cfc2f30a22142c5ff42f3894a0e7c20182f30d2a142c66284a509060e7c20182f30a16303c09d85650ad21a5438e86250e2606a40d1870d2932137c3788bf90c06304c76983ef1dc61b7c7398b1f013a223422b8795030d120e252839f08060bcc2858bf9094a0e7c20182f30d2a1644390871d0276142ca4d83bb1da61bc420284090c4618f424181b50d1a304c28584a5073e100c1798b1f028e2b14252839f08060bcc09d86250e2606a40d1870d0a1659b46384403894a1a542c8839f0e421c7409d86250e2606a40d1870d0a1e142c40d8cd529360eec76986f108122cd431e8c4f036a070c346814717ce100c571481b8a1e142c1cf813b0aca15a40d181a90e261a54610862529361bc46278a631895129634a8591073e1c8438e813b0e2e143c285848f0d161294a4d83bb1da61bc420284090c4618f40da80cd08ee2cd42598c4d189e4f5400d8a5d057621ec5f344a582760e7c345848f0d2a1c8438f86250346143c2858c21132630b440d8477080a0f1c2528bd917f212a46309587172912961cf87210a1e142c610881b08ee1a5420283c70276264c2c8852f0949206e285813b073e1c7c390868b0a1e30843c4948b17f11e2625b84b306f60eca34ac50b0a1a0e7c34a878918121434285850f188e0aec390871f06f6522c1d98ae92c0e332a3c4c695073e04ec31287170a1a068c386850f0a16311c60482f3091e19ec43f87f7068a2faa34ac789073e1c8409d850d0a16314c34596ab1811164628585910a1a0e7c38f8721027618542878c470d2a0eca40bc397103d16461cf813b0e3a1c8430a86230776143c28585911841188e2028cad081116461cf813b0c2a1c8438e871f07660dec6568d3287670ecc20544cd846e4be2213c37b192d0e7e2668665073e04ec286850f0a16311c31184270b222cd43cb863d0ad2159461083bb07d51e5e30986151c0d1646287850b189e13cc287850b0a1a311c38981a90346312c6108c4f0c4a0eeca11887d17861854186863d14b615a440b4427873e143c2858623189e143462384cd0cca04ec31287170e26068c38684df10361744aa686df0c0a1854445888510f21f7c5d18b350a0e0eec1f183e910762f0c186943d0f2e3bc4625842708ae112c33b8ea10b2221925d1c6130a1a142c2878c471da6553a40dc39f0a1e142c3118c4f0a1a311c09d86250e2606a40d1881b0ad2312c6108a6389be0eec27c83ef166a027452d8307061a2f0c0b6883b086a298a52dd4932771206e26f84cd0cca04ec311839f0a1e142c627850d188e1894389863d0c2a30841dd84f910762cd45e1830d1896206c9dc46238a1a142c287839f188e04ec311850d0a16143c62386bb14b6532c30a887c969f05b4531c6c706011336287839f0a16133459a8da5027618dc6278a63061e2f9a531c39f1b4a142c28784cd166a04ec31b8c4f09e61894389870d0dc6223c3fb8a632d3a2f9a40dc88f0fee3b7c5f344cd8a160e7c2878da5135626b42868c470276189438981a30e1a18dc62786390c6231b45f384cd103621de44787f70685206e4d589ad0dc61b8426f85d118420eec769840507d60fc440c804906fa0daa266c50f0a1626ac4d6850d188e0c1c99792f9045e19440ce4403861e31c21cfc39f0386100c266850d0a16314c60485098caa129c98f44cd88060e7c0e181b50276189438b850d03461c342858c0906f6142424784a115d20e9c2c78147057613345f545098a1614341cf840318120dec0da8509095253ca284c13b0c4a14340d1850b0a122e8c6308bea8a133624b0382cd101d13361a284c98f7619e2217c56925f5100e201839f099210bc40d8405078e0d5432e81c90a1204ecb5a84cc90371c9c2408cac885f07240e185090e7210bc24684cf080913261cf81c90a1204ec20196b5038606f428583bb1db610141a9837b070e206c5a784ab0caa1ce424486c3099226dc43b4b4f827618f409d85650ad2142c60786031ce636cc6d14603827615842b485fd0c0639aa40dc403077610141bd839f037a3b6c0e4850902765ad440d880b0c7a12dc2b485650ac2397c3018ee29037100c1dd8405070e0dec1a9839f037a3b6c0e4850902765ad40e187130352068c386850b0caa067439c86c3136e206c24484c910ef0fac2b28cb290370dec1dd862508ee21f427c8c7c88070e7c0e1813b0a161cbc2fb85f50806122c24683570c2a206c25389830c72151a40dc72f073e070c201848d085604ec30a83570802339c06780cd037a553440d8edb197e18f4018856901720fba40dc72f073e070c201848d027618541ab85f50bee133609d850b094b2fe44c88876873f04ec31287170e26068c386850b073e123c40d84a519c212a4253837b080e102c1aa83bb078e0f244c88ad1185a133430a8877969e151a266c9910e5e0d546c4966f091a2e5426f84cd03664c5416095c90cf6040443b8b2910d63b3c61786e3060e02d40c94ce1894a142c6708cc5081133861cf84a519c211fc23b8ced096e1ca41fe84dd03620b5c0a14ced894a1ca41cf8ce108ee0ff441d887d0eda0d4c09d850b19da13dc285870d034606a4389813b0c4a12ac63ecc13158a2c7c63e8bb499db) (ReplayFast.packedGroup 6 0x544a5e46e18d8256d2369c6250e05098630482e104c104c62ab81308c17581c6c445d791ea23cc01845c181da5b122a0c55103f50cee2cf85a30a8d0a5e0fa8246844b0fb42e083f4841b153cb2e40a3807e07f4a8980a2826300fc83240eb8a8214dc2f640e78a7214c42d4405784d60ac2007c03f03f21e843da8eb5049216c42ab87a526be1f1c3e587ab03da4fac9b281d30e7e039c106800f00ae1b843ce40e78a4a15dc131885101ce06ba009c339065a00246328d7701d638c411a823f04820c941938de319be39c4aaa85b128321e949af81311cee08940098e1b04364c3c73440138b6250643d087b504561e949af87a70fba1ea43bd87c7273609241258557007e004a112c131044a39da009c5b105ce0ba4304828f04c6004c00680e70ed20a5c19d81d503a20b1219dc0a303be2c0a098c0eb1c6208d46f182411ce216c411f8cdf2aaa35dca0c87a10f6a08ac3d2935f0f4e1f743e38009273609241258557007e0c9c0f68c65065a0ce413f82811c0234c470d82e705d2038c14782630a56182c3aa8057052e05dc0989340852f06bc3fa8851052e2e1ca0385d6852f1d0c39e82c681d735dc0758de3047208dc7388cdf283255543d4877b0dbe34c2075cd7700120cdc19c80eb05c23804a9a8d411cae555401f834f1a62039438642259c020ce419b95351cae113469840eb866e0ce43c38e012a6a395c075827d1a62113473b40eb86720cdc3c38e012a6a395c1a78d771a8200fcaaa800903da31941968e1b03f21e843d487a70f6a1dec3f582250456092c12485230b721e5c1028297052a1d8c07580e104f2185c73b87cf02f606bc428833b0da60c4a3e7c31501460c4436981df26451e5e6bb8d41007e00240fc87a10f9652ac64747878f0e35dcaae81f91aed1e1e3d087870f6a4f0c0ad47878f421f1c294826501c634c238bd5150e271ed43d094188e1b5a0464746e18c164c8a36fc03d02fa02aa34ac557197a5062348c69122324aac22592d68d2356c422b844125451a360ed81df13c5126e25187f310f220bc3c582c308261d1ca53810d093610cca67854d00aa21b2311d46b2a3511ae2358d98894b07bc03e875489071a3c257446b88d603542a884830c4617f41218ef488d736cc73384a51d1a11ac65744a58a2a145c1cc813a88d736cc73384830f9e3abc28a851707f211ac61a94db186d11ae2418db31cce1f3c75783f90a2e11ac61e8c01073a124476c446b890636cc73387cf1d5e0fe43488ef518d61cac39185130a2e17fc2fd8695094a2ffc61c839d047e02ec76c8705166211ac7e08c40894b1a342098d2309491a566d98e6709061f3c75783f90a2e4e2460e46919b66399c3c784828d1b36cc73384830aae1e3c77a46238186165c42e87ab298e32ba241c483195d14463479644890733fc2418ef70ab6144475795891be2178606c93ea8b235214439451189063bdc2ad8cff00fe00fc9bb44838906145428b805300aa32d2241ccff0a223abcac48df100fa51cc762834f0905144667f834d00fe120e28884831aa1144601f81eb0eba1de49b744a584323732241c0e501c638449bf8ec48807159ca9943c187b6365a1cfc551298e518470242f389e2075c9b9422789d252220d8c655090906b641b882c827b1e1c09e41a384fe203a09dc57f071901ce288850b05e601cc252813b0e2606a40d1870d035a2b6c59886250c6e3104638830f17c106b6039850f0a1614441798c35073e129c63b40738a1e142c28882f3186a0e7c2528b31027601cc0d88591035a53cc56d41ad8a22142c61f810109423522039c5110a160bcc61f82270a1a30e44d189a10a1e30d4039839f070220642528b310276189438b81a3035a1c341e084d9090613dc620863d0c22100c254847f15b61a44ae882bb2b462e6a201d343276e100c5cd43c18a22142c17982270a1a30e44d189a10a1e30d4039839f0702206409d86150a8e178426d83c11839178609d82270c2a18f4285851105e614344138c3889eb13dca4e416b82d632e2039c2f31476142c1798511094a2cc42878c350276189438b81a3035a1c3403986150c223624a52848517362b6c253862280e7142c1798511094a2cc411389a31342143c61a850d187204ec27a85910d1a047ca5280730e3e18f434a94110e4e4cc42a384f70bc20c9c38246958a1614441af8c1c8d1b1444285850f186a39b45cd8b310c4a1c5c0d181ad0e1a2b6c34686238c4630fc348c1010942563a346c50b0a22143c61a8e6d17362b6c3118b31020234a434883a68c470af45f045918a1e142c2888c350c4a1c5c0d181ad0e1a123c25384a9187e2b6c080859089eb142c1798511094a2cc42878c350276189438b81a3035a1c341d0848f094e12a461f8adb0202563c15d82c1173650d410c83a2894b144428582f30a1a30e425284f91839129609d82f30a2214342858c390a1e30d411384a5090628ec4d089a309ea1e5c62185470cba0e043118df70915188e4d08797134613d4253863d0c070ca40cd4591ad962f8227acc430f2e0f6c02480b128664c541b5863d094e584a252c2f30a22142c60e84a505e6144428583f509ea2efc18d819a89eb142c28882f30ba22f8427a85eb188113d609d86250e26068c386830b10ee1b82252c0bb0907144428582f31839089e09d85490ad2)))) (q (q (ReplayFast.packedGroup 6 0x241605d8b0e86b70c3c1ad47b78c1e1eda08fccdf091e25f42488981023e127c4824981893a26ca4beccdf091e312c4c0849112f9337e2478cdf135a312c08f89c5094223f2670c2dd04c1337e24989c51302261266ac3351255332e2f7892a9303123c4c04905893a2412662c8d3082626c265fc1d502a6062265ec6a90e861b8a08fc35306ae047a65cd4bb1de132d60e0873898030d441ab8cb51802111c22e929c996b0d441ab8cb3a1e2442c2219114995f195c15949798f9601623dbc0ed05c209943db93b29297058417e493786660cbc16248f183d600fc03f945c914f12ec630898e889f00e420fc55728990eb66578db3195e0eb4146841f059a57e41a8835306ae45fc8a988c712f2229c4398555089e465465a9190914f015401d87fb10061ff43e587750f9a01c416195032326086402c91308ed309a415982b10e4e1da21d6ccaf075a107e6d98f4e875b57e4657893711e2229c2a1802f06a60d541ab803b196608648e589791b6646148c3917f2262454c2bc828f229609e416f894b0976464465a91950aaa16bc43987fb100a0eb420f4cb587d2401c06c88c8996757e449b8caf11e2009c29e8989842a0872478c2bb05b20b5c4c488c711e2191c0ed874902160d143f9878b10f236d4230867a995f0d448ba83511f4e0d4c94680552bf21d944c3841313090eb61d68a58995b4d740384ca58e4e1c7434f4c978ea2586202cc57900b1323e88d844b25b1314e3938700929325246c489b492e713dc629496f891e59c2463c97312de104c4634c6181760fb2627cc4f18c2249a63ec4b1084212324c0c5a72c2d23e647c883b11d9252e1aa8357129620ec4c04c7186a60d5c085810d18d7250c6c489ac917f22fc6c488d298d331a44e2874b139531a63a287471381318663089c898cb103c20989a69237242c6c4891a98c313944de4c5386aa0d5c6ff4c4f989e13ac27889b8989f248c271891e989b13cc2768922823f047c2434c4b8caa56aa623d11f08964b72621c269050930f61a98357023e12a42434c37837606cc0cb4c35a576112c87d4c09a5b6112c88e4c0186a20d5c96a92a7089644521f9c0bb07e52ffe22384431e61058e0b194a097f352ec4cb4bcb83ca53025e1c4f316512ec6185961497471a2c3a944cf8e72133c1b64b8787ba10225a1c6390d4116f62de85bf0e712cd6aef959a962317a42f28546961f0c940cd4b0d8c7215aa584cbb116122c3c1878bca96130c245a14b01864a0a22574d35f0bb52b8e643831929b92b7630a843694c71cbc39086a2879703341e54a5daca658cc8bd854b22f1296e8c98671232d25de02087f891eb195424448f3a1ea116495b488d95ce0a0a445c0450ff1048e1a9838102461224216854690fb153c2ba8c9e90f7455c337915a87970f2c204486da01605fc84e486587ba54ca41ec6f7194d20de2078adc85530d9c1548364905b047c32a84ab09111f3e33095408f73131cb0345b58272552a28fc58b042e203c10a44cba7a216621f0c5c909960f4a1b6c619086d0cb6263843684c312b40a442458216558ca6941998612506a0bdc1972aa6064a0bac0bb0331003e6a381751c1a54dc75e800f088e3b52007c00f1dce05d470695371d7a11346a3400f82ea38340078013066e0ce4aa985690c2e33d413c8d8f00364c841b68ee102623a920bacd8f02f638ec12c800f002609146f781751a8e0a24021955319ea01f4130851f0f7105d676a81b702f638ec1228def05c209640048337037e0ce46a382890506065c0c0862505762c245808b0d053a078c3a782d9068a05d45884245848a00fc11b8cf4848b0cdc6438ea504723b842d78244862701fc675424582f638ec2ab8dc703fa3b543d487a50ef64d7c122939d1dcd091600780132aa633d403f86df1a8d05ee1208ee1046a37bc6c7823f19ea50643d4877b273e3292007c00f1dc209040bd8d8f10ca3834023855d001e3b8471d8837048a20b4130c1fd0f421f1c3da807d05c208ac64093b30a523af475282650c2a131c0708436848b3b5422e8d4682f7363c4328e0d008e15740078ee118d200241968ee70c1209141f08e3b107a1e843d387b50f8e21c43f587cf0d9618b4416860905c209849e193c504ca0c54189829b053a16d42dc824901d205ec4bb47cf801e3b843e7882d847237ba3e7c047107a1ea422d8ed50f4e1fac3bd87a10f8e1ed44328e0d0c12003c7708c6900120cb403e82e104c24f0c9e293b304ca0a6c14e85b50b72092475280e90f9e0f744168e3c87c3003c1208ee0848b363c0078ee119ea0f841228e3a87c3003c770823d1bde21947068047107a0b843d087b527663a9441683e0801f003c7068865aa6e3af42258d46801f003c04e883786b2056a007c8651bde33d46c787131c7601f402085b1106e3b9c2aa8c69001207140e4832d036e06fc9a887b52a2a3ad417382e904965064a1487a90ef602ac1408e23051e003a389c7132a2d219643280471b1d219611a8e3b066e321c75283591a8e038c432809d02b521961a4800903da33d403f817d01561ddc3aa8053194920de2308d4684131f1c0f6860901c61e7c3aa8209075d20b6224845b1d7a131c76a48278a2a519a40dc61b04f11e5e29985ec85db0544176478797562bda3b4c1bb06010d6e3a1815309d60d6a386c3092836) (ReplayFast.packedGroup 6 0x32b2017c357005e226c7a6402f82c60d4c1aa841318ca101c4a381bd29cd00b63e88747023e20bc3228473020e11c423388790ba20d441a9835506ae4a7425983f9005a19fc15d8143036a101c63288ce805b0d441a994ea804f047c3e88645108621e43a3882f08e219dc2b9883f106a11cc0d284c30d5a1c4426085b703561ef4414834708ca118c022854f0ff21fec3cf81ed03de095c451401f8ba2058c0cf87d1023e00bc013802d068e0d4400f835506ae253c454899307f6175c41d84e1187a263429a8645119a078444a8843105e20a44288473122e140405e8111022a4a7c8368041013e1d743aa83270ef21fec93c87f90dbe15642324851833e253c0b081630fa219141fd811f105e33c4a73893887e713f41f945d1823e174425783ac8ba30d4c1aa835708fa28ea09ec101027914d698383fa897b0d541ab88d71076230a25dc4ed08450fee0cf835506ae253c41d898e82c70fec0b1896287f712ec4c585430a6a18f40cf87d106a20d4c1aa83fb07f212f43148967133626a41f683eb080e101411e81bd0e52582a25ec1630a8614d431e85d106ae12f496f45d1833e0d541ab8c4f189a260225ec4bb0a8614d431e84431b6646721fdc35306ae0fec22d844925750fee1a98357257a110c9604163897a221442881631316150c29a863d0fa20d441a9835506ae229c4c98cd513720fac273969b0ba24b7c4d683fb08fa223a453c4bd110a21440b1898b0a8614d431e819f0fa20d4c1aa835709da4b0496f83f9111e101c23e9677036a104c46693c91185223e4bd841d133d22161a88355111d214642884bd8fa2239c45384ff0976262c2a185350c7a1f4408f835306aa0d5c25e92d9257a0fe444289070966119c23e893b1352268c4cc88f6920f01141ab817102563f2c1a98357257a0fe41a88055117e41cc1f492e527461fec4028e3914b24b8c10c90a8917f01fc06c9578910b150c29a863d06ae444c25ec8a70976262c2a185350c7a112c493835307f243fa1fdc3fb00e612f420e8885129227244da87472672241a442c0730e7a4e4c442884d0c8e31ac20788be914f067c1aa8357134d12ee0cf835506ae12ec45389a70fa2254c473c6291392239c20989ce92a7150c29a863d06a20d5c952835506a64a54493c953083a1f44493897b935224ec4ce89a3133225ec61e88f6924f0d4c1aa835708fa234c49389ac92a70d4c1aa8357133e11f44dc88d7124f104cb3b48a78976262c2a185350c7a0d441aa835702c6214495988a7254921463e8835106aa18a444744bb9316150c29a863d0fa20d441a9835506ae258c4a989bb097618a449395d309d24a7c947841d07f221444da44bb86a20d5c95992a50976247c27995d29377150c29a863d033e1f441a8896712b618a427392b292a7150c29a863d033e1f441a8835306aa0d5c41d8ce712ce254c314929492c7067c1aa83570a0620ec4af88c30826258a4c5c5430a6a18f41a8835506ae262c94b929b089a43b24d3c4f91076253a4c5c5430a6a18f41aa89a706ae262a4ccc6471331269e1aa835708921184880498ba58e112c88449878c8e0afc33d4935823e26e421182bb057e576449f483986a60d5c4ab8d89126917ce3938702833f17cc41c87d1033e261c49145f39316058c2f9498b93161f440cf89871325266616095c2931713e42f9c7d1033e17cc4c3c8c712631aac0f18bb08be7067c3e885f312621aac19889b9128614344e08c6b0e7a047c665884f130a21e461e95b3058223f2498c35306ae36242f9c5430a6a17cc31e8cdf023e12cc1d6419f8be620e4493819f02c613e44cd419f8be6067c4e4488f98c2266a0cfc5f3137a143441c8927111e1f444a483310e8e13840cf89b5120e24c441f4907912a07744838c3d1315223e1aa83570d4e1ad43b689bc9073231c3e885f3111e27240eb811f0e8e261c28d883f10921fdc4cc86a706aa0d5c35a89bd09ba0c249c28839120e0aec9f349998e8e142c4a483311263213449885ef139d261e27789c8911f13cc2a185350be618f43e8873d061a1aac31486e3111e1fdc4c382bb2802231a4c3c30d0c521cf435586e3110a1f7c497cef104b20a1a428c47d135117ce2f983571d9e25cc428891691bf1d6403848518be625cc08f898713250fce1a883550bd60fca2f9c7d106a60d541ab8c6910a227044dd819f1362237c49785f308fa269a46fc35306ae067c4d88d89128e191c35a850b09c20cc4426883f112a078446f4851933221444dc841311ad214663483310fa2143435a89c518d6332c42887ed1396268c20888da99e31074a9d49cb86a20d4c1aa83570bd611f41f589ad09be221a4e2c4130fa20d4c1aa8357033e234c206847d119d26664c98999082623324c3d1c3118d238e15f92528fa327144e5841311c50a9646d8c4b0a1a33543e8876719e20a940ac82590646257a464c8c90826261a678c92319aa236c0a98c4b0ecd242642187d3107e22e46788cf50ece03144844cf5829e0564487909529ce0964a69890a99e30cd4484494986a60d5c322894899db0c64675c2690505337e16b953898d70d4c1ab86450c8e31aa625c0c5125523e61aa835711f126ce186940c92770d4c1ab893b1b12267245fc35306ae22fa4c0c83b12cd2526323894892370d4c1ab86450c8e246a4bec075118d)) (q (ReplayFast.packedGroup 6 0x7dc0f981f5061205448d291dd27f61fbc3de87df05e21c4435a86b30d5e094c06280c9018e227c46a826723c2232c14785eb09ee22f4a3682b2834f07dc0fa8155280a069a133c1f5227607dc8ee81f3234a07a410d91f11eca15d42a880390f32212c3b1931d04b652aa0aac155139a23940d4c413138d05563eb86d302aa077c0ed82d7116105560fb81f502aa1a9c35582ff034f25844608157882625720aac7d705ae1b4c3a187d705760d143f7846d02aa055c0d382670bde0aec0d4834484cf0b344a241a988da03143f787f5066a07dc0f98073082621340d7863f020e0ae44a041a788da07dc0f988dd117a17bc3e785d10cfe234446095c511c1055e36987430fae0aec1a281550fe61fd40ab81a711620b6447083f3094623620d3c3450fde11b419a80730fa221320d2c073035d055e23683350e3217bc46e88ff018a042c0d741558fe61f4c36987d7057611b40fb81f5034a053c17e81a70e2a17bc4b088af061605540ab82cd128a0a9c125913b0d5a3d920d3c1f703ea053c17e81a9034e1fbc3de86d30e861f5c10d846d066a0954129884d0aee1f6c414864f0c8a192441f82670f5e0b9c7b994ab152a20e23d7c9330cfe2592133c1f71e8e451ca5587af04cd20fe18582cd1265099e17380e904cd20e601c81f890531fbc3de81a708da094c0fb81f5029e0bf44688955105226ba3edc7ef0f7a069c2368253010609540fb81f5029e0bf43ed889f11820c2c0aa82e7228e1ab47b947db83ee07cc3e787ef0f7a069c2368255066a1d0c0d4884d0aee07d40a782fd0fb625144b08647053a0c2c8a38f73242220d601c94628fb71fbc3de81a708da094c20884130fb520a618582e71ee6484406c85fd205a090c90947db83ee07cc3e781f5029e0bf44c189a112ba25041bd830b05ce191c90791471ee60e7c90847d783ee0a0a3e8c7ef0f7a1fd419a80c503be2204387c2a1035d1b963a1969d1dbe22d2369c8c512e21ac6209896c8d5b00e4b40467f83ee07cc16a8cae8cf7204c612462b954225b40ee88ee8baf183c9928c808ba307dc0f981f505fe0bf439394d68a870ba414d829d264514f624e95248a6b2484184895c898723144608309116912f60ef962688e70c2cb4e41ad835a221a238c4eb197911b6236892c852f17ac05d829688db22ec209892888cb0c9c123446383ee07d418e9404883b074477884f10fca52444228137004d0fce32387d310f2534ca70867a875b1574691435788ee482a1aac6850d161ce21a9c45d089649221a8c5750aa216621a3d1c1112e25bc64742a58e86515c19f425789d213cc2778c548357075c0ea81d31461067e27886e4823f137426b86bb0a0d007e00f811e830f076c9d48db482c7193c678401f86a60d4400f85a7074504f63a8961c823f23244c241119e8601647a540a18fb61e8a017c7290e0500b632b82b6804f1d0428d401f8fa2007c050835706aa044441d802f003e009c0ee87d10e8e142c0958163023e0d441a9813d1236247c0168895108621e433d91c109663624485810b121104f608881630646096435e835706aa20ec00f802703ba1f4408f81152b8204f449f87f509c2211444a413d804e007c4be87d0822b07743a3864702161f5a088c02f003e009c0ee87d10e8e04ac0b1819f023e0d4c1ab894f121e25cc27e895b09c22254421887902223004259832908ce30dc41c848d0c8e1c7c39386d30cf5044600f87d101430b0c463402f8fa2007c46382c30fa2009c3a3801f0256047c1a8835306ae4fdc421887923a6041c1d684b70966123431f94eb0cfd009e46388db1896007c0ec8163132625cc4dc819f12be1af463887d119aa047c3a482c3004e248cae08943054a52b2013c50d0279007e0b1801f07e6058c00f8973004e00b601684e109de247a016c92309d226e2013c163003e25cc2e887d1023e009c0168cd518d623f446d89231372312c0d5815303a61434017894319e2045c236402f859e058c0cf895f27ce539a016c11f0e8e22549fb81e11171009e0508467004e00b40b1801f12e6067c3e885430a7a107447c802f0c4a231c16b82570cc624d2017c7d102c6007c4b989b90e8e191401740a18142174425e81aa81431f442e881ab0e8e009c01688490fee210c43c8163023e30f446980a1118e0b5c9f394e7130e24f2050c1e102c61f4431288c713620b5c12b9627057e24f2016c163003e25cc2e8819f12b623b420e8c3d12ad009e4208793107e20d4421882f02c6007c4b985d10d96067c3e8811f068e0d5c01388a512be243c4ad88c311da1d1c0eb8153044e30f4260870f0d5a1ac44ab847108e6044408a84630c5600b4230818701424ab447885eb2319118e43c88290fa2047c1a38462804f174401381ab08ca12f64598413120111962e88027035630f46624257863a310a0d5c8fd187a26b2013c83f106a1ef4421882f02c6007c4b987d1023e191423981ab022e009c47e89231372250c113871104ad118e33b846508c615cc2a7804526c5095e0b1831d059e29b4b338203043e095c4954027823e210c41787d10c8a11cc08b8163003e25cc0cf835306aa009c25e893f29ce06f42038c64805f210c43c85d1023e0d441a994eb0ced009e0138843023e20bc3e8864508e6069441f8835098200b43158115022e36cc01743fb8076) (q (ReplayFast.packedGroup 6 0x10e2327c329032d174e30386091cb64dfc701447595de2ca2236c49d27ed082e327949f035e11d430795af04150bbe05d819a84471cbc39085f70bea06a434f422196162c4a104caa514f60c2c53e41a38502068a0d7c64f2a7506a631c86310795067e24e849f15250626250849f187d055e13c827f25f1044e13c827b25f1043e035810f02260c9c4724113821e01ac19381a91399043e035830708da07dc087889f11ba1cfc4628325063222d437288c103aa1fcc3fa87ef0fe21aac0a887d30f2a1f7c435870d05de088411181130ba6055c9dc8b810312189401e828726160b6416b82cd0eee238445888bd041253620abc4f111b1044e355806b060e067c46c410f80d60c1c1928319021e25c4492896103be1d0c1a181510d561fd43f888450f2a21ac4df84f1282a1bf422c86e2821f01ac18c815700d60c941838711021e1fd4a0386b0821f01ac192871108da17bc06283070d62501c087806b064a1c44355873f08da17bc0628307066a501c3fb84131242054403981af0e1e044c4a0470f8e1e224238ac6bb27491c460f081d312411b4e08c814480c301846ea46b782da1b1c18c95be8d6707949f381928d5f033c018431d863a18d41178dcf07951a3605a80af08051946a2993d886d3158c02483db07320da2326c72f0e421a722cec1eb1ba5166e3d880588a3b167428e859a806f00dc5a3464b8b065a820d6c1ad02c5007e00f8ae28c93007c5884635803e582219dc01f067518ae00f89b68ba3007cb56457b803e20622bbc01f10c105ae00f816a82bf007c0af4547803e194229ac01f288d147e00f86348a1f007cac6450b803e561a261c01f2bd1126600f8c6c88e7007c6ed4471803e537a0a6c01f029910ce00f86b68237007c08d4119803e0462201c01f262900c600f80308797007c2a343c187ba4d62167c1f703e60b3c9fe413f83b604fa1dcc1bf19690dce25983a685d7077c1a242e98e8611ca15cc30f08e10a9e031851e853f14541dc42978ac215ea14ac4a72d55075e2a281d682b315140ac42758d76565a106c55d0419099e2a88db084bb078c346425b811e0f02090c56306e5015e0908056849b0f642014207863a599a102c5f5079507a60e88a2083af196caf241a78e86567a0d0c2c327a5001e2ab8006831718543ec41598cb609d20aac4592cc1037e067960080d701ac46580df132a01ae035829702a9044e0fb81f30f9e26ac083810d05620b3c47d40df80d607d40aa8413132202ec2f5824681930b64142406b80d6037c4b6406b81be25c403581f703ea0554a0280c881bf01ac0fb81f502aa501429a80df0192249206fc1f703ea0554a02806b061214d44b080c98826130a035c15901be01ac4a28413117901ae06f806b03ee07d40aa940512c207dc0fa8155280a104c460406b81be062c28581a708da0cd40fb81f300d646ac17380c90bde09344b893fb0fea06bc0858291235a0b5c47f40c983ee07cc03591ab034e0ba4173846d0446037c0c5850b066a03240d0825502261f0c3e081af053e1c6a0d0c155034217ac4b441a183e611b40d380cb22520554365802b03ea091c8dd85570bba217c43493330f56309412f91b5078246c2064c1f703e601ac8d5825b04ba069c17482e708da088411180df0a160cd43a793fb03421fd43f780c501921e54426864d03ae46ec0f991290aae037c0c581a702aa1b2c0f4886311420ae445541d783e644a40aa81e90bd6090c809803f1156555a0d0d3fb021f4e1c12a406b834e11b4110822301be062c28581550d960cd40fb81e90496092410381a1228e15dc3a793fb0fde01ac153815105d617ac450884d2426192c2ab886280d74fec3fa81f7228e11b4102818b0a16055419a81e9035e042c0878295241a01ac2f58243205a086c01f92111ee6531c3d088ab0ea901ae0fb91472426155c7b9806b0826113a0d0c46d0492092c285833505ce044c2a1418b83c6075c48841138e9e1d2c4b840df82b225040d3846d03ee07d40aa940512ba0884490818b02a222b4236833503d225b446c81ab137e066406287f500e61e543bf81af030a037c0858113021e00dc46f418b82aa07d404e82470bd626420acc15912da24844c881f703e61f3c4d5850f03aa07d40aa940512ba054423685eb048e027446c80c503161fd4b4e833d0e920aec65789c283170554236833503ee07cc3ca81af0316041c133415983ee07d40aa94050342053c1538433121a22d40ac840f123a3b6c48c4433829e07dc0fa8155280a05440a988c112b2103c76d8950854f07dc0fa8155280a25340a88914834311b415380c5118a11b415380c5116a11b40d382a727f61fd43ca8249018e032406281a1057211b406288ca857307cc89481f72356055436581e903ea17ac12391bb013a16c42ab8185113e1774071804326be1d72153c155054e17ac4ca841311950a9e33f850b03ee07cc3e7815508da0cd40fa8247013a0a9c26f946d0e0e0ae41598f050c4a041c15d862b0ece1fbc43a93fb12d610cc4ba42a789320a9c28581f703e61f3c236833503ae062c3b38793020e1fc415893fb05a625ac08688ee89331e443f7849927f62442133c2b909be51b20d3c1a704ce25b4490846d11b226fc9d393870331099e0d382670aef2314209897084cf099c153c8b508262492133c15508da) (ReplayFast.packedGroup 6 0xaec06a825f0f521dcc081813b0256552c21d413b8e461cc409d410380da03f406e80c305761c8c398844908c2040c095813ba7c21ec434e410384be1ea43b9855d0072357caa58c9906e234e206ac513014a05d423584ff0d960374061806d01fa00e428a8e7b0ba6156c0fe87a90f4e1dcc438862d0cca19c425980d50256120caa58e4e814b03f46d980a5018639ec2ad813b02ea11ac06c810307d2338a09dc8991a460154313410381fa36cc0528039018639ec2ad81fd0f4a4d7c3d4877b02ea11ac2898e7502061f6472a85af273a38d40c883270a05040e671883f07dd029606e80c301fa01b40ba846b06c60f8c1eb8793014a040c26540a582ea11ac1b182bb0a2a04ac09984b1073a0292081c0fd0072156c0fe87a90ee653c46af954b134a33440988e7e81bb03f40ba846b01ba040c6d98e6106c60f8c1eb813a82071cc403682bb0e46030c3aa40dd8e6201b415d872301861a7c0e381b9029603f40ba846b0a2a144c68f85011dd605c42ad84751a9653c400693408187040c07e817508d60374aa9842507c60f5c061813b9dca3aa40988cf8818706e40e3806d0576050c07e870f27c2035451f866501861c4206ec0fd1b66040c07e806d0576398469a870f02660372081c48f01fa01b415d81c70372052c0ba846b28e614540e087310a26347c64b85031b66040c192817a8207396c2208d3481fb346c07e8d9300da0aec0e381b902961b942208d8c81fb31fc03682bb02ea11ac0e381b90a2e346c09981430ffa1e4c1b18ad91b0233343c08d8680db05d423585170276040c395806d18fe33341e08d7b0f321e4c56c80d51b02361c07e8846878301b42c98d1a80db36cc03640ff81b2226a036c103027601b451f87991a6901b63958103027620a43eb80fd19c6145c289817508d60f0472a807f069a00e40f580d90872035424186991c9e4f8402a812b0f5e01b407f87588873154421c47d78fae338c68787990f26035467494c728c247623ebc7d71cea1e643c980d50fb63a5a3ebc0390a2a50643d487850ef620e40b880ab0022041409584b30cca1a643eb4839a8321e8c3e688390f3203540618c3a907305d42358513150220e241fd589273e379a41cd4190f4a4d7c2ab8ec32856379c2d795891ca920a6395881982ea11ac639881919262b6464e80fd026232ea07ec17501fa11aa40ccc7908c2112c660947319451ff66bd859388963634a3985928e571f640ba846b06c61cac72a8db31b0d1f660ba846b0a26145c532472b82ea11ac1b187d901aa030c40c8c7f1af600ec395854f0ff21fec3fe93330f9a37e461282371ad920666638551018605d42358517192610e4a6387a30f9a30ec2cb8e75082610441f48c1c8873324c6bd843911311f6610d813a8e57153c21c936a82071cac3ec8e611952364c01c817508d6144c28b881919f203644148ea902060f5c1e78ee500ee562c053482981b205d4235851702623b941f1842514923bac1fc855b1a46372240cc7d91cc205d41b1846a8fb336cc6c9477f8f461f34ac2460f8c1e0992395c13b05b2145416b8d1e89973aec68a81311e1510ee6978e7b0aba357a0e5d6430922127c561413b8372071c6958143191235cc0e585150382132c5aa8e230e5610eca3980dd1586388409d8c5e899706e40e38d2b028632246b981cb03821f6421d8e2310323874265870f0efd132e06a84cb18cd20660ba846b073a1e4c1b180d51c3e336c3edc0d928911f660e581c7037207043ec8e1d0fb61d6c3d194c701aa0e7471186e508823882372c7230a2a1cc4a3986e48fb700e43b1954b1b591f662258e2128e61dfe2308e2e81bb035406e877f298d1f5e06a80c328c51cae0e581c70e4614540dc81c10e621a7c3954475827211d23d8c7230a2a1cc43d8869e8fa316841e547b18b4e12c2265d4730996112c65144cb8a9e01140dc81c70286030c2c785150872132c3d884b30cca4f1c42d877300e204cc2258e208f63112c76047af8a2e144c0ba846b078222fc72a47998a2a1a641ce84ae8f27145428b8dc5072e14bc60d47918b4e347a3bfc75f0ec5132e06a848f0872030c0e38515037228fc0a2803727fe132a3b1c0391bd51d5634f81c70a2a06e40a58d1e8e574f04711471b851e01621cac57f07291c664bc87a088eb072c0e381b9038211d22ebc2e10bad04ee28a8517027511a623488568dff03642c844838a2a145c1cd813a8443088459244759c4632a40998d4a887704d409b8c8882eb1bfc28a8175088e10ec23a87191a960e74241471982ea111c51f447582ea110c2238d3482eb1bfca3981751cb611746a241758dfe51cc6a286ff0ad205d438d947308ea36ec651871919e60f6c0248ea306d60fe41cb8e828e33144c0bf80d913f213844fb46ff8e461cac26f87550e321bfa3aac1750a26095c3aa84e109ce2cfa3aac51304ae2cec2768b368e371c6c27485130a2e2cbc2778c388e37144c28b8b3109c22cba38cc5eb08e91c4602194628e1f071c0dc868f02864f82372c69f1a3d029639185150e62029434e8d1f27c233e20bac32508ea137c0dc81c102e91b8e2768a6e8c9f30742088c2a88eb1b8c23a84df0372070432746e38a261b8c3728c268dfb124424f8acc8dcb139c61746e389da138461444758a2611d4358c4ef09c22c9a21cc05300aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59224b2d07502fa44524b1c4fb03350bde17b8961aad209e24afc3270279257632b84708b8714e4298853f0b85256e954911708c24bba4acc4ef09da2c92327c64f149d25564aa8c8692af1b545a78c8692ab2d3ca8c4953990e0fba4a8c5510005253e58e8b1e929b10d4141494983ea03dca9a822d0061251e0db8192928b104c2088bbe92872ccc4fd840f1679250624c840a927f229429a465b8566196c31e47978a7e1e5a49ed28321c2117c93e493b84d20bfa49cc1b3032503f62a580fc926706d49c7411585820452492c1db12651b062ab8ec28cc31d244c341578c2e055a285c6610a15187e3608924898f01249e7446d8e8e11b217dc61f05f510de26383d70a620f4c0148533086d24d608780308373080c0dc459180761642478c34d11e10916199824483df07bcb6349338926538a238d5bd08e11c462ba8710925b347c007491984da0a0a180c16506012346a9a822f2b5122ee30b8918856323440f982b090e3111c45d92a48a6b56f429a446f88de21c2495caf5057a2ea2494cb8d158a0af45e84851864e2142180c06b06020c0a493c0f30285249613882fe903709bc17e4301845e206c180491f923e3e6246cc53f0b9623640a5492388061222179c2f3175922e69f888b92816116a490c40308ee019248fd28522ce0e7c936491d89da13bc596491b838a1232413c8270295246630a80f8922f07541a249158e521c12415c7bd1c491c2e08681dd23a60404385882a92273d1c488cdb31f21243e230844d24bd0cfe3a4833e8aef1c9c2bb490d86ba0e8a06ec03f01b9242ea1681fc837300240dc48bf899e22fa484cf91244204cc86d490782d6135a480d0e124fa111c93b48ff8376026c08d48fd851210d41a342fb85f603cc13c48fb8aca18f2065c0cb2a3d04fe085813e91f309a4b4246b18d62309c2748b2891ef0e8c26795dc8b8340e42e0902a8cbb19742c648ed879622d632e88b4844b140c11248e789c22cea384c5750e1238da472c52f0a7618f2470c3db1c4d237e2dd808707f255dc6b248ddaaea3dc246dc05500a646ca3e7c7cf072239b246cc57d0cc5235e1048a8c91ab23545648a99057e2ac20e3c3c1038e0a2246ad56b057a0b0c5c8464b9d0a192c54d8ab28c97192c5ee48d3826e04e479548d1914a0ad2467c8a5288122be16b8286915322bc45441239d22048c77e48cd8ab21574afe91a291971584375843891930afc5a447578eae13c42718b388d3f1cbc390869e918f1984261433b8d821b1419d45778b9e15da462c7271189151e2a3869a918b173c45243058d8e0c121f4c3e927a9230e1df8408918341dc338907a917f01841c948bda99610c234ec2d103521a7245dc45d08b522e622d846127e1209e413865d079522d61c0858c90e32e0c4388bee8dc7138437148b383ba275a458c6c5079521d643a8f3f026e3f42457d3bf1e1a04dc78e48ad8896118483940f181e24f52455cfeb1ff611247f848a9a77e3c4a453d03b0cde40fa325c64b05822dfa452c65f0cb60f2a451c647153d17262e4814a914306a4143489f8e8a1d1c6074697a29e455422e908c8d0f1a1c34b814a90e30b0455c486390e204e4431489b83ca064a2c9c5932455225e2c6843288ff0e8c23f83a8911f21d49284885a16e04cc8f1413d90a21c9c09e4875827204cc88c48719e5e04dc7cb486382664382430cf7d2c3e489242fcf6b026642f22c9c5932511216e08f850090a318dc426c7510e01212e0de8847836a065a420c7270e3a1a7241fc18f031a050a41cd161103255ca414c1e5264d206e13b83ca903345841fc915e8ffb153c64f47db881228ea3ecc0530aea4dd23ebd3e508e51ec63d8900d0a96402a3d8c5510aae420a3d7c3c501351e7e50c8a45057e28aa3ccc4030919025e04b81428f2705ac26c47878af613523c0c91303f11dde5d58aa30f0d1d665f282bd173900b601682b70afa16a23aac5570ab6449a39ed4e9190d1ce601f8f0109891cc65e882bf17191cae2018486898b00fc26247238b5e1a52387c5af2695134e98584a50eed0bd617a82f7048d0ee626983b88dff1b742ed46e58af6136a34cc16b0786026a0b4c16902ca00c2325c2bd05862e62316c1b52895189e97c96068b8742b42e183ee8c370e5c1ab413b89e604ea30cc1bd27164c242fa840a8ba710344f145bd80761bfa2c9d0e71f3a49c4641875b0f46099c8b545798a9a4c5a293d4350869145e32a84ab0d3d116e28b85272226116c87745278886111487c4517ac564482179c6ab061a0bca261c2cd09850f3e1e883cf0b92136228ac5150a2e04e409a908c8a2f3d1409b8f268a2b58fc7a74513ad1e18f2036c55703f501860368060899f01b4325435580da0d52265c06d1669120e03685bc88eb01b4267436d80da0db2235c06d179510ee036881a887301b4b4f442580da577a1f4c06d0c310f0603696b486e301b497f436380da5af20e6c06d1c55071e036861a838301b4a6040f180da03c20dcc06d27b905d6036933c829701b439c414380da073209dc73d2b3900160088005014d040e29183b481fb17f49b240ddaa4e2baa06ac17d0145030e2bc879e814b35941fc8527101101b603680fd103201b40ba846b014a0d8c64940a59b6603f2036c0dd018601b415d80a501aa54fc63340d581ba030c03680fd0072) (ReplayFast.packedGroup 6 0x2fa642580bc97cf1abc5f2c4990811016e202840700b6576a58ccb1915dd0c0e1668289060609e25f0c44108b249ea5eec4e91851292e88a92eb089a4b52371c6e314952f3e08787972a662c9e4d0864e841b2c9c106917d0a9a45e25e5cd9502fe345a5e1c6af081528ce0b58ac2918700c435788c2945f28bc5194bc1aa8a07ea5dfc6330c690ff61fe83ec977b0004b6984168927124c4ef4bb3a7da53b434081c3024e1a625d8c49d0942174a5d5cc870e6928be5178a3080bb017406848478dce1bbc21c4619881618644234b878812193a569d4a9170e0bba539c413081e2f02535c17f03064392525ca7309ce29aa385ca4b08262cac611870b15a5292e4ed8a4b0e1627ca45ac8b5104d2ea601d80451e4d2e265c48f5091373b4444d8506973b0b5c6f04b99815e02d40184b498dce1bbc3198b48971346046b49198832706f40da819296ff2f4c60b830f164128be2068413145d2c6627884eb1631262eb368b09131657fa59fcb091792104c2118a36967310445f045d38ba62b6c2088af09667108c3abd51114591d2e20987568e8356943a0874b18b92b8e59f814a8d5f0334357497b80b6102a017c721005d17ce390858c88ff1c7c2f9422185b22ccc11c8241048611fc59c954f0bca159431e93b52a9209f43a9889700d608844328ae30f6f59d43db8db312f52d569808bfa95c7301c571880a96732ccc23f86f70bd6225c31282430576180c16682d7101636ac5bf447f88fe2ce23ebc17d213908860cd8993280636cc4ba822088ff2ccc2b28b550436553caa4827d05ae1d4c25983a30486012c120806b047211fc3eb8383037e072400980f91b6600c49eb886501352d565aa8b3896ff2f3c5fe8b890c8e55f25aac21b1666090403583a30c660b5c31a8381096519761c3865c969306e431a4b4795b212225a2c0ef09192cfe0dc85f8967b026c20142a586160a9259dc2890c4e0d1a59cc2d7096d2cce12082390486085c10d82cd16652cde06c8d22966b036463d4b338512189cb2788ab131e42a40298b2710452cc62f3842908f218d424c858c965f291c6098413182d2cb61208288912f086c1d4470380d6179c3818729112d2c9e106855b0aa24ada589cab116262f54ae88b7c964b0dec1d148b58e5222d2591c0d91ffd2c0e8b38db324c5187638f8b0285ff3d4406c900885fb4be4b0382ff05fa1874a294b1d87460dec327434195a22ca454c8340963329ac61c841118a12c465e492f904ae2c2e59f84e7166d2c1606c904496071c9c39788268f6f461c8a091850f6e452a57ad33500b10c5e3d387eb062d2bbe4a189f908222cc2571d3b715b31c9c3978733104d189e313953495ab459c847817f1ffd1f5e1c0824100d61794324947b038d1afe2098491093e277a112c7d7044a1afc0a54acd81320be41194ac984d223e439382fe95332f64b358b2892771b1449d47f9831e063426545d98ff21762359ca990d651126b459409221e112487a4ac38af61372398c731182122ae45588ad915a414482d48bf837a072445f4abf960a0afc5914ab78ce619d48424ab3923a2f0c6174aaf8b6216bc8f54aa595322a7a551d5350d8e581a550c4330e012a7e19286b295372294a1c4a99816a02bc54ac11927b52a4e2778422951b176c9be806c950302dc058811894fb11e423a4a7b86fa0e1c2584a7988122684067839294ef2f5c56582bd172524ae4958bf094db2d3c27f4a49824e2922532c1e1004d29862d8841e949b3ce42308fd29493033cb014a3fa99a2f42510ca79160629f41608b1893f72d3cb5947f9a6c21fe247fc1c311fd0f36a3f92f90799273e5ec962f18592736393858c93974634225909e934f123c4d349c9a83a127c24e8ad48607595417f826f060600c40dd81bd00c914d605a80af0a69271e117960a938b005c1c949c3838623d24e0cafd16a20c245ab49bfa44236cc8a649bd8aaa16f246bcbc90412128c4bc42098412235c55f8309155d25e65a2897881430b2c05081fc937715a4aa449b9870601924dbd1571b6648d24dad1531b6648c24d8c5fd0a3926be0e683ca935b122468f46638296133c33149ab914a0aca4d4c5c70b9605d2293c5272a69269e1d4880a934b22e413c48a7914e410a4d1cf890dae3e32268c5c907a21344200814293431264202499fa01a05f484f499dac4e0d144cdd52118b1239e12b84ed11cd25e64bc8bb3061a2fda4ccc6cb285526565de8bdb061630ca4c9d4031b66498c86d844724bd26465ec8bbb061630ba4c7d64d2c9526362a885751499262e5e48b09082627b2493c927131629cc2088c40931710342098a60930f261c24984951579261e5f484a1156d06b65c18beb17ce06b45d749858ab64bda4c1c43508b526064028a5892fb17f48bc497ba42a4a7494c87b723e91bf637e8c21092a2b424bac97520aa06047f54979968a2c624bac18302fa43ca260c153098125ce1be83bd079524e60dd8938906f174c209883692e315ec26c469b8e661c9434d48c58e5e2312493ca7718b6103c62248b981de249a45ac8b5086521c685683ea88b722e422d845f10e10cb674e853f065925be9f283c08b9317142e4464f8c9e4e24528840f183d174e4f285d313b91cd62038405036a070c39a496d93b62b4c2098ad092d70ce432b848292d314bcaaf496784d2)) (q (ReplayFast.packedGroup 6 0x43c0a6829f0ace11fc2f585e507b20d7c452858d111a22ba2c6c5a7166111fe08788af0506185c23f85e3079a20f223fc243053e08e40a6874b0ace169c53183fd0c6e4eec10e9331049a25a465381490506005c10a836312760ab42c6819b08fe198c361886113da489ca628a868cc74894926891d179111fe0cd81490cc61b0c23f86b1292e193a23fd0e308fe04dc4ed46c38412127c5e446638c9e5264358822524f9163612693bb0e3a1b0a14fc14d048608e445786e30eca17ac2f2829f0aca043c31e8ae72a92239430893b50b1a1edc51489b5137e198c46b47b7a9fe1d4c1f683a127020f02331d30d1359163645a89aa853f043c45785650eca17ac3718ae70bca05341ee82392a921edc31e861111ca16343a98d1f0cc60a7a2c6c5eb04864ec454f858c8ecb22bc08787650bc60f34319883d963208723b2c6e30e97553c45745998aa236e42cc471d8a12193a371c5a7029a0ea2361c4ff0a0e25343b6458d87ba2b0c28143fd8b4e1a820a6c2430472043c36188af0aca05341cb839d043a080c00483cd049a0ad42f2835f114a016c1fe863d0ea625ba1fec21d00b6080c00486650d161a14571819b05062a8c17d84d707fa095e12b88e687fb1c7448f892712860c3c9f980d9145d0ad6aa78ca70d161a142414225961217e42098bc8829b043c36188af029a20f4121823907fa08742d08bbf07361594087863d2a9e184430993b507da0ad43a9858d1226236c3a587650dc635d41dd949d0449163658485f908262c4215ac2b50bf2244c8b39263075a46da1fec10f0d8622bc0a6856504320f341d186f515ce18f415394b309650ad615a8db305fd0ad67d480d920a905362b282430b4e129c34582b5043a0e8c37a891b038a0df44b5858d029a0ff41e0483d84861b0c0cd42b58b4e129c3458685043a0e8c37a891b06fa0ad44b5814d0c2e1922361c10f04862574253828b0d161a1436183e30bca1bdc2b288650b4e06a40668a568d871bdc2b28865107a141c27f8ed10f2e1b0c2419593036e53224aec8af0dee1594446492593ea123246ec39711b9118e33f84628eb32c143ac43cd83e62d2217bc5df0799025604a82f685a30b444ae4115893a0452490c2c31249236606794768cbb17dc32e45438b9a2b32105c6c5138d045e08b820a87e70cc42a142c185820fca0fac0171241048e2998122803f07d400f45778e5e15da465c5c711b11a7637988ca88c7195c34e431d88c60c722e8c06b0ba104fe15e813e91cf239c5854b3d821e2a92599cbb114bd2cc610e8dcb074d2c662af87d0960f2bbc46148ed80fe1e02452c8a511d92c161618b0695df0dfc5e14a1596f6251450a49f58376070c59e494392862bbc20989f495b327b40c181811fcd28de7fa9081089a41b23c0c03f0f0128a62378a1f08261dda4f6d0c9244e05fc81a493d8172012a491c8ff0569246e10c94a2920f010469f897691db23fc28740df81be193a092c71f15b1037e107812501bd163645283cb09321684108837d0b1922fe0f09598916b08641d448af805e0a2a08ec11d110f2294287474b964636cc582471da0be41f4804839f1e3d1c2e10c94348e071684108821c8deb0e8c6e5821c8ddb3fcc83d844d20d5198ea3d84848bf328dc4f68a29061227fa2f6c0d90ec9151ea1b822088ff412406c8f988877248cb3f84888607438493b844d25050aae0da88be805f08842b38241047200bc1b283e30bd60bbc16c828905ae0b345ce880b0c4e24f44c592f914961b8c3a58b10805f0b6401741c7a4da49cc8f788df236d03361be85f7080900be120822105560d7c2f2802f0ea6093411c8567019a0e5c1ce82d70512043c2598ad9042e071c394843b059a0c0c3138b44887714ec310847d0bf1071e56c88ed038e188448d40cd8482090c066822105561794017824d0472159c21d821b05ae0a240cd810f05760e9cafa85830c3e18843c3947b1a3e0d0449e443b8482090c066822105561794017823905ae0a240cd835f0ea60934087856704360e9c21d84351a3e11fc30f92f904de2f9c4938a4b0dc61d2c58c443b95b20e0421d95a9038e07145a3447f886a347c00781c70796133c1c28907275510ee1e5838117650d0659f8b091792104c37142ab8442159c01785ed0b7e1e5cb068753049a090414482ab0c9e2f3c204837b0392198a066c02f04420f8cb3e85bf0ea6093411c824105120334155c3390556120a066c50709fe189c3b6402f8482043c11085670bc6085c10d834108fe00bc3a88547072e1c0a017c241068200bc23f821b042e178c2f5810f044210ec1cb87030e3a193c2058405037a03341e984d9166210d445784b2887709041a0821b0bc617ac11c8243021e08842b382bb05ae193c1d3837b06fa0dbc1e5861f0336347c3858a9912790d0616c86f50442137c2f185eb04720904121856708760e5c247810f05760b3416b82890966189c56c848d037624e49e58b33068110ee10d83a706de088410b85e30bd608e4120810f0ace0aec16682d7051210ecafa947b0c3e347c26f8b330dda13ec0d6825d133a1fd43f68c21184e221c5dd46ed89be1c2c1a0cbd9296254841a0443b8dea178c08782210ace10ec45a81c52a6e2d1a21dc6ed0dea08842f593211a3e006c00781c70876044ca3f850097e3102420385f70725) (q (ReplayFast.packedGroup 6 0x13ec35e96b30555147e39087290bee10046ac851f0ba107060f2810f15b6070454094c295b70c7ca5442ab8556101256bc03f261506260c48ada945b17f48ab41f3a2724564ac09150812f07cc45c82ad012e00c20b4c169279528965128a2c95a31b0ca1b4a2595a20c24512967908262eea568d67913e727cc5944a99824204f24f9c41313e528b654c9679082628b230ec61d09092ae6006806726812a7e2b4886691ff23fc46282b6946b0a9c905475f84ce04cc3af4a178ac2559a3afc75f0001257e06c95b6928f1e8c3e68c3a906b014c2a895430aea531c6af88350f421e8c09a87cb0f9a52ac2cb94d30c8e18049a643ad81b20eb2465c4c50ef61ea4a7b477facbe1d8a3a5c0d900011cd62a8877f298d1c162a895948d6b03649cf955b2d811a4606c87d88bb315542ec468d87b64cea33bc54b0b2e51449b246038ac21a3c4d7897e8a9316c454f4535846e173a177c06b0d1a24e20a6c53500ae05344af80df065601aca368603016a02bc26182ef0dea12dc40590d12462117492642ef8656180c05a806b015e0534a3684c305de015c4af864a8a6b13f402b814d12be037c24d84b7163a12ca24dc3a916a912262f5843d8d862d5206fc0df06471b0c58840df81be0c8c2b48b088647037c2b4832b00d652d40cd81932662091c00c8cdd06460caca5a864e864715a420484992bce185c191443193c62ae454794af15e1037e195870101be5a1c12381930e0e33745c340df86565a1c9ad87011612513c298936901be0e5c18bc4050c9d037e06f832b16164d6c02b806b15ae0c5c68f868d0912581c144431786562c2c02b8ad72d0e4d6c584853126d215243839349289e02bc05a84df0e0201ac3658171062e1a3498f864e862f01ac218864f29621d2c01880e1062e445c84c911922063ce42fe85af089d0c5e14582bb062e465c2269186862f0c5c9a084231242308218bc1fb062e0c0a06fc32b2d0e4d6c584853126d2513c38080df080a10241cb943a80af0cac02b815d84360a2a090c06b0ea2167c2d18aa081bf5a1c327405782ba1584195806b0e0a16842d3814d0c66091c1e5821b043208c4856843d09fa1bc424d80570242012c06f8030824315840908b268937091c1178947079e232a21ec60302bb086c0ae43cf8c9e0dec39a415d86560574141425d8eae2f620aec21909360534195825d122a51b405780bb0ac201ac38285a10866169c0b88617079608dc10d946f0b9e14d413c9535186e03840ae83cf161258442598d1f19661a44a01855726823f0c099843c8a1b00c4107827889370cac05780b500d6046410d93da84bb02bc05a832b00d6063c12e81192d29097611b946f0432086c27d84df01761c142d386250b1e126c31f85352972143412e86b50cee2b4423784a1174d19de20986768d6b4e543bb8ba68cef287c24e8ba68a1b19dc3238a171706104c5c2449b89364e842868677946a2fcc2098bee8a1b548458c867716ae2fac5d78bed10f20cd42f7850d0d6a213a24dc25d29722c6456884a109352ce612e834496331d94624470596321d440a6832b0ac201ac2cf84330e0a13f45aa4b1986562c64301856117ea039c0358947135d2c6605d8b54829b17ac195814d16a92c462f594368c3318649bc4b0b8e3e314a4a3c1bf128d26be37886e9078226ba584c0bb016a4cc2582c7490cf12bee40595f69217155c48549c586ca0d9c29789c495df03c40a14acd807e2bec1004007800e1b0255ad51b28d63b0a43dc87b0cea19cc8d04885910a3d9a54fc5fd0bb12a7619d846289370b0cabe4075893601d2543cc0f08462f4a536c2230815295e2d8822a946332e476f47998ab62f0232ac6550f31144e2b08512887b491c9199249087a493248ac721122928be01c94ee92f7372c4bd821493ef06f407c49f59eee32047e2496593ea53544b249f5a1c2411c0bf927c93b70f9c1f28706939b3d4c09a909c8b07160c9c047d98bfa1f624e3c135213d11ee25995f3096d03c623d80f0911b1c0444649bf8462091a4d6c32314d91c0639087290e0126268c985fd23292616866923f089a48ea305c60b101d25ae60c8bd7057e2e4a466c8cd257125761ce96a4929b07cc0318030928b56b49c88498927748cc1a990d2925b049424649258e4a51f248fd3d1000124760be9104922714ec29985a9131124062a6919f0aa646822a6c5510a9a152c8d145d78b62175a473c1fd2c72261246dc143117202523b2c25d0ec922ce12e88b303b228c207cc1c301f21aba459c25d0eca2ae2457ca2d0846293a451c6451145223638089cd1541219606c8bbc907b28bc5f1841316711ede16087f28ecb0784459474b80462bba38eca9d15691bbe223922e8dc718a449346c384820532331c4ad0c7918d60dc82148be70e5c20345e3928a2f1a2c6c71f0be5139e27389f6887754d410895a88683203c46784b2853f2234145414d848608e4087814d057608840178567053e17ac1f183d906be0b6416b88e50c7a552430893b50f0e163421d8340890f121c87243418336347c1a089008b1b043c1cb89250965121e84790b51e5e3fa42a885e0853f0534017821b021e0a7c16c82d72a9e1b9c37786330c6a0e9c1c0892d099d11fe4fa8486853f0534017821b042e043c349954f05ae18cc31a864f0cba12ca0a6c2430472) (ReplayFast.packedGroup 6 0xbdc10d80d900de1dd43ad885d0f460cb477c94191b350cb600480530aea56dc61d8da085ef004c0e287331afa0e641ce85a70916003ca7f8d1e8557004c004833705560e6465885750d8632dc2a585fd0b2e19dc42c8c8526be321c72e8c9a855731bc19b82ab190e08e40048c951936029465b42ab992a32140e487370816004c00488df19360aac1ce8cb105ee560465b42f78026159c1ec8d131cc50aae0e28733001e122c1d3821b0b4e541468f415b8012014c68585ed1b4103ee00485750a9630ec42e88590f564d7c0fd8e5d1b05032602986b4802b0f5c19640138192005465882ab0482004c2a782ab046a056c02083391b4215246b5401582b6004c064955105560bdc004805300760d240f6823504822a846d08d6b2bc201f476583fb120e200c00a80fb1a2d0bde17b80088557004c06482ab0ab208841218d711c52336419cc04703fe1ea440083388ab30aec0648d7c8673153c4bb42ab81920aac65880130012056c17bc3ad1b350aae009815b013a0cdc1238c870a9e03fc7658db3100635d468b8d830efa01fc36f40ff98f6322c63a8c9b02fa2b32064c0c900120aac63d8053043635c40ad801306722cd4af0879f0d863682064c0ff0b4e0aac63d821b1ae20bdc6ba801301920cdc3478637001e04e45538ab106162b2a064cda71bda032207fc009055631ec029821b02b6004c09594ff0d1e369c2ac80fe958b038c0824aa1875a002217bc2ab0436004c0048d1718f635c4029813304820bdc6d041b98dd21bc40dc4a7d88ee55b248bc74d122d29e687e817f20c5060e357840680cf019c8738ff90306447a539c053006e19bc9e88578825f473c8dd412d825e04b49914a6fa4ce0f949434a3d8b5e01fc9ce946b0dbd26f69af87cd26f5019e033818102fa41fa033d04d02fe4a1a00ac09f00ce00524bcd28525ea1b6497945e394e6178a487c1010411237648792688eab2f244bc85f903c238520aac75502aa117c22392d886970754abd40c38696030a45fc3d712ad13a64ff84e914dd22ce0a793ca84ab17bc12a476b80aa1daa21bc07d13790cb621b93310032006c19645d78aae175a3e8c0930d5e0f420fac02b03e900960108024824714fc091467f8c6e28f2275c67f0fa105a60358168859f155c275411d859e047240dc56311b9009e27680268ecb0aec0a6416582ca206a079c76511650256079809489a3078c45f4117822e53921f9c72f09a10b9e17383f2933b126453c4923a4a6267234cd5bd1245151653e83e883eb008434c4025804a07d2091c54502452a660358aa0897f1aa427184be8d8f2bd452c416d82da1b1cb054a819ffa36cc81b4a3d85b20c9c54c47d18cae130a2cdc2cd19d9077631f86450c8e052c2cd8008804f077424f80268b4b16943e841d183a2074c0ea89d6946f28dc51e8525088e41ca51ec44508be3fc24f6c4451e6d20c68c488312142111c8c74831888a117c84b474795b227b481e817d21a517de2fe844e8a1f2b144ec8413158d0dbe54082d9019a0dbc1c3c89f18221d3c5ea436f8bee10240da81c3028a2a0415d80cd080a0dbc1c393c1147a1d1c2c385390a5e2a6c59c87f3105e143c4184a9b97a2104c5e94831a8862a6c2098b8c8e8f0aec52289d91482529c3a388310fee2ce45154a9b958e529c60a4a3d947a300c2098c04950317dc202857f0b1608724d6c9ad0e9a1d0c61949ad97b61cfc5ef475582aa292a2c8d3bb14c6173a2a6c54f0b21149685085251b6643e2292c9ad0a4a3d042a6839921fe01541ce911b21b204e48508a810eaa28ba540ca8104863fea540c5250a9a0e6487f8f412142260602a85ec8e1f00e40fe8d230f4210444c0454da14214947a0854d22361c3c3aa89ad21b204e410c8d5f21611c3e7a0854d22361c3c62b83e31ff6448406c8519148115367a0870f0a9a0f6c7fd80d907ae44841ec90a10eaa4fac00190c3030608d4874454d8a4a158c54090ff11ba0fdc4d68f4122122a6c7fd803501b2257c2a64a9bad4a1492540c5251e82158c02a8a8122121dac4338ffa95033d0438783db1ff603641ec912700aa5b043ad87a3283242824d6c21b0a491c3ea9e85248a9b4cfc89345258a4a3d02275c07f28321c3c2d78acd09d650aa292d1250a9a449c29282bb12bf0904145476b80fe00d406c81030ed5149629290d88a9b44942a68ffb2142211ea6387358f461f34426454d8a9a211c8924525842e1494850454d8a9a315c8938237218642842d8844e8a9b449439a90ff072e446c12190a10a9a531c29287a30f9a5b0c10b90d88e6b449439a90a08b234dac005859090db158c9a3484d8aa217f43d68694908f17f43c791268a4b42c4029852512be3fea292d0b10aea14948938cab187514966eb878f21f1148690b92b726aa43d228fd2f5210a05fc892446b90da4662081d333100a01541fc810306ed0c7e201892c85ef15541fd42ab9b66004a13bce19046508f629285211c95065e1088a9a828f1594423411983ca065c16e814703ca043c18f94c327de02d408c41c1a6ce01fca8e4197838212ac0b081e5021e0c7ca6193ef032e26b405a8435023211ac13b82f7107613fc35e946f047a2134349862c84ef043c0f2831f27de530c05a811908d612ac0b08197038226b421a84ad0d5e09dc28f82ab099a13fa155c1610ea2)))) (q (q (ReplayFast.packedGroup 6 0x3d12181c06f17c20c0a3becfb71f963f2479b8f1b147a3e523bac10f05ae2a923b7c21b074d1d667ec919d0e0a4b02369c1e5021e4fbc36945478d8617ac2a346b983ca1ae23aac32729662b2418e88f88e6f00c421587928993172c1aa434b8e9213241a5473394f24afa386c557284e07f20aac70d02aa443429241ff83fe239a391c7231e1d1cb62f596828e4b005c5f8472382fe3d4238ed3af0a4a27b479d470d82aa292c2928445221516b62d6870c8dbf402c3eb91688d3b189438340098012269204bc009012d051e00481468d3700244d746038012180a30ec0090c3903c600480f08d0f002446d42b580120ad233bc00915c5151600485448ccf00243fc4657801220fa1f9c00907e50fa600483e88c8700244d445ed801222e22e4c0090b91165e004896e8ab30024413454f801223da2a4c0090d39134e0048686899f0024414406180120182265c009099d0d560048354890f002426544838012120a23ac00908e90db6004836c8873002421c4425801210921e0c00907810dc60048370839b00240e64175801205d20a5c0090295050e004814288ab0024577444f874e219a1ecc05507f50da635e8850866f534ca708660865b18cc31d83ca85ef289403742ab85b20c6407d418b801211dc0c541c592e62f920dfc45508ae1492037c1bf21ca086403740ff8ac64bea037c1bf21ca03fc86d81c500de439c8478557214a3cbc155836921ba08dc85a85b105cf1c3c22742aba14a06fc87280ff21b63cbc847803900de439c2ab90df05560e6486e880d1ac90aae0df90e501fe436cb5281c59fd23cbc847806f21ce50643d4877b00de439c84793710016155c41141bfa11e3cbca63806f21ce3cbc84788471fd2071487185fd0aae03fc86d87a50f464d7c3e691d91876205486e8523214a17540df86d7072e2a7c29241c59e5e423c03790e7038a211c7f441c580de439c2fe81c51e5e423c01c80ff21b60124aa9852503fe10643d190dd0f9a14743378d0521c1071684780ff21b601bc87383d707ca437c3918fe8837f438403790e7042e43242fe96c2836f1554a86825e82f7158c998406f80de08e4121848680df01bc07f90da80df1b0c7978219214a014c62b8fe9211e00e406c806f0ede1de456b82392169056e588824c81ff36cc84740fb80d6195c3b48c432bae084431c86311161004e1618ba6801f21ec52d915280130024101817b043a0714007801301f606dc0df80ff1992056c6d0950b1796065459a89f082b703fc6648c7b1d0205ec6cd854b18f6002459a87d881ff004c07d8a9e801f003c0e2801301f615a40bd833710ce32c4ab78c6f0aa207f43d4877b02b63214643823501fd056e63a807d0dbe0a04645400f838a09f4009856901f6219c40f82e7298e1e8c3e687a90ee60024029815b07c60aac01b8b9d001d0aae17b8cc282b7004c2b480fb10ce207c17394c70f521dec01c815b198635341968d3b05560c4c6ad82411a590cb6a6387a30f9a004c1ec82f7909a356a0adc0130ad203ec433881f05ce531c3d4877b0aa200e419b815b1c1e335c0bf951b159a37746438e0882b7531c3d187cd001215d407d8013103e15a4433815b05ee0f6461d8d0a85ef004c2b480fb10ce33ec1b5801b0e5a06fc26d8add088e33ba0adc0e30aa2004c07d856906d6006c40f88670012014c39681bf11e2056c75584db15ba111c74f415ba98e1e8c3e6801307b221340ad42e7807200240bd81ed066e354c7098d0301c607e43d087a90f0a1dec1738eed02fe546c08286431be6321c75842e782f6004c1f183d71df204c475842ab8556330a0eec07305cd07262ba894703fd07160e280fb173907160bd80fb038a06dc00781450d36202a0bdc17b002607740e4832d05ee31bc65b84d307ae04c464d44d3802603eca9e42f789a605ec66181dd05ee155c00480532a86086c66c44d383ba0bdc2ab8b3700110bde196817b05ee342a196c1c901f6542c00942f783ba072400980d905ee0f8c1eb8d5b11963ada17bc0fb1471072600980fb2a7a05ec0ee92fd021e004c2b180fb066e1cdc0e48a3b0436102c2048667077a15fc64383d9035207e414387a90f4a54dc3b9877b26be0cb417b93af18e90bde17b939f0d8233ec36b8d10865b3c1c766844d1ab50bde0048cd31a42377c167c0d92a450aae6a682cf1a7507760e4873703ba102419b8c8702f6004c07d8009036e06fca9e8cc9166a31ec6b58d1725fa0f5c0299565032a2f2c45b84d283bb03ec51d417b8026158c43380fb85ee086c00982ab03ba00240db81bf1b3615d41968da10bfa30ec11f823710b203ec6ba8d6b26be096c2d896bf02f6369a1a4c7590e3a2b7a0eec1b7002607740e2839d028a003c399839909161e420eec32d001255bc0fc87a30f9a07742ba85510b2e0d242fe8cb686930cb400481dd0aea55bc0fc87a30f9a15442cb87a90ee6004c029870f0bfa3a4c6ad8397006e003a0eecd7d065a0aac16c82bb047e0d2400980090e5a0cdc39b81c90e4a3be46a98cb11c820ce409a800f072e102c747864f124e297c0ee80bb0ea90d26009872d0e4a3914492432d85561e3c00942ab8d860cb415580091a160d246818575187621743d594c719910d2619682ab002600241ce800f0436336409c8cc90673155c6af432d8556002402980350d86) (ReplayFast.packedGroup 6 0xf863148690852b04d401841bd92da52c41618757139d06565aa85a716aa0654350931b003a2d0c419821d0b1606a42d581492a5a4bf45688a6312da193c28a88a9052a07e437e87a502b64d7c43a930f11723f3a0cacb55055208740ca864d037a14bc1b0864f081610144bd809309d506f6420864d16aa129c25682a92662005c143887b086a1d44332896d2a7222c42838ab3020220c438e90fb073e44720cacb552c420aa40128ad1263600640ca89450c9d065631b84ad06aa25b4327840b080a06f40da83e1032a22c45598101223e3fd484d88b91e751f4650d8b9508262e5a262c49906de13123e2c15b08ae00c23cbd4e914491e0e1a1940701f11db65a082c315111d261a1940713351d0e244867e8e6f169c1d446ef975a2a9c15e8b768307043c0c14041808235bc7a4803520010fb61f683ef0bd6140a352c61511791a7e347897e827b12dc0ad41218c6e048409e46918e8621dc65e4657918a1a62317d607050518664d084070c2a185c4fb45d3928604041a94537877a268227dc09d287d13a6347839d142e15fc2be964489a706e447244c58812270c4ce445583364fcc45843b19b960e8a1d6d4bf18290e4e26881ab16290b9e1d8880882b7056c7c340eb81d63584317879682b7056c1c9924f05ce5a944da42e7936a0eb4928815b046e479c2d88393249e454c2ab8399043248f417391ae875b090c0adc4c50d8613141c9924f22a640ec10c91af08aa0eb40ad9230898b454c81d88b924a1115681d915301b2014c262924087271154928858f09a60ea43529153108e531c81d87a526be39741c944d388aa494435291530072211ca63903b0f521e94400935f27463974918868d248111569b680d90472454cb1491e6880300d42a5869087a315d461d94511cb90e4e97d924086a720dc2e941f38b4e0c9c4bf416b92760d4c377411b87763282082c047175101160228043271903e63a4874318b902f6021957100e1027e01e8783020a027c2ce408983e6455a012c23f00920aa401280bd2a5a14c49b48089019f101c327408981122fa205ec0250a02009406f84fe804b009405e8191268e14dc024931b0552033c327840503061ca43b680f70511033e02480250236022405e8191046e4be427d818d268e14dc298852f2636137ca9783e107a21f4400a8401019e03e412c816b091e0a2c34f82bb09a608543c4863f296203cc45783670c523854292899109d10d9e6198413185d05ae0e1811f85ae4f6a08dc11b289e17cc327411b804a4d2405e86570322012411b92f9031e4d1c29b931b011e046c0048288817b00949a3853726920124a278dc3017a096c68e816b01120d9c22a811e86cf047c9ea84a903cd0096154802519ce193a012c237047e4be402482a9011e096c42592fb263614c429986190e52381c012843505110096035873708560094286828885530e5ca2783970f8a0d9c40b82a92a163f241c99070902f0e5ca1b87c506ce205c40e883525ca117c8884835872e0aa240ec7c506ce0e5c15492dc8f8b0e5c23b89c48103013c040859c8ce3010c6e3439381b228e21b3c397102e513c1b28367055254fc97e852f002e0e4c23b86711d32462a338c7c50ce23c6c39ac735283119c62fe884720e6531c3d1898d0f9a406428e8671042e40e23e2d06f11723f1a240c83b09020672274d1bd1f3e45b441a928a89cf13a427984e68d3f34741358b008c4708fc2b1934725f65a941ce83990512055407b96070c4210d4a108e6d04f117563e587c71ace52aa178c151034a1f9417845bd87de22c228cc62326c906262ab8acc81ff1f1440640318baa3f9c40e85bd219600c407f90ce806316f4865881d0ac617547f380490756237c869952d12ba219c0a490d10732146486683f90062169c0c4403191b23a242028407021e00c424c81bd03863bf445d869f1a3d237e2de90cb103a158c2ea93471fcd20762ea8fe70b7a432c3c7908d21aa435c2fe85d51fce3cb411b803914c242ca2eacf2d0baa435c45c908c8bab16f486585d521aa036484686c304322c44851824d00a6433c262d6c12ab613122ead08d0aa2175486b85e1047242ca2eac847211916f66d9908c8abb01f42ae85bc876316bc40e881326be10541d884e30ba9065e087852f0a72065a46dc0d914a119ee12883f90cf620222fbc5bb0bed0106020803b008e3c3a465c39b142d22e606c8557040222643d4800b2ab122de37486f102951e6ea3a879a86770cec9dd48b193e62caa448c6c3048d21ee1b184d30c6a08722b9c5731f651b9620581c3091515165ec8b95057e30b21f4c0392c750ee605a804a86db15141f4836d0dca11e41dc4603888a111c292415f82be121a25ac50b023a12d214bc68f052e039c6b0860290a73ea45ff8fa4909f0cac427485187422d52427c27d0259213698d801b2ad904b603586b3029901ce039812c907f01cc991482980e6517a122c0730489209e03994fc904701cc427479b80e61e6a3b3c0730ecd20360398890900701cc42947f98de61bac0a547d98c6618ec24c47d786524f8a09ec2d902791be692b85fd24a91b9e4ac8c1309e62c7a239c56107820f2a075c0eb0df21b9c035847281d703ac4b485be8dcf051c37381748b7f11cc2b096b10b7e0f2a0d8c61d03623b1a2dfc5bf02e91e4e7bf87919b66)) (q (ReplayFast.packedGroup 6 0x11a4022815b028e0d2c68f808f011602342348175005600a400c8147008a158407a880b07421e3c0bd857704ea2b74242434b808a086c0ad8175005600a400c814708d215841a58d1f01ea0e5456e861d078a08c423f43958d7613d21a5c1750032011498d885082eb086c0a388bd0afe01ac1a5856102ea16a41bd8469008a213405988328697051c2b0857f02ea11a410d802b040a08641e58617135601ac45e834b1066192a1a5c14708d202cc325423b8c8e0d2a0bac14700420e540d7846904360114312858f0692056c52f8353107a03cc251823b0c8e2e945cd84111439051e2aa85a708d2051c0ba86890d06167c08781a90b9218c42d38561035e267451d41758d121a0c2cf810f0352172432186310c6e169c10d80450ac2189451d8223098a24a453b817511961a9c18384968b87234c42f457d864a091a0a3c21b008a051a2aac5a708d2143a0a3c147052a056a274cf271e1a3cd40988f3e88d3086c022814887f700e43bf42d389be18f4aa4861309b2095a14bc63d0ea60f0211dcb050f7655ea0eac645069503d6aa481b0808b086c2b08469021e0b4c14b8045022203d4274806b0d1e08ec319804b03a908ee23482970ac21a3c1698045021e0444319823f053d07567449345152a1a7a088c5370b49011611d80f509d20b4c035810f0d1e123c312858f043608640888aa514be20f44a181d5174e0afc02241118d1e123c312858f0027004c52f4045808a36cc082857d274615543fd87cb0b860444b2d83fa8b87422402c90928afb3d548c191350b86427a022c0451f5a473487b865b22f501162be8f5b1e623d247d080450e3258e22bec57d225642448b785c380b2367c641457d808e155c2be8133110a429c875870f14c115f6b1c87a90ee60ce4aa591be8a2324b42594013907a03cc009835284771a3c2b0823b0c7a1d4c2cb423b84760a5c2d080f509d2043c23485610de21c8411b85c284770a5c07a84e900d611a42b087ff07ea0fac30b823b12a905ae0b58030852f285c2be80f505a6144207ac5610d1e5524193806b021e11a407a839d12ba086c14b862f19220fc207ac5610d1e5524193806b021e11a407a887128da0fd405980b9098608dc465c6272bd521c62b0868f2a921854193806b021e11a414b83df0b42121e856824681eb1584347954900ae185407882d300d6043c23489a107de0fac14b84f72d2212a456e81e7004603d42434809808a42423ffc5a110e11a7eaa484b31d8e0c7a234c46916a919f62b0821b053d196e09980bc8a8b2b9c32d44698d1e123c312858f08d252c433e887f0fee0974b4b9253149d11a634781bd0576043c1cd868f0ac2193c2a288090c5a25021fdc13307f5029605281470d863e34234839d07363dfc7c0855511961fec3ff880526be08647ac8d6514b23e0c1fb85df1ec616c476180c30d96181434f446982b611a43c9484d9a4e056a234c14707323e0405280310d863e3410c8f591e8a155c6d887a1100a215c2348467109a3e12465c7e91e89051e052881f0f25029605287930062232c7c4814711c23c4c0bf88df08a6056a0a3c8cb0f260294473868f12ba285c472814707e1239e018815b1196114c7c448cb8f260294aa988ca91bf1584347945909d2006caa48add01be0eec4a740a5814a0e643c940a58f223dfc1ce815b014a3e242298030814b1e447bf8f810d863e341eb95531f063c4c05282191eb1232e789953d07c60f5c7c68f830ecf04c47a2466f8a5a0daa2d1c5a31685159616e85168a8f13e4197c37b0776339a090c4890241088676f87ef03aa0cbc518815105221d9a017c6c305ae00bc110950b18ae159408785470152093416c8b0f0502552440588e512ca1e1c12b919120ea23b4964438d88ee0e322bcc66f0af123165588a31154d22f62b183992d1920de31b968716a91f261bd8757906e0e9a335c5fb0d9a2032239c4730d121f222dfc6c301660fc21d6c3ad148903ae310875680d71b0c075806b0b7e167c47245bfad6218c42df406b848201aa075c5eb01d515c6335857128c522ee1ed84049053042c41442d1816a02bc16848af86f6177a446c32909fa4f8a3e8c54104be53dc87a475788ee36a4a8045458a8a1d5ca5882bf0fa10d2650f877708220d2243dc1510d5620fa431c5572cad1db63b68b1690c3218c430475186be048cb09438f9a3e056a1c6c38d071e14ec6d4470b8afe5ac2362c4a908690c6e18d876904d2570410893050d8a2a72152c6ab054907160e28940835f086c3854117a93e06bc07681168a2f1d4431b851690ef11244c7961b2151212e76f93f9285d20de01283a282bf043c0af411f864a24e408f473d8e7a1b5241ac89716a91b4e11a828a828b07940a286d3016a24e23acc75925e920ce1df83ee903b036405648098a66202232fc65f11f10fa609389b8818707b406141f5803207d2091c659024503e63a680f885a715fc4654047808e0fa2078c1c301e1065e16981968e43165c1e543cf879e2d52286c06b111907de0fb850c87e71c841f9469b8ac21a6a0d9c03b0bb103c60d980f0902f0d5431e4443902e447487a8443221d205eb49845d1811202629f8617119d1d5651691588cbf197c3aa46fd8e9e4fdc42487f716710c7645884f317b907a676f830f28e207a2103c3272bf65764103865f0639) (q (ReplayFast.packedGroup 6 0x3d1c03f8fff004a0f9c1f283db22d6459c0818397073a02b4000410380fe3ffc01283e522ce01bc54f845f22d902b62fe854b22c2457c40c82e704a101fe03f808f864645aa03fc07f1e8e027459180ad22be0e5c04740ad813a01fc0008f470bfa152c59180ac811f00042fe8a4280ff54fc03f83e3020501fe022916d013a3d1c8b5807f07ae2c8c8b3819b15aa1c1c36b89fe80ff01bc7a3809d00fe458c022844d22d901fe8b591610b5e3ffc03f8e4707ee023c41c407f83e23ffc8b0807f006a20444098807028a038c8a3843508ce11dc8af9507000201140ae41f180a60154894861b22bd05168b0834d0eba07b40f89129228e186c21a915f08ce541c10c80008207459c037845d06464572056c03501590006000928906460da2000cf9b07aa00047cd91b900a60da48b48557007207f43d4877302060f6c012927f006e01ba081d1690aae00047cd803903fa1e949af927526ce1e8499991b91a461044612823723e100067cd83d5046e45a42ab8f9b007207f43d2935f0f521dcc3d083d506d247c49998f9b042e48a40a29275010e30949b3810308220c149378001072e04e493f4145842e48a47cd83db04b600940a2927f027225b21ead1691172412a1b4c36924c90eb609a806e86d336cc8b4430587ee0fe41c8926e844317640ccc5230ff9065e5db848906d104ee355813a81cf069c2cd8221075a069c1c382bb01ce065c51181991262291a0ccca4316aa22344f881990fea2114236419796aa104c5db819705d25a7460b8309111a2c820cbc4130fea21140cb8931182d065e20981e3112a11b426f87d71641039ea598b55032e043c1c38a41176a303c5ad85ef060a1fbc3de888104063c1410e863f0e3e1c9c39780e708e6209c60983270ba10c16520819905d22c7c4468c128443143c16183ac834f1e7c1ea83eb0e6105b61ea896b07da2afc279896b07aa58b41ea83ed157e1e7c21c80c5034e0c1476f87ef0f7a10449d3821f110605b44258b8b057e30320d3cedf0fe221ac11081a7172110e64648b5c87db1dd446a43eb882658b2046c327023e4f8c427808c87ab2f4c3cf84130e61097e12f81f90a8200fc82b432d9f324a14939926d0cf647ba191c323049b1b0c126810f0ace00bca1b834b147617944af86170c5612644d0836f065a29ea153c2a7282d0e3e259838e87430af4a72438d805e08721a5c241005e0a0a1a4c55b10c50cfe16e8261029212ac19f862d2d46005ca9e83d717e228ea19fc4ab147618b419f832d08160f5c154433f8c9a207ca2c83d70e490cb63168408860b2eb45dc82bf16ed0ae646e806e85670acc7d78f3108b23e9a0dfc95b037e23ca159c1bf14990a968e4803084eb25b408088b08477179caf141f3981e127c54341d5889a4b6a0e6d56d04fa1f3a0c8c54b0f5a242a076c0ed0c1d05ee9d58816828b02ec012814482eb0b5c4b6414791ca0852091c665014103d61219037229e08e48f181230f521dec07a4123904a2bac91c8013246903d656b80d91efd023e1cb838c811b064414140578926279a015c8c51595004e07a808f00d6015c1f5802b077a051c234858f1666004a015c02b0b420234088c10f065900ae047806b01ea015c1fa8045021e00ac2b08147043211a410d80e71016056c46a80b9127d015e0a388bd011e023402280f500d6043c01584690b1e015c088835f002605d468f853f0d0207cca36411180ae023c046804501ea01ac015814708d2086c07396a5101615241f894b502b625941ea8a2112ce51a202bc147011e0234022806b00560864234821b00ae044407396a510161524a34815b12ca1da45104111828e22f404680f5021e15843198110811f023407a810f0ac2051c234858f0dd213dc3788439011e22f41eb835f0246004c3ec84048247051c45e808d0df600ac234821b008a347c317872a80271894009408f828e11a4312858f011e048c68f8013011a15840228147021e1ba43788439039a03d40358633065a0e8427e84f712e6126429a83ec811f051c0878469043601140ad8d1f011e2cca091c10f028e0864234821b286a023c1a440f5808a086c07a812302b505d60a38469008a15842d286150c3a347a091c14708d2272207ac14708d206f2046c1470ac20864234821b011a1514514408d8b1e1894234814702ea086c2b0821903aa50d4022815b014a02340188135047605ec015823f0c7a03d409188bd009508ee47488ef120608ec47541d584360294022815b052a023411a8175028e09fc234862503aa2bdc5458af9157a245c3f8886b05722bb41828aad054a13c457941d5811a011410d815b02ea051c13f8307043211a4312858f03aa1d1413a867910fe1fdc19f898684eb18fc15988a283ab2a2457281d5157505ee0a3851282eb0c94046408f828e01142b0808f0742039cadc81250dc9023e2bf837b0b5102360a3867c811712542508a668057051c04584690ac2086c015808f15ce086476389ab02ea0064022808d074205ec7448348811f0234035802b011e1bcc37581cd065a14fc0f9408f811e00640ba8045011a0e840bd80b30b7e0264123408f82ea0064022808d074205ec744802b0ac20f8caa986e90de21bec0e6824704621c82046c14700d61584adc80e7011611a401580192d46144c34d8ac107d6023c1fa408b8436) (ReplayFast.packedGroup 6 0x22c80640d582fe0c8c0cb80d5027a3cfc2a4817d116103560d1819702fe0aa419180d906f207342a888992892002c06a90fc8347065c154953f06463f6c8cf89812585065e0bf953f004a065c2a488b10dbe22e49fa41978bfa236c2fe817f003a1b2c09e85490bb622c4434817d0f562bac793417f803a54fc37d81a3032e0d0c2a488b10e6a22e47ea817f1e790d0e0cb81a3003a1bec01282a92a7e0c8c1a1846b224615949794343803a1bec1918fd71e7e0d0c2238fc888d70364a2487330ac1065e0d1802525fa0aa4a9f83230f62065c045d06321063c8c2c0808a832f0c8c012953f0f62068c00e86fb0d960aa423c846b20fa065c78f4479a5fa3fb420c8ff688d70c8c012953f0f62068c00e86cb088e0d0c8378f1b032f065ca634343a636006c00e881f2ada11e419484a90ff213342e941a3803a1bec98d801b103e54fc012832308d640247f0900d201617f41a18447200a55b414081a309521ddc7fe446b86f2007437d802508d6036479387230ac111ae00e86fb2a7e009452885fd08d615821bcc56706f215622b3c323213e007437d919b0acb05fc2b0c32911611566191807f133e22c42a4c0df003915162a486370a8a0b5c259455583be27e22a4c379106904161ea833f122a173a023c105008e20222a2c21b0a872d543e4864e85bb010c15a410f821e0b721a0c10f068114de08789708a6b043c452431b821e0c6a28bc10f0ea1144e08786568a23043c30c44fd821e14da27ac10f12890cee087833a86db043c1b644e1821e2e62267c10f0d6506c608781b0899b043c3ec44c5821e22820e2c10f0389130e08785a4863f043c18f44c1821e1a6a25fc10f11fd12660878a6c892f043c32a4495821e231a249c10f160d1216087888688ff043c4614473821e2f9a234c10f1465115608786ae824b043c0924451821e25ca21fc10f158510e608789a08867043c4a0442b821e1562201c10f119d0fe608787868353043c0d443ed821e19221f5c10f0af50f9e08784c287c7043c24c43d5821e10ca1e5c10f08050cfe08783ca856b339436042b1860e13344c541a1875612fa0baca8315c228c4554408ba86207f202bc08b00ad033e080813313de06844fe401d819e0094283801d12da0c9444d401d8ad20d0c0678507003a0c9414f401d82560d0c06785072636007401282a9050224e416e40cfa636007400c82b5004a01142b482a9068655247638ae711ca0cfc4588175019e04ac08080310c960ac40dd8971063a0da688f83691e75033e4b6862d27ce25c41e980ce82eb0d0c19f88b10ad2552415a8025008a0a0422a806707aa04040ba43d580de0da43cb831c86d344747fa884721350d0e3498194867f009458742dd8ad25524763851085b703643af413d9e8e244416e82db027a0b6c0098f9f0c4a188a16dc00105b624441918f9d046e1cd478a42db92220b6c16ec3231f390b6e0008f650b6217f46de42238eae513a100c54312ad073639a8323007e02747ce80d9039a56dc3d4800b0ef6029a0f9c0390b6507362a894c704023c520cbc5fd0f4a26f43d1413d80de3c540988f93027a3e641eb80152a7e004c181413d88be004c7cf4119827a303c08c819717a6073460b883716422a4c24885651809073608c8c0f17a6494c3fa87ed108a065c51d8b55148607342768a65091e124460286b904462c820cbc119181e2b1c24f813d17a607cc54984ed067e2c8208ccc0f027a0464563849f032e2c845e993df23860aac5db41978eca305c2768ac7093e04f40e6810f17a64f7c9f4830b06362eda08ccc0f027a07340cb8119106e2edc60b84ed17a60c2c9f4848f092224cc9d884cf1809065e6078b2109de290c0f08bd30e9e2d5451d819727d20d0c24784910fea30143f68223821e073409e882d1266106c28b8223182e4c445e68c0a832f2f4c590813d0612065c5bf413d982a0b6c5908bd3027a303c24e8a932826470c0d38b7f0cbe2eda16dc775027b57b40e68ac729f204f20e6c2bb039a303c5e9925303c61fd442282dd16420b6c60a853d0656305a16dc2dd16420aec6078bd324a61fd442281cd05b60ca45638027182d0cfe41b8c1685bb0aec6078bd324a61fd442284ef08da07cc60a82dd158d07361b48c1705ae2b1c01782bb039a18dc19f41cd85ae2b1c607849f06d2305c01782bb182a12dc44f8bd303e6494c549892109be13843f98b2116aa30143838c0b05823b3ca2a8b8f085607321b4c2d7158e0aec607849f09da2a1a19fc70709be07ca199c41b09810c16185806e85cf004c10e42e3866620a2128c8b707e107c682085fd207d037600580dc805700ac53f41458bfa1652081c5fd10f903b607682e30ec21e9c0fe913d0b6245ea056c569053d023e4f88413164101fe047806f015a458c03f844122c902b6037807f22ca02b4081807f22ca3d1c09a8569103e219ca2c801b15ba05148b384f71646552419f89d8828b01fc2299164820711648b640ad828a02b4000854b00fe45947a38b230bfa040c8a68139123e5b0a081c0ad000205147ff8f470802040a0a2c0ad00fe45940a2916708a601ba0a2d55322da000403f91651e8e01bc1458a730207085c89440ad873202b48b3886d00fe45947a38fff020600548b18013087e45b2081d15f0ed64582056c07f22ca1144009916c80ff))))) (q (q (q (ReplayFast.packedGroup 6 0x60c3948915042e095c18081c6813b06ac15d8025091e02744a1883d15260cb44ed812104fa248ca0287f505f61e540a88309030a0b5c2e9432d9286249c0cc830f06430f6c1f2878f06b20c820acc025047e0e5c1ce848f02b10c8603f813d000247bc93985f714dd05661ae8b09016608dc1ed83e500921e3c04e81590d96276c09089151176250c41e832d09de0c8403f8593027a00e4557870c86430604184803105f611ac9f38320865b048452f9521107a250c10e891528da2e04196863307ce0e0c109816906860afc50a432d80fe164c09e800123de17dc939415986ba2c2411b83db07ca05644a18927033220f4187832c82b30d7458480b3046e0f6c1f280491176033467381830872236439482570602056410a81c7844a071a265c2c312d9132627a9646898f1b8c52f44c188d620f219dc33b2ca9121e3de96ae83670b34a1a4199928613cc493403b807606640d9408f811e2c7a215c98902310ef61e8918483731ba437886f70c6e06e41eb83df0c76004c24384c1077a1334088842b099612bc6038119131236cc829928d25524c4c95544c18dee1bec0dc83df09ee546412344878dee1bec37886e903720f7c00986330c760f5c1d184cb090d122e39a8faa89133d4c2fe8f5488ff0364a4041b988fe06e4aa98b550c9e13341e388b7098204442c383a2837318cc31d86fb0dee091c85681b912ae09f4173447f88fe140442785452c6d11fe36a86f708c9115e0298036848b03140ec824481af035ca48443f81be365a1c1c3d50b9e0cfa114c3f71849030606280c10451057e1bd838302bd10f69d68f3a88770fac26c83d7087d102e11a908a87f310648be86d922f50f4e20c9163089601ba1c8c30719d62892068c25d11620c3c2ed409381260342133c35f06ba0f5c29a41c1ab0a215442e88050f56541c42b81fd1e8503de0ad81350079029616b801302560004913806f0506459c30b82670f424ccc052945905ce04f40248705209249b42c583910c560fdc3c685ab2ae649ca052c0130002099c3d4877324c6115c225927d24f203dc53e926d190604f204cc14901e50176049805c807b026411a803c81330264789823f007902667a287911efe0c8c7c68f630b6202640e080a51f1e268ca1541c19e8a1e447bf83231f1a3d8c2d88f8b0bfa1a5201ec7911efe0c8c7c6803d1f0602647c4813d006219c47a2403d80621e447bf81c11f160294311813d1f1e1e447bf83231f1a154c04c8f8903021b74789803d156a1b4c7b141c1827a02647c481810f223dfc1918f8d0dba17f40e083db1e261bfc43487ab15d63d120e0c8b101be30ca04cc7911efe0c8c7c683f92aa602942b48f131f16152c2fe8031007a102c09e817d0a3207047b18f83013217341eb83d3032a22c44b1829e881700c43c88f7f07f21bec2058f8307ae005400e8f850882056a205c7911efe0fe4aa98f1306461d9c7c643f987f23c4c0188f8f0f223dfc1918f8d1e8a04c47c18015089a3e121fcc0310f223dfc1918f8d1f1e154c1f28025029225b411f823710c23d8c7a286d905b90f762fa85ce871b082c0d443678b3e194c3514343907a250c211830905f50bc609582f08637170c9de430d86320d0a09dc30d027505060a081e685ab0b5418d432b805e091a096c32b0259029610d80a4824f14c409342fd805a4d12040c03901010bc624f86fc849b0cc417841bb82e2243a0b6c36714a903ee16a80fa82530154aa141278a7e13f2092c4c7153e1c1a07ac4c9035100b6016802f0026257a016c6c3091209340168243087a17a42f28489037600bc285816d01ea2a044db879301b21532016c38d147606ec21e85e90bca142c6e5802d024a090411c848909ea10141d9897b07760bf41fc853b02f500b6017824107261b0c0dd802d0252049c0e1838d042a162c2c2840a805b1b0c0dd843d005a5aec245865907d900b6016843d07ba162c031802f07da568c48943dd805a1c2c1c6402d837600bc47a83dd0d42157c10c802d04720fe6120862716590f760098631071a10f4031858b0a9208520ddc02f048206ec1c9c013051506ee244824d0d8600bc10e843d0bd2179412082430472122414f804b051618c40d48585042606ec0b2847f147506ee12186c3087a17a41208489037605ec63b855d15a628ea1a5d177255e523c94741ab83560e4a17dc5e3144d06ee1ee843d005e08e436182410bca17a497c83f9043a134426b81bb090a0bec26a843b0d4a2cb217dc2fb0695135e26b843b05051346648843c87f310f42f285e909a21b0c1ee80130b3e2cb4ad48c9107f1134621e85eb0bd20904017829e87bb10f41ee84f7005e1b0c12085e9053e13441738631241610e451d44d1805e257a1c9c4d10aaa0e4a2aec2390d86090425881cb0ac2262c8f69165208e157493045618d8609042b084b103963e5a2b0c6c31315156621a898e8a9308441f6440b881628ea23cc8a7156e2302235ca5f05860d4a222ca9b1455106603f915c86f30d7c49e43438dc2082c19f41cd85de12320d1d25524b6111492541978ae63f5206ac323004a54fc15480d50f62065c80590611e423fdc02a854911620404517419786460094a9f82a901aa022c97e801d032e3c6420c8f0e832f1b2c0cb90030bfa47645748858832f17f436594c728c20642045c7b125fa) (ReplayFast.packedGroup 6 0x36f47ae815d1f6101f60b1831b115259ec28a40578d86015c07292fd1b5604a409c81770ce605cc09b831b0a2a21d438b807d030a1c320bbcf571ec23f7c7da86c70822107a0b9cabd15162be45188aac827322a47928f111e3219cc363841115ed04a606480d9202e01c43b8875b0fba1e8c16481f90ce6403a072c15b007a00c4064816301b2405c05e8ffc8187086c1c9409f812a0c344b040599dbe1fd43f68795061e13cc3548691197e113411340438026086c02c80430e862cba021c09f0292010c06180c90d96035e143825901ae0a2a061c28704b20a2c04f81490086016401e86230e8654e418c8b2f1b5600ac28a8137115208d412085251e7e071c7954043813e08640618f4f1fa63ce402186231e3a086c14582870da6090412c8f6b02e63f42061c059013e086c0a4828b050e0964061874301af54e418c802a81870a1c12c815b051614540998039047e090411a8525217a446406b8ff280b3027c10c88bd043605241458287048208d412c823f25fa54e418c832700561454454831b03f21e843e5805902b621d4061852501ae3ce202cc0c9007a069c09b828d1e52016479940c982720a52061c21b013e0a2c11f92fd050e096411a821901863dac7e981731e39030e2ab821b013e056c145823f029222f4099816301b204a482e409f843601143698287004a086414592fd0632149c0618525013e40a480790211e4a41cc2238053069e0394840859d2a7e0f5c0439068813f0864022802504361b4c14582870632149c061852525fa027c7ab9137228a463c0f6805300fa0d3c072875d0ef24e7a04fc219008a009410d86d305160a1c18c85270186149497e856303f21ea43bd809f1f964e7c900409f83f21ea43bd87730f4219bc04f939f2351027e072834f00a612948f48133013e548a061c02525fa086410d8045050e0a2c18c85270192156c0fe87a90ee61b4c12c856306d654f419980c3045211340b991e5234e0b3c7b441738ab607f43d4877b0f421ed416e8a6127365454a8d8ad70d9a1b4419a85ef14623bc40b98177018a1f943f187e1034a1f044018107110218fc15b82a116f908a601292fd04523cdc06b90ba8453156c0fe87a90ef614b406b82290c0642fa114c3d718c642e206bc55b03fa1e949af87a90ef61e843da82b52cf65454a8d888901ad030e199953d004a4bf410c821b008a0a1c14583190a4e03242ad81fd0f424ccc369835b1fc63f947f882b50b62181c36b80c31fea3fb41eb881b04523fba1adc025089a406481c8f1b00a657ba199c0250432086c022828705160c64293824106663fe422690708667086c022828b0482086414383190a4e03242ad86d306663cfc2f090c08667086c022828b0482086414383190a4e03242ad86d3089a3f242f091fe81930114012856301923c3c3378f4c819300940648fe1089a4012064c21b008a0a2c369821906664224064840a8667113489f80c9225d0c26515841317a103e6ad280f90e822fba02ac1fd145e1e9402a935f23e61b04949419f833e0a2a149d1f90bc24162086ca2b143227c415e810c838b0364244419fad120a0a0c3d395274252bc0cf415fa342118484e4127919a36cc1849236816f0dec7448127149219741d1835d06be0cfc18f842d126902c605b80b10796057a086c1012b96061c0868a6883870f043188752836b1714b3241a199222d5202ec3ff00b9059e8f495092489059625983bb06f6049c23e840508520f8c261890c82c725b44f1816313ae06840b389e102ca27444f283530a1e06d44f48121060e4fec9f487f5091e1afc3f681c30526109a0dac02d0d96212c1ad850309f5058e4f389d702ce27840b289d1036a27a44f1846d093a210c41791c3038a27544ef816313a60b3410341c593c605944e8849d08da21243fb91c313aa238cabf89d2836b05944e889d7061e059c4f089e71b560f840d0c16713c205944e884e513c5059e0b389e902ca27444f289d71b560c3c76f87f5108a278c1a9850f09e24fa44b683bb0a7a1afc0e189e682cf25b44ec84f7005a0d4ca4d816682cb25b40b294b713d105964f2816513ae278c27693fb27d20d4c28787f512da127435f85470fda279c0d089e082cb0d4c0b289d7061627540b0830728f24d5c4b689d913c600b40e2835d098615ac58689e70666127445a889702b61da450f416593c6275c18589d5060e27940da80b5081a059422a89dc836b06d44eb830b298627520b2c23702c90e0e2098aba866712cc0228b24866308b449a432d89be1a7214cd3bb00263292149c3ab0665059e1dd8edb0e2a13dc6ff8167065e55b2148c6ab02a20cc4148829905260694ae342918d560cc4406832d0fce0a447784359a32a36cc955432d83a621ea0e1c5090386507a0d0c4a70a12109c1bd81c30836068420343219e7a3eac2308fdc86134a4c87b81291f590c068319041201a3c8c0948ff885f709fc4c142019fa6113479c41c780fa1c5c36b8185a9221e020aec4110d8d05664be917a803f080400f412584aa2204ad3409d92f2000436d86dd25ed0096024809d28b208fc0ae8025013a0f6c51d823f01761e3c09286e7016608dc02483211316059430f8935030611542398389081212c4ad084ae813b1e3c024802507ca0f6c11f823706ba2c240ac8397073a027445d80cd19ce)) (q (ReplayFast.packedGroup 6 0x6a434585c9090618e4090866505ce1f443d187cd0f4e1f74101804709ea0f7428386a707d60db40b7816b08860b1c19a81e7028602fc2cc85710a3a15bc12a874d01fd049e11880d6818309fc060411f823600f47d381371e61030611f80c081af0abc1f340c184f636cc12080d7008e23340fe87a90ee60304159811b0ec622d485540c181ae047c1cd88cd008e07f43d48773024e030445c813b206d030606b811f0736049c023830704b21b4c7b380c114c1047e06b811f0746193c192832706f6141c17d411f823e03aa09dcfeb1906413a08fc8cd07ea0fbc36987b90526112439a88aa81d73c5c2458fac81af090407588cd01ae0acc023950e81af03ac0a482b301ae046e9cb963c81af0c9c06b40eb9b6609040758f311fd622e487b40eb8236090408c8047119a07f43d48773060e096436980c1052622e481b8c83209e03ac45640c1919a07f43d387dd0f521dec3d087b5007a323478b8fad1f5e3d9c2ff85fb056a59eca8a951b01821b340e98ef114620a443f082c70cd2200a08dc2411b66097c3d48773041a046c95b8fab246a43d4aa18c8300a6113494891c506ae4a8208dc1190bfa48dc87b905905b63eb208bc943107a297c1a995cd124d0396265825c811b0d4c4a185d3061e07a40378a7502a20c645bc40758b32110a034c68506aa17243644059843e4e9c0034057807a03640f84027874e347c1bd8b32800f009c0038a0508262d62013cb57000f009c03a80e5011a2d7c013807501ca023402c81170236001c4e08b5b05ae0c9c09c4007804e01d4072808d00b2045c1938a0d03be0b5c3a487ef0fbe2d7c0038b69050609644cb816902722d6a003c02700ea0394046805702362bf45af8059022e0c9c16b802d00d205a427b8395000e1cb4a3682bf0c762d2c1f3811d006602e42d580670e1a2b52003d14d245601b42ab87a526be001c2d685dc80d3009c03a80e5011a28340ef87490fe61f4c02c8117064e0b5c01680690cbe2d3c5a5813d04b20afc151914d067248aa02cc02700ea0394046811b15fa28340ef82d71dbe0c3c3f8886b023e0164279813b16d205a435b831916960afc913411f804e01d4072808d00ae046c57e8edf0fde1f7c3f8886b061e0b5c26f80f702d20c643f987d30d9601a428186b7169e2d2c12c82bf054600f41fd914c82371dd4072c069004e03945474069804e04ac0728a0d00ae01d4b1287ef0fbe1fcc43c87d30236045c19382c3005a1284490833716ca2d2c166957f029a203c01e816913822bf412c80692456453417685570569046e013812b01ca01d408d95cd15f9046e013812b01ca2d7c506805700ea58943f988790fa600b419280bb0afa1284490833716ca2d2c08d957f16d2321c27c83f082370b34abf880f02d209641858bf905d101d603a8b6e822f046c5b840e5823e046a013c02701ca015c2098a0681ef1aac0c240e596b6009e02b80270826338454782d901ca05740908b71022e03dc15e8133169603ec0b4830b0279045e0ae812116e2045c15e8b4b01f60c140b4411785b200c2072c02702ba048402b80e508262dc2072c2d9094e12b402b802702ba169c36180e5151e2d9410e8203022e2d2c07d8169061604f4981813300dd045e15e83a129f612f2072c0270826015a013c15d0242284c50680e505be05dc24784ad094e058c5058027108620bc3e982ab14020af408b417782ba048450680e519c2058c24f82d90556056c15e8a0082bb0574506832502ba1d0c0bb80570e9a0c1cb4e87f50f2a077c57e84f319c22a3c08089b3063205a20bbcb7102bb015c209817702ba284a0bbc6cb0632039202bc05716ea2db40aec02d064e19fc0ae808d023d015e0e38aff034a2a443658b6d01ca015c2768176838f0694548830f14ea2db20d2c11919c21b2c08d8b6c82ef127c21182bd05aa2d32072c17701ca284a0c2c92f0c4a4ee20bbc169023605dc502830b14ea058c6708a0682ef046c0b4841316b20c2c08c8ce114ea2a420b4cb531406104c5a8415d824201d2061c019004208b40b4407580ea030a09cc6bd2caa0a2c1bc828327ce18ec173826f061a04a61098934823f030c2098b7315222d845ac82c3296e0bc457f408d811a046c16b83270515023608d808d0c4a127408f8aff16b211b442188790cc22d3432f91c316a5047e20980c2811b0b5c046411b8186015c072c41316e9030e50880571426127450280e513d60c9c0618a01059a081c8e18a0281cb0ca4502849d01862804166812c811b0234a9c40c383c600b432382bf2afa0cb4211405780ae284450280c302c60b0c25184ba8187015c50480c313d602ec08f40c380ae2844502830f093a504a02bc05700eb104c5b9405780ae104c5488b59058601d4251842316ce030c08c84df09c62d841978b6a80af015c2098b5905ae07940729699169903960f08647057e385202bc05708262bfa02bc41316c22d6406180570231030e209840f16c5015e76f87f5108a13c418793e9141e077c013805909222a445b5811b16cd010e021821b073a052410d80130ac6010c1cc839d0186169c11a823f04320c941438259064e0c6436180e514520a340d9826d098616ac03e80571a3e13040948439078e2a1453840578d86039403e85ab051a137c02b812912da0d7c1eb84be825322a428a887501b2) (q (ReplayFast.packedGroup 6 0xe5c04180bf156605743ac844d06d103062f78124817f0de41ae83f1126a0f1424240978f060b0c3f7882b02e9024e13d827f047e0c64193832504d6025c11a8055008608741a481fb0f424ccc0f384b709660e5c3058d89017e00c4060809304e9030625c84b7002a141c0b38165098d02fe13d827f047e0c64193832504d6025c2598055096e0e5c6c4860b0ea6079c021821d055a0abc05f80930982339c23a83c907e5024e10783f102ca06d404940bf84f612dc02a83970966182c19383250a0e0594260409780aa010c10e8211041e0d240fd87a30f9a0964332864d03ce025c01880bf094e10d4041809303462acc37c851c817f00ac080808e812f0154021864d0cca0a341a481fb0f4e1f7412c82c9058e0164253843500aa010c10e8211041e020c0498ab3087a04cc1b4409386f2124c1f88093012d020e283850306f20d741eb846880b32cbc02c8a31011d01960158b2f00b2023c20e8a3e80b304645da84131445015602a827d005e0304166821b0ad601641dc8065068e23f459d82ef11a225241c596ba80cb015402c83b9005e011c10d827d03fe1e843e587b5059a085c4668007066a030412c80650572593c85488770892263471b83fb1a461d1432385ef29a609143ea87d30f82208c9d382e50b72020c11540658c4e188421a80f108ee08dc4a4819300c9016602a802f008e086c13e81ff0f421f2c1668217119a030412c80bf037e42ac1598b3b131a586c71b83fb1a46534cb078058817f123c02a82d71b5600bc023821b04fa07fc3d087cb059a085c46680070182096405f82370c4e038497c964f2152116c43b84491c6e0fec691850311660912070c055005e011c13e81ff0f4e1fac3d087cb119a0aec00383350182096415c964f215221dc224898d1c6e0fec69195210bde191c08a82c117921efc3f988230d964e9c1a2932a817f015416b81e704360b3416c80c1065602545ce84b301c208b405f40e181820154195802f022102fe025826f126a01841d140bd888a04641c394af167229140b187b71431028e514838e80ab030414580130fa21ea43b982e7014602f405f802d00a902fe0238dcb074a069c01e87c50236552c91640558182015426783b905160b9c0b8826b041e035c2708077134e29743e887a910021e047f9888b20a502f605180c10516004c016805501820a2c17383b9017e168c267812d02e229740528dcb074a02f205fc26f02c20cec094838c817b03041459535033e06c46d980e10396047c9a090f0814b0abc05240a381820a2c30b8055025a02fc47d8055025a02fc060828b002604ec05180af099e0ee41738617145202f40fb893502c2082c109833f0dea2bea05ec023028d028e060828b05ce372c0098a5d091e015426787d10f4e1fac3d08805040605c400382470336064c49c821f0d0e137c2698ec7039e085425980f9009a008423380bd28d20b7c1888143049e519406280c706ea028c44c8f1882871f0c3de88450fde146c23789228277030402a84cf05160b9c1358269041e138412384b30223321c1f783ce817f00b4060828b0c72015434284cf07720b9c00980a5017e08dc31380c105160b9c02a83b90d0a18e40528dcb099e02fc05784970dea12c205fc0c107721a1431c80a51b96091c49c84c906aa2a8c1d88c7c814b0ab41f38485015e26fa03ac425137d0156060828b002602941738dcb00aa0e940a4850f1b66047a02ac0c10516004c05282e71b9602fc9f3812b005a01d436581111b66030414582e70e8608ec09384d30a721b2c3e887a70fd6015416f93cb062a08dc4ba405581820a2c1738dcb0d9600b452e80472a6a067c014823300aa214a093c215061a008c0cf41118fa21e8c3e680470002050c2c9407581820a2c009802d14ba02941738dcb017e04ac03a88e5042a0134517803d0dea069a03ac0c105162e8c9f382e70cca1a1431c84ab086a044411280ff061a140c2b68074817b1f4409e806f0b2602f470b8908822304f40378001073e4974225926a817f03041458013014a02fc37a9662817f03041458013014a0b9c6e580bf0dea12da05fc0c105162e8c17380470cca1a1405f822501fe140cb03825706963024a478c3481ff09bc0ab84c9033902fe01687d10f461f3400089b10b250296060828b05ce004c30b80a50936084413480c107da24f407f80d6814b030414582e7042202fc01680a5022204ec025812708c904ee060828b05ce4f9c3168211022204ec009823b07aa00b411b814d07ba193a0a6c6cb01820a2c00982e727ce00b43e887a30f9a1ea4400821103722d5436285370d6205320aecfc52a964aea0a6c047029a4e8c623414da55e4ac40a1c5fd032104ee49e80d7046202cc3d740a581820a2c17380bf04d2029406b813b1566141c1c88b02827700b407fc0b312a6091a052c0c1051624f45598507144a02943628992817f030414582e7042209a405f8239046e321c02580d7046204441f785bd027606ec17b40bf817e030414582e7055a09a430b814d01ae050c1e680ff08c9050e14588fb048e02cc0a1414d818209a449e8143944a04ee13a806e817f030414582e70422004c05f84c901e902fe060828b05ce08440d482af0d16120c156826b04d20a3412380bf026f035c07fc1e7084902fe1458013000e006449e864f0516) (ReplayFast.packedGroup 6 0x85c13e802f0576001c0218dab013a1c1c1eb83a70036009c181870709be13dc97e834903f61ea43bd87a126661bb4048834301260dbc05b87c30f7a2a6442287ef0e76146c49181ac813f0d7ca9a8435045a08bc1e58516813b008c16c82d7059a00ac19580090132025413e802f02aa01541ae835f00860f5c1d3801b0606235c2fc86ed01b208043be4099843e0aec003802b101602f2049d46504a617bc2f88dbd2ae64b32048c0c5018e029a03ac3ad0279006e00d8385061900ce6d5825d135a0d143f787bd28ca009c2118415295e105a014c11904ba52bc51c401b84de0cc2004c02300560cac02a82d705b2085c004827104de08b400d8193173a12cc1cb83e9126a0de41b084330c9d006e015802306560154017827d00120b3416b82d9042e006cb41802928420fc418e804304ea0da2014c02f04fa5a0c10f80550086001c019873d0bbe10d4524865d129223441b0802f057600a2019c02f04fa5a0c02a80430066019e25980b7022d00ce02a821f005e0aec003802980860464597809d162652bc2fe806713e1006e015802306560154017827d001208b413782cd05ae0b6410b801b00520aa42838701062d00a602a8043096e0e5c1af835d0306027c2c6850d022d006e02a802305ae00ac195802f04fa0b641eb80150bbe141c58587010f11002624782cd06560b5c16c82bb2a6a321c00480df032624e45ce80f30966507c1cb848d0c7e20f452f86e32af900261958c87059a123c16b802f0576002400c8029012209e4299933106d60fc42f984df0686174c037400986560b34017896128d2006c139853106d60e5c5d581412b060022011c0550646008c049815b00aa00f4021821d00560a2c0a480c90ad201d40198dcb0132113c1234099800e058c062820304b2087c04a824f024e1efc3de853904261f4c3f7806505f218d439d82eb157a0a8c54b403380aa0a2c021821d0066012406b80b3263500ce02a828b0ad2091c019829e80eb0154015828b0ad2008c01e809302b603240a48043043a080c0658dcb00ea113c137833b048e027c10f83670e76026405140cb80aa010c04993bb14c600ac1458569004600f40ad80c90292087410182ad06c6121404c873b0146087c12392fb0b21028e0038163018a093c21887bd0fde0d141c14093805601540128247004600f401c81f90f461f343d387eb0f521dcc3d0880500860874145856900b20a7c36580331b960254093853909a61d1c03282df062a000491180838aa237f2032cccf033d00ce3658055051615a401e803903f21ea43bd8043043a09a415782ad090a321c2d585c7116e1d1c38690411636490a011c02b0066008c0a48a2900aa010c10e82ad051615a424282af041e09a4135814900ca0124270813680cb0a2c2b48247190e171c2e58231029611c43a988b700ca0d7c0a481bc80cb0fc41b240238056015401282470066010c10e828b0ad2008c2cd826f05ea08b40938213126a020c0d3402380560154012824700860874032819f0052008c13b4065805601540128247051615a40198043043a0a3410782af055a1214118847100ca020e1af80d480cb009497e81f90f4e1f7425b812b01ce0b12019c05500860874015806527762d0c019859b04de59546e5844f048e027c2c4808303262cc424c8a3a8107010c10e8dcb1662010c5318121029228ec28786e5023224a40e58413021900ce02a804300ca2d0c531821d005601d4135820f006613840c980a5048e321c3ed835f032901d6021819f1b9600a4011844f04ee091a019c06500aa010c0a48b4300560484332821d051a083c15782ad090a079c03a8471006607e43d387dd05920894430406580560154021821d004a016612384c9048e0a2c1aa80f505f2172c10894690052067a015c24100aa010c13d821d04fe08fc18c8327064a00ac350814900ca01646e583a711a901960a4805500861a8412c806480b308fc015827b02920154021827f0d420c94193831904b20164032c03d02b603240b1817301b211e202cc055008609ec0a4827f0d42016403284352ce61302032c055008609fc13d8327043a084410783250106055202cc27b02920154021827f0d420c94193831904b20192015c23f25fa0c94193831900aa010c13d821d04fe0d240fd87a90ee6024c6e59535005604ac02c803d2a96261202cc27b27ce18b4095953500aa010c10e8dcb091e001c13f834904060c1c02c82610952016c51b847f0e39016e07c85070a060f5c43784dd107a297c4a186a728260afc5cf80cb1735016609592fd04fe0154021834904b2016409181a680570c64049827b064a0c9c13f802b00b5017e01e8043043a07ec3d2935f0f521dcc29d8215009a22646b1805720464d94820405b80aa54d402180cd0146045c10e8dcb00b6017c07085890765017e02f8bc4819b00c4332864d01c215b42cc925b089a492a015c093047e28a412c8319064e0c9401581e72a6a0154021827b04fe199432680e10a5e14ec2b6952b0012166400d9583266203341eb83bb04ae0da40ea92f481c3079c10e837112f602fe0a7883d06a6250c0f48926805700ac59786ef125210740474093864a0c9c18c823f04b2024c05f811900b20c2205fc12b00aa010c13d821d04220ab4107826b25fa0c94193827f069207ec3d487730d8a)))) (q (q (ReplayFast.packedGroup 6 0xde0018005005e00dc7bd8f23042e3d7ca18801b0a821e8c3e687a90f0a154409e82891e7e05f456280611fae01dc1a884a101aa3f4203bc3d7159a3efa030c02f000a00dc791801b027a000c79f8289286215043d4877b05b20c4c12384471f7e3f2464386150ca226ea01bc735000a085c78892fd039100ce01982df007e0b6401780ab00ee51a42d589991d8d00ce00183150d961b744dd89f4800b006c01c803303f21ea43bd8005005e010c84180012246008e0be8640800b085c0198005117200e40fc87a90ee6010c83b901d00a600dc7fb40058086006c0198001042e000c00282890aae00e40fc80230f521dec02180d51b6e19041eb891c8047155c01c81f90f4a4d7c3d487850f42010c16b8003206240746808ff701c603542ea83d7053a0a6c833834d26ce4cb404086ad0e7e17ec367808500e620fc0e88ac4800b010c00d8033042e018424782d7033636ac01c81f90f521dec3d080010576036401193710c8200140b1807b00f229ac80d817d05c61752030c557007207e43d2935f0f4e1fac021800120fa1b7499686c120ce409464382df062a06047fb4033806600aca6387a90ee6085c0178061010f531c3d4877b0aa207ca030d079203e115c7fc40338056006c10b802f00c200cc85780d9025e2542019c02b00c2531c3d4877300650186001801b0512010c16b802f01160e5c054403380a6358a015d4c7003f1e8c3e68028803708fc0178281003600ac00f8fdf1e7e11647e8401f80360a04021801f1e7a3c847ee845f089a3f547e3801502623ef2015c01b0502010c01792fd03fe1e843e38349060e0b5c001848f00663cf47bc8fdb1e423f7422f93531faa36dc01583d71f7900ce247801b0502010c01792fd03fe1e843e387ab06920c1c10b82d7000607ac00f8fdf1ebe3c8c79f8f7b0aea4d4c9aa860908be0a6c7eb802b07ae3efc1a68739159a1e7406d80d30b7616dc126402b84ba04fc4b6401f80360a04021802f25fa07fc3d2935f003e03f477f401f805e010c140834925fa07fc3d187cd0f4a4d7c2fe81450c522a3200dc281008600bc00f802b00364bb4891845925ed006e015801f0502010c01792fd03fe1e8c3e687a90ef61dcc3d087c70f960d2410b82d70036476c292845725e1006e97e8003003611648e89079243a014c71b8e4901c64d54478809108be4b3411a92e907ae0c9419392031b5626b402a402b803e0a04021802f25fa07fc3d187cd0f521dec1a4802903e641dc7fb84592109007e021801f00560a0401792fd03fe1e8c3e687a90ee61e843e387cb069200cc84185e1046a4822019c03301b203746b140338502085c01790871ff2407c9a993550e2239241fd88151a4619b40ec85ef018a077411a90268057007c2478281008600bc97e81ff0f421f1c18382d70576000c015825d12da076c19e87f30f1600cc5808274806714946da860902160424131402b803e123c019802a80ab092c0ee40338502010c01792fd03fe1ea43bd834905ae0aec4238db701b24dc4320800502c601ec03c81d100664b441eb851e80671e843e383af02020b8a015c01f0502010c01792fd03fe1e8c3e687a526be1e843e38349060e085c97e8043005240747fb90851a02014c9a9935508be038c14e907d07ae419c1a69367265a167439f86cd0cd6021c04296b8805317f461d85231b79007e1408043005e0d24001801f206608d42f091de803f0a04021802f25fa07fc3d187cd0f521dcc3d088050692085c00f82a91172000c8188dfd205d007e1408043005e4bf40ff87a30f9a1ea43bd8349003e00a41eb8003108e36dc90d40298086008e001884701b24314449921e803f010c00190312cb2404200dd0af0af24462004cff71172448a001c02b004600bc13e82d905ae0b3400182370c4e002400d8055004a055200dc0550176513c01280490086006c1d3818f031a02bc05d8061126a03bc333837b1a4d006e02a80bb015e189c012801b031e063402a80250092010c1a481fb0f424ccc1118061126a03bc2f6866700ba0fdc6129103258a11349674009800608dc0158023059a189c02a8025005e010c13e834903f61e843da825b005254b46cb8d1d0a6601dc13c811305be030c282831d0012007c8fe90bf089a481a014c003046e00ac01182cd0c4e0154012827d07ca055200fca572766441c22c92d28013002400dd20523f6113485e400994ae4ecc96640038056001c011827d059a0cac04a80090036000c00f876f02aa581c21a8aa3115e136a00fc0290655000e00d800900460b34015832b00aa010c16b80070052000c06f81e7074e0254030801f086a25241c0836111a1007e280885b003e321a001c0550056001c011802f05b20b5c1958009059a09f404a801b005200cc3a9817109fe1dbc04989c90005024ea9a8435002a08bca3d848080070154021834903f61ea43bd801f190e000a019c01b004600ac195800705b20b5c0178055008609f41a481fb001200a426f87a910420aec10f800700aa010c019401f84e220ec2ef837f06fa007c1b090ac80530aec10f80288037002401182cd00560cac0178055008609f41a481fb0f521dec16b82d90132027c00d8171161e0f5c0138003a5fa1bb458d800301b23ee200dc05500460b34015832b00120b6416b8099013e0d741af8095043e) (ReplayFast.packedGroup 6 0x1acab0400b8012090c002821d0012000c3618a3500120c8c01c81f90f461f343d4877b0ee61e844028db3007237a482b8083209d00260028003050e0024005800d1b66004c95a400d8072001400181f90f521dcc00d80090042002c038800d0aa205240b187a30f9a1e9c3ee88010f421f1c765835921ee48dc90c8ab90cea08f4b61845305960994209874d082221945c0400b800a006c004803900060a1c17381f90f521dcc14180430ad2002c92c912325da11042da92e108a64b0c30a92f30b160cfcb1b80151d8e08d42c8400b800a006c004800b00430324447400b803600140a481630016036401c8005000607e43d4877300360024038814902c6154455c81d300a2013c00687a30f9a1e843e38283060e0084229823f20663424820879b047a05441324021847e41e2005c039000a07e43d4877300360024038800b029225b40b185510f461f343bd87a1266600c488c86752d8607cca3184110f66148c1da91068013006c004802b000a0524010855700060a0c0118005004200e4001828705ce07e43d4814902c62004141888b01b208fc10c90568047058c183896d047e155c01c81f90f521dcc0388ab903a60144027800b00861e9c3ee87a1266600cc06c893720ee114c83e879b07ae054c1db906680430324099815a8013155c01c81f90f522004439802b00120014001828705ce086487a4009800a000c1418043047e002200dc03903f21ea440087e9000a000c143801b0042011495a8283010e08fc82c40218046009400d800500060a1c022803903f21ea43b9802124b2420c099874a80430014001828705ce006c0128551010e00841804023800a000c1438025003601147fc80872245006e0db801a803f0014001828702fe0a0a00dc01b000a000c1438045007207e43d187cd050622e4014823f20ad006e0028003050e00942ab80450036007c0118ce10066001400182870c6e1994247803903f21e9c3ee82830266550ca4080a10592013c55c828d01e60c1c18c80072826588c4958aab0bde1d341484033807207e43d187cd000a22e4014903e8047001400182870c6e19940128045165e046439f80050072000c14382e703f21ea43b9820305060c1c00380c10f7a1fbc011813329025a74050402382320014a688057145500861cb8a348037005c1cb801f002e00140018287004a15a42ab804500720b9c0fc87a70fba1e843e3820305060c1c192823506320c9c003801d137618f44728ec706be181430880210266550c00d9481051a0f9c289811d1572074c68382c9058a0efc04b4021804a155c01c81f90f421f1c002800300420a3445c85c080430094002805e803f00940028003050e0114004c03903f21e8c3e680290011006e10a804d004228bc18f812b06e5005e0028003050e516400b856905060c9c31e8ec7096a244a002cdb3005e001400d8fad042e471c10d803914ba07f43d082d7003e08fc11b91f9005e000c90c96311f5a4ad43e58e490492092c1708e3705360a743e38053007239bc87b828901c60994294852b0c1a07bc011854512da26b40394023a56a3eb401c8e6f017636ac41f86011319007e002802f00363eb410d803914ba07f43d48773042e471c0298d6320b1006e00280472c721ea440087e9003e006c00280472c721e949af802304360a047d5813d0bfa39747d180330a8a04f401980030dfe03444ca8fa9031a27ea019c3df0dfe3ea2011c003003608fc144401f8046086c01980050aae00dc09a801f1abe085c8e24037800a00dc00f92a9000a006c16b82d9046e000c90b800123ee175c23d92a0806f08fc00d4033800a086c87a80472c721e8c3e682172cb2429a00dc01b000a011c70596388047001402396390f5220042ab88728037006c002821b1f561cd478b401b806e001402396390f522004019821b00361dec4238023000100de00280472c72086c10b87a30f9a415cb2c90148037006c87a40338502001410d801f0642001402396390f5220042ab88730502086c0198005008e58e43d087c70006148490b92b726a6086c0028281256e000c90b8217238a415cb1c87a90ef6155c16b802f046a15f400391f71b56024415a86d100a900ce00280472c721ea4400855710e643d200fc005008e007cb1c401b808e4e8c4238fea800b00bc001801b000a00dc019813d004a010c0018289085e00fc7ed8fcf1faa155c030403f804a00fc7e88fd708a63cfa01fc551004a01b43d2935f007e018472e8fba80c301b43d2935f0dba4cb42298f34807f3ce47e686711f7100ce021801b0006001401b80330002009410b802f051210bc01f92ed25e6114c891403f8ad200e402196390f521e943b9935f007e01848ea8457223901862ab86dd265a114c882403f804a010c88b92e70ce24bec9654037aaa60a22019c02f042e006c0028025298e1ea43b9802b0066000c14485690f421ed416b82d9006e01dc01f806080ef04d4229876323ad01868639107113a08dc860403f804a010c013868c806f00bc10b801b000a0094a6387a90ee600ac0198003051215a43d087b5243a08dc97d9203113a4b32019c06f2376115c9404005800a010c01b802f1fb6006c09e8f2100063de43898f6d27ea06247de88bf008600bc7ed93f51e42000c144806d0f4e1fac3d4877b007e155c09e82d90065)) (q (ReplayFast.packedGroup 6 0xe5c2b4889108660a7cb23800b0b360abc64388b707e20352005c29f024e14e403281390c9d00260028148800f0c9c0028007001208d411f84a7043a002c02580110d161bd448d870308c60814275401180061564143400b864a0c6425384ad043a0e5c008800b04fe18c431c8685003a0de400b83d708721a641a9883d124e0af4046401780061a2c34286390c6212b41f885c9098a16140bd83bb0ba6066484d400b800619344208287086a20c428383d70a06101405f84dc8013001c39b8005047e0ff413f821d074e006c0ca4007802e002413f8005043a080c1838325047e08d4003800b003e36ac1d18015054e00841f793cd07762b3a010c25d01ca1e0c5298c31090e1fba00fc003000a0874254891b05fa141c5598f512336466401d91768017000c247827f043a0c1c00e856913760e5c1af8ec70c7a004400f8a290a26099c24281d70786041c010800b02c6033c273909a8043000c7f09005088e4022005c00301b2002c79387230ed9007e00188e51d8e26ec2b493e708060b4c21d82150a0601347a891430d6a402200bc3a90006002411f80050a2a052413f821d074e006c4b64009864a002200ac003007a455c8ac803b229d003e001803d22a20f648a74009846a08fc18c8009000a0c1c00784b3002a012c2b58017145212542858205022d005e00182a4802b12cc233839700220054514860b02ca045a00ac00325fa141c55982ff171100460018088801f0a1c10e84a90c5a4f9c3628753001e52cc157801106f20f9c04d942503ea0f1436486768023000c2838830801f001c10e82031b961bd4001848f1062000c02d808880130c940018005001e0c640a480030a2a0a1c12c8172800b0b6416b80210006008c16c8015042e00240088005003e0b5c00b917b08f6272a00bc0470746005c0c795f1096602c4327401794ba005a00fc2d9072e0b5c012893901be043a002c01100460b6400a80090336009401f8005033609f400f85fd120a08dc2a2894b13290046001802305b200540b8821700120b5c0148f55226a00440018053006d00a60198047005200aa019c003120200941cb92fd006500de0128d57201900a601b8029007100fe001841900de11748b3402385b20c9400ac01505ae008625b8008803f000c00f9178802b000c16b82170012079c0118015004a0e8c01f827d008e00840228041213d0116023802900064274020d5f10ba50086001802522f644ac8bc83d122e2017411b818b004100fe0048025042e00dc01f80032346118484f403f8012085c01280370006011c01c803b02063d0a01dc5fd007500e6001815e806f000c52e917b225645e41fc857502b230ec42c823726be39f489e401f8006427422e9198802b085c00a8a5d0082007c00bc0170052000c8058f531a4a44ca00fc003003d00ae020802b0052005a015c003213a46842309178802b000c01182d7042e00241cb92fd0966119c00a919f201a3d548c180d91ad1005697e8397002a152c0154033802a00ae00183970bfa12cc23381c11e9644b42009002802b000c80580151ea5008e14082d7042e008c00440298bfa0882011c003064e019c2838ab302da52c4314919c8043000c52e912b229244f498c917922e615d417080ec803f40347aa91351a4a45ea00bc0031e9244ac8bc84012001005636f965b1aad004684f91a308c245ea006c00307a5002e00181c480130044192821705b20b340038017001208dc05d80af001a2d540018f4f228244c412591952c82464c0058335131252c42a183a90e122e84a9082c1087e208c367816c801b005c00a95cf05b2009a004c0032b9e085c00482d9001a5752004cf4f0012401a00bc0112b9e0b6415d8017017625b200bd5cf02c615f4587821f09be10c40c384230705004600182d70022143c21580158006273408c85fd138e1222008c00305ae0b6410b80110752096c013913123260ef48ca400d80060032008c00305ae0b6410b800d804e44c48c991951e9e1004803400b800601d48b2400980060024898919308024652004c003139a04d484f840121110016001917b213e11748cd4003800a00240018e508013002c0048003000a0032004c00b008635bc0028009007a000c10c8013119a07f43d087a90f4e1f2c3e3877b0fba005c6d98f5b1eea3c5c7d78015051e18241cd83af1f4e00440748673015605e43cc81e9058d005e5aa800b00860fbc1fa8003000a004c1428327064a06842814015800a002401e80031eb63dd438d8fa0801700b400b800500060a0c1938325002a0014001828700160a0c10e801b8ad2162c0318327046a085451a82a706be144c22885830385002e0018005050608d4003800b02920c9c183821d04060e9c03e8119165e031412a873f0f7a1fbcb4e84448017002c00bc0091b6603aa005c01f002e0d7c001800505060c9c18c832525fa07e43d08805001615a40048ba3003613a428885970cc6174a00dcba3000a0874004800300361994342863119c21724262856d0b0a16640348f3d0776174a00dc3d7174615a4002821d0012000c14b8ec70e5206d41a083f7077618d412b804d1f66065c1bb40178006001414183270632002c00b86310ad21a2c51d843907c6068403440158012141c5598fd51e3e1cd47eb400b800a000c1434009800a000c004800b001b) (q (ReplayFast.packedGroup 5 0x1894168898b0011002e003802d0cfe123c002830706320c94005400f800e12da000c00500220a2c0098001005a573c3458283095610d400686850c6e2cf410e822500b203ec07f80250007140c00e400180060014008828b0506004c0038149167a4f9c10e802d001e578c257801519da09ac10784b5002e00040038019126a24f45aa40198166289200bc247009608c424a4015843a0a2c003812709a6069c010400f800a00441458149005a123c59e8003002604ac003800f19da0894005400f94ba08746e5800e80070014008828b0ad2000c14186170026001c59e821d28b200b454f881f0032091c14f8015034e084467682af215a579c1284015800a001c018801702fa023a004cb2f011e00241798bd0801f069c0074011800a573c1938319064a0c1c003848f0017046418480098356046459786e7011e501c9f487ef0fe22ed43ef886b01ed0016017821b0009001e0038013002a002400385a700861b0ca9886d30432002c51481b3002100560048007008605242548010801700f400a801b001610dc00b40098436001e3618007000a0a2c141821d001218e40118059004a009c05a80a50de9009e01186c3000e0024002821d0506016401284a7086a048400e800d0a06089435b86f4804700243618007000a0a2c31c8283043a008c01383a5077202946e5402780461b0c0028009000e0a2c31c8299050608740908b09048e2c3c013859b014a321c1af8d59079e10d2013c6c3000a2cc2011c3a90d8600140048007003e04840118003041203ec598402399c2002636180088007000c03f402180061a5a00fc0030a29007600194028037000c8a7401780063ff200ac00322b1002e00191388013002400380050016005400d812d002e57c4260401b803a08dc00d828b05060e8c37a8ced04d6321c53e83ef07220032000c003000204f420c803b22d5007644882830516087400d83a30dea166c1358a7d001a289405980b91299006e0128891072e28a46768bab0981005600280150016002400383a9043a0e9c2c58b31046e0a2c1418ced1232005c2b482af190e0cfc2e388b707e206f200ac3a9000e22440058005043a00240248015017602bc14180d70c9500560038891000a087400483a71662162c001859b04b601fc28a828b12320824aa985690209002e0018007000a00f4005801b046e3ff400a8003006a455c8ac854b072e45443aa881c803722440128014802f02b4145400b800a0024013815a8013000c0028009043a001c267828b0506185c362800d00161bd42cd8703041e0abc11295e307aa500c45b86f107c6153a005c2830516185c9f3862d004a) (ReplayFast.packedGroup 2 0x700020014287801f0002003c0018001000a001c00f850e8007001400583930012001410e8dcb000e00040058421096200b433f828300b208dc0128627001a07341588002801300140008007001612c440784211ba206cc0d780fb005a19fc247828b00b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35292 : (runProg 6 (evenMask 217) (s35292,get4 s35292 0) p35292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h42 h68 h74 h84 h86 h88 h90 h104 h106 h112
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R Z6907 u82 82),(R u1 Z3 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4800 u72 72) u87 87),Z7478,(R (R Z889 u22 22) u26 26)⟩,⟨Z2019,(R (R Z5765 u36 36) u120 120),Z2019,Z2019⟩,⟨(R u40 Z2876 40),Z6410,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u1 Z207 1),Z3866,Z7033,(R u1 Z207 1)⟩,⟨(R u90 Z1327 90),(R Z4912 u38 38),Z7725,(R u90 Z1327 90)⟩,⟨Z2229,(R Z5966 u68 68),Z2229,Z2229⟩,⟨Z3097,Z6578,Z3097,Z3097⟩⟩,⟨⟨(R u42 Z472 42),(R Z4112 u120 120),(R Z7146 u74 74),(R u42 Z472 42)⟩,⟨Z1496,Z5115,Z1496,Z1496⟩,⟨(R (R Z2396 u106 106) u112 112),Z6089,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3225,Z6706,Z3225,Z3225⟩⟩,⟨⟨Z690,(R Z4572 u36 36),(R Z7261 u82 82),Z690⟩,⟨Z1799,(R Z5600 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2624 113),(R Z6200 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,(R Z6820 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3694,Z6931,(R u65 Z24 65)⟩,⟨Z1037,(R (R Z4838 u72 72) u96 96),Z7633,Z1037⟩,⟨(R u42 Z2090 42),(R (R Z5803 u38 38) u112 112),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u113 Z2958 113),Z6472,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z258,Z3903,(R (R Z7052 u74 74) u82 82),Z258⟩,⟨Z1361,(R Z4987 u112 112),Z7756,Z1361⟩,⟨(R u42 Z2258 42),(R Z6007 u68 68),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3121,Z6607,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z550 79),(R Z4174 u112 112),(R Z7169 u74 74),(R u79 Z550 79)⟩,⟨(R u86 Z1535 86),(R (R Z5154 u36 36) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2511 49),(R Z6110 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R Z6728 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4634 u112 112),(R Z7291 u82 82),(R u15 Z728 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5640 u120 120),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u84 Z2683 84),(R Z6226 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3488,(R Z6839 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,Z6980,(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R (R Z4864 u36 36) u72 72) u112 112),Z7662,(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2140 42),(R Z5834 u112 112),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3019 63),Z6522,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4002 u72 72),(R Z7080 u74 74),(R u15 Z302 15)⟩,⟨Z1404,(R (R Z5012 u36 36) u38 38),Z7793,Z1404⟩,⟨Z2317,(R Z6028 u68 68),Z2317,Z2317⟩,⟨(R u127 Z3163 127),Z6656,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z610,(R Z4454 u112 112),(R Z7197 u82 82),Z610⟩,⟨Z1629,(R Z5190 u120 120),Z1629,Z1629⟩,⟨(R u113 Z2536 113),(R Z6146 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),(R (R Z6747 u68 68) u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4712 u112 112) u120 120),Z7356,(R u79 Z750 79)⟩,⟨Z1905,(R Z5684 u120 120),Z1905,Z1905⟩,⟨(R u113 Z2732 113),Z6262,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3540,(R Z6862 u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,Z7006,(R u65 Z129 65)⟩,⟨(R Z1257 u26 26),(R Z4882 u72 72),Z7692,(R Z1257 u26 26)⟩,⟨(R u42 Z2156 42),(R Z5887 u82 82),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3063 127),Z6552,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R Z4042 u72 72),(R Z7123 u74 74),Z406⟩,⟨Z1452,Z5035,Z7840,Z1452⟩,⟨(R u42 Z2349 42),Z6063,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3199,Z6682,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R Z4502 u120 120),(R Z7240 u82 82),(R u79 Z647 79)⟩,⟨Z1754,(R (R (R Z5478 u38 38) u87 87) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2569 113),(R Z6166 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R Z6778 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z767 15),(R Z4746 u72 72),Z7423,(R u15 Z767 15)⟩,⟨Z1960,(R (R Z5728 u96 96) u112 112),Z1960,Z1960⟩,⟨Z2787,Z6306,Z2787,Z2787⟩,⟨Z3591,(R (R Z6884 u74 74) u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R Z6913 u82 82),(R u1 Z7 1)⟩,⟨Z937,(R (R (R Z4804 u38 38) u72 72) u87 87),Z7486,Z937⟩,⟨(R Z2027 u104 104),(R (R Z5779 u36 36) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),Z6418,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R (R Z7037 u74 74) u82 82),(R u65 Z221 65)⟩,⟨(R u90 (R (R Z1339 u74 74) u82 82) 90),(R Z4918 u120 120),Z7730,(R u90 (R (R Z1339 u74 74) u82 82) 90)⟩,⟨Z2238,(R Z5984 u68 68),Z2238,Z2238⟩,⟨Z3108,Z6584,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z513 15),(R Z4132 u87 87),(R Z7151 u74 74),(R u15 Z513 15)⟩,⟨Z1503,(R Z5127 u96 96),Z1503,Z1503⟩,⟨Z2401,Z6093,Z2401,Z2401⟩,⟨Z3229,Z6711,Z3229,Z3229⟩⟩,⟨⟨Z694,(R Z4584 u36 36),(R Z7279 u82 82),Z694⟩,⟨Z1809,(R (R Z5608 u36 36) u38 38),Z1809,Z1809⟩,⟨(R u113 Z2635 113),(R Z6210 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3433,(R Z6825 u68 68),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,Z6945,(R u65 Z28 65)⟩,⟨(R Z1046 u22 22),(R Z4848 u72 72),Z7640,(R Z1046 u22 22)⟩,⟨Z2121,(R Z5810 u38 38),Z2121,Z2121⟩,⟨(R u42 Z2977 42),Z6482,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3938 u38 38),(R Z7062 u74 74),(R (R Z271 u22 22) u38 38)⟩,⟨Z1369,Z4994,Z7760,Z1369⟩,⟨Z2277,(R Z6012 u68 68),Z2277,Z2277⟩,⟨(R u63 Z3127 63),Z6612,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4354 u87 87) u112 112),(R Z7177 u82 82),(R u79 Z557 79)⟩,⟨(R u90 Z1545 90),(R (R Z5161 u38 38) u112 112),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2518 49),(R Z6123 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R (R Z6732 u68 68) u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4648,Z7306,(R u15 Z734 15)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5649 u112 112),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R Z2694 u120 120),(R Z6231 u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3495,(R Z6844 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,Z6988,(R u65 Z68 65)⟩,⟨Z1141,(R (R Z4868 u38 38) u72 72),Z7674,Z1141⟩,⟨(R u42 Z2144 42),Z5855,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3030 63),Z6530,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4012 u36 36) u72 72),(R Z7107 u74 74),(R u15 Z317 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5019 u36 36),Z7808,(R (R Z1418 u20 20) u26 26)⟩,⟨Z2327,(R Z6034 u82 82),Z2327,Z2327⟩,⟨Z3175,Z6663,Z3175,Z3175⟩⟩,⟨⟨(R (R Z615 u68 68) u74 74),Z4468,(R Z7217 u82 82),(R (R Z615 u68 68) u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5433 u36 36) u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,(R Z6151 u74 74),Z2541,Z2541⟩,⟨(R u63 Z3271 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4720 u112 112),Z7361,(R u79 Z754 79)⟩,⟨Z1912,(R Z5704 u112 112),Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6276,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3555,(R Z6872 u68 68),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z152,Z3817,Z7015,Z152⟩,⟨(R u90 Z1262 90),(R Z4893 u72 72),Z7696,(R u90 Z1262 90)⟩,⟨Z2191,Z5935,Z2191,Z2191⟩,⟨Z3075,Z6558,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z423 1),Z4050,(R Z7127 u74 74),(R u1 Z423 1)⟩,⟨Z1465,(R Z5047 u112 112),Z7844,Z1465⟩,⟨(R u42 Z2355 42),Z6068,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3209,Z6687,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4518 u38 38) u96 96),(R Z7245 u82 82),(R u79 Z658 79)⟩,⟨Z1761,(R (R Z5499 u87 87) u112 112),Z1761,Z1761⟩,⟨(R u113 Z2575 113),(R Z6172 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3328,(R Z6787 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z811,(R Z4750 u72 72),Z7433,Z811⟩,⟨Z1970,(R Z5741 u96 96),Z1970,Z1970⟩,⟨(R u86 Z2798 86),Z6314,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3598,(R Z6890 u74 74),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,Z6919,(R u1 Z12 1)⟩,⟨(R u84 Z952 84),(R (R Z4811 u72 72) u87 87),Z7585,(R u84 Z952 84)⟩,⟨(R u40 Z2040 40),(R (R Z5784 u36 36) u112 112),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2940 113),Z6436,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R (R Z7043 u74 74) u82 82),(R u65 Z232 65)⟩,⟨Z1344,(R (R Z4963 u87 87) u120 120),Z7738,Z1344⟩,⟨(R u42 Z2243 42),(R Z5991 u68 68),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3112,Z6592,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z525 15),(R Z4146 u96 96),(R Z7161 u74 74),(R u15 Z525 15)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5136,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6098,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6715 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z717,(R (R Z4606 u38 38) u112 112),(R Z7283 u82 82),Z717⟩,⟨Z1814,(R Z5615 u36 36),Z1814,Z1814⟩,⟨Z2658,(R Z6215 u82 82),Z2658,Z2658⟩,⟨Z3451,(R Z6829 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,Z6968,(R u65 Z34 65)⟩,⟨(R u86 Z1059 86),(R (R (R Z4855 u72 72) u96 96) u112 112),Z7647,(R u86 Z1059 86)⟩,⟨(R Z2130 u106 106),(R (R Z5814 u38 38) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z2995 90),Z6494,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z282,(R Z3974 u72 72),(R Z7067 u74 74),Z282⟩,⟨Z1388,(R (R Z5002 u36 36) u96 96),Z7764,Z1388⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6018 u68 68),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u63 Z3138 63),Z6618,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z577,(R Z4368 u87 87),(R Z7183 u82 82),Z577⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5168 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6130 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R (R Z6738 u68 68) u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4684 u120 120),Z7343,(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),(R (R Z5660 u96 96) u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2707 49),Z6244,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,(R Z6851 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,Z6995,(R u1 Z90 1)⟩,⟨(R Z1151 u24 24),(R (R (R Z4873 u38 38) u72 72) u120 120),Z7680,(R Z1151 u24 24)⟩,⟨(R u42 Z2148 42),(R (R Z5863 u112 112) u120 120),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3045 127),Z6538,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4026 u72 72),(R Z7113 u74 74),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1424 90),(R (R Z5025 u38 38) u112 112),Z7816,(R u90 Z1424 90)⟩,⟨Z2339,Z6040,Z2339,Z2339⟩,⟨Z3188,Z6670,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),Z4482,(R Z7229 u82 82),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5450 u87 87) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6156 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4733 u72 72),Z7390,(R u15 Z759 15)⟩,⟨Z1920,(R (R (R Z5713 u36 36) u96 96) u112 112),Z1920,Z1920⟩,⟨Z2753,Z6284,Z2753,Z2753⟩,⟨Z3572,(R Z6876 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3847,Z7025,(R (R Z165 u20 20) u36 36)⟩,⟨(R u90 Z1268 90),(R (R Z4899 u72 72) u112 112),Z7703,(R u90 Z1268 90)⟩,⟨Z2210,(R Z5955 u68 68),Z2210,Z2210⟩,⟨Z3086,Z6562,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),(R Z4084 u36 36),(R Z7132 u74 74),(R u65 Z447 65)⟩,⟨Z1471,(R (R Z5051 u112 112) u120 120),Z7848,Z1471⟩,⟨Z2364,Z6079,Z2364,Z2364⟩,⟨Z3215,Z6692,Z3215,Z3215⟩⟩,⟨⟨Z671,(R (R Z4542 u96 96) u120 120),(R Z7249 u82 82),Z671⟩,⟨Z1785,(R (R Z5505 u87 87) u112 112),Z1785,Z1785⟩,⟨(R u49 Z2596 49),(R Z6186 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3355,(R Z6792 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4758 u36 36) u72 72),Z7441,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1974 u104 104),(R (R Z5749 u96 96) u112 112),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2821 63),Z6336,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3615,(R Z6895 u74 74),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,Z6926,(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4828 u36 36) u72 72),Z7595,(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5788 u36 36),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u113 Z2952 113),Z6446,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R (R Z7048 u74 74) u82 82),(R u65 Z239 65)⟩,⟨Z1351,(R Z4981 u36 36),Z7743,Z1351⟩,⟨Z2249,(R Z5996 u68 68),Z2249,Z2249⟩,⟨Z3117,Z6598,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z539 79),Z4158,(R Z7165 u74 74),(R u79 Z539 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5146 u96 96),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u40 Z2465 40),(R (R Z6103 u74 74) u82 82),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3244 63),(R Z6722 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z721,(R (R Z4612 u38 38) u120 120),(R Z7287 u82 82),Z721⟩,⟨Z1847,(R Z5623 u38 38),Z1847,Z1847⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6220 u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3460,(R Z6835 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,Z6976,(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z4859 u36 36) u38 38) u72 72),Z7651,(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2135,(R Z5828 u112 112),Z2135,Z2135⟩,⟨(R u90 Z3006 90),Z6510,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u86 Z292 86),(R Z3980 u72 72),(R Z7074 u74 74),(R u86 Z292 86)⟩,⟨Z1393,(R (R Z5008 u96 96) u112 112),Z7768,Z1393⟩,⟨Z2295,(R Z6023 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z6623,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z585,(R Z4436 u38 38),(R Z7190 u82 82),Z585⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5184 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6136 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R (R Z6743 u68 68) u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4696 u112 112),Z7350,(R u79 Z746 79)⟩,⟨Z1897,(R Z5670 u36 36),Z1897,Z1897⟩,⟨(R u49 Z2718 49),Z6254,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3522,(R Z6858 u68 68),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,Z6999,(R u1 Z104 1)⟩,⟨Z1235,(R Z4878 u72 72),Z7685,Z1235⟩,⟨(R u42 Z2152 42),(R (R Z5869 u112 112) u120 120),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3056 127),Z6547,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4034 u72 72) u112 112),(R Z7117 u74 74),(R u40 Z366 40)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5031,Z7836,(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2344,Z6054,Z2344,Z2344⟩,⟨Z3195,Z6676,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),Z4494,(R Z7236 u82 82),(R u15 Z634 15)⟩,⟨Z1712,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2549 49),(R Z6161 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,(R Z6767 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4741 u36 36) u72 72),Z7396,(R u15 Z763 15)⟩,⟨Z1956,(R (R (R Z5721 u38 38) u96 96) u112 112),Z1956,Z1956⟩,⟨(R (R Z2776 u22 22) u38 38),Z6291,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3579,(R Z6880 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3860,Z7029,(R u1 Z195 1)⟩,⟨Z1287,Z4908,Z7719,Z1287⟩,⟨Z2218,(R (R Z5960 u68 68) u74 74),Z2218,Z2218⟩,⟨Z3093,Z6567,Z3093,Z3093⟩⟩,⟨⟨(R Z455 u74 74),Z4104,(R Z7136 u74 74),(R Z455 u74 74)⟩,⟨Z1491,Z5056,Z1491,Z1491⟩,⟨Z2383,Z6084,Z2383,Z2383⟩,⟨Z3221,Z6702,Z3221,Z3221⟩⟩,⟨⟨Z683,(R (R Z4556 u36 36) u38 38),(R Z7254 u82 82),Z683⟩,⟨(R Z1789 u36 36),(R Z5594 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2610 49),(R Z6195 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R Z6815 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4764 u72 72) u112 112),Z7451,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u40 Z1978 40),(R (R (R Z5757 u36 36) u38 38) u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6342,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3620,(R Z6899 u74 74),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R Z6908 u82 82),(R u1 Z4 1)⟩,⟨Z917,(R (R Z4801 u72 72) u87 87),Z7481,Z917⟩,⟨Z2022,(R (R Z5775 u36 36) u112 112),Z2022,Z2022⟩,⟨(R Z2881 u24 24),Z6412,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z211 1),Z3868,Z7034,(R u1 Z211 1)⟩,⟨(R u90 (R (R Z1335 u74 74) u82 82) 90),Z4913,Z7726,(R u90 (R (R Z1335 u74 74) u82 82) 90)⟩,⟨Z2230,(R Z5968 u68 68),Z2230,Z2230⟩,⟨Z3099,Z6580,Z3099,Z3099⟩⟩,⟨⟨(R u42 Z474 42),Z4114,(R Z7147 u74 74),(R u42 Z474 42)⟩,⟨Z1497,(R Z5116 u96 96),Z1497,Z1497⟩,⟨(R (R Z2397 u106 106) u112 112),Z6090,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3226,Z6707,Z3226,Z3226⟩⟩,⟨⟨Z691,(R (R Z4574 u36 36) u112 112),(R Z7263 u82 82),Z691⟩,⟨Z1800,(R (R Z5604 u96 96) u112 112),Z1800,Z1800⟩,⟨(R u113 Z2632 113),(R Z6202 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R Z6821 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,Z6934,(R u65 Z25 65)⟩,⟨Z1038,(R (R Z4839 u36 36) u72 72),Z7634,Z1038⟩,⟨Z2095,(R (R Z5804 u38 38) u120 120),Z2095,Z2095⟩,⟨Z2961,Z6474,Z2961,Z2961⟩⟩,⟨⟨(R Z268 u22 22),(R Z3914 u87 87),(R Z7056 u74 74),(R Z268 u22 22)⟩,⟨Z1363,(R Z4988 u120 120),Z7757,Z1363⟩,⟨Z2261,(R Z6008 u68 68),Z2261,Z2261⟩,⟨Z3122,Z6608,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z551 79),(R Z4176 u112 112),(R Z7170 u74 74),(R u79 Z551 79)⟩,⟨Z1536,(R Z5155 u36 36),Z1536,Z1536⟩,⟨(R u49 Z2514 49),(R Z6112 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),(R Z6729 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4636 u112 112),(R Z7292 u82 82),(R u15 Z730 15)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5643 u112 112),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u84 Z2688 84),(R Z6227 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3489,(R Z6840 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,Z6981,(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z4865 u36 36) u72 72) u120 120),Z7665,(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2141 42),(R Z5835 u120 120),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3023 63),Z6523,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4004 u72 72),(R Z7081 u74 74),(R u15 Z305 15)⟩,⟨Z1413,(R Z5015 u36 36),Z7794,Z1413⟩,⟨Z2318,(R Z6030 u74 74),Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6658,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R Z4456 u112 112),(R Z7198 u82 82),(R (R Z612 u68 68) u74 74)⟩,⟨(R Z1630 u24 24),(R Z5191 u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2537 113),(R Z6147 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R (R Z6748 u68 68) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4714 u112 112),Z7357,(R u79 Z751 79)⟩,⟨Z1906,(R Z5694 u112 112),Z1906,Z1906⟩,⟨(R u113 Z2733 113),Z6270,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3542,(R Z6869 u68 68),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,Z7007,(R u65 Z130 65)⟩,⟨(R Z1259 u26 26),(R (R Z4890 u72 72) u112 112),Z7693,(R Z1259 u26 26)⟩,⟨(R u42 Z2157 42),Z5891,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3068,Z6554,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R Z4044 u72 72),(R Z7124 u74 74),(R u1 Z414 1)⟩,⟨Z1454,(R Z5043 u112 112),Z7841,Z1454⟩,⟨Z2351,Z6064,Z2351,Z2351⟩,⟨Z3200,Z6683,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R Z4504 u120 120),(R Z7242 u82 82),(R u79 Z648 79)⟩,⟨Z1757,(R (R Z5485 u87 87) u120 120),Z1757,Z1757⟩,⟨(R u113 Z2570 113),(R Z6167 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,(R Z6781 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4747 u72 72) u112 112),Z7424,(R u15 Z768 15)⟩,⟨Z1967,(R (R Z5729 u96 96) u120 120),Z1967,Z1967⟩,⟨(R u86 Z2788 86),Z6310,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3594,(R Z6885 u74 74),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R Z6914 u82 82),(R u1 Z8 1)⟩,⟨(R Z940 u20 20),(R (R Z4807 u72 72) u87 87),Z7487,(R Z940 u20 20)⟩,⟨(R Z2028 u104 104),(R (R Z5780 u36 36) u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2927 49),Z6426,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3876,(R (R Z7038 u74 74) u82 82),(R u65 Z225 65)⟩,⟨(R u90 (R (R Z1340 u74 74) u82 82) 90),Z4919,Z7731,(R u90 (R (R Z1340 u74 74) u82 82) 90)⟩,⟨Z2240,(R Z5986 u68 68),Z2240,Z2240⟩,⟨Z3109,Z6587,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z518 15),Z4140,(R Z7158 u74 74),(R u15 Z518 15)⟩,⟨Z1504,(R Z5128 u36 36),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6094,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z6712,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z695,(R Z4588 u36 36),(R Z7280 u82 82),Z695⟩,⟨Z1811,(R Z5612 u36 36),Z1811,Z1811⟩,⟨(R u113 Z2636 113),(R Z6211 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,(R Z6826 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,Z6959,(R u65 Z29 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z4849 u36 36) u72 72) u96 96),Z7641,(R Z1048 u22 22)⟩,⟨Z2122,(R (R (R Z5811 u38 38) u112 112) u120 120),Z2122,Z2122⟩,⟨(R u42 Z2979 42),Z6484,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z3939 u38 38),(R Z7063 u74 74),(R (R Z272 u22 22) u38 38)⟩,⟨Z1371,(R Z4998 u112 112),Z7761,Z1371⟩,⟨Z2278,(R Z6014 u68 68),Z2278,Z2278⟩,⟨(R u63 Z3128 63),Z6614,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z565,(R (R Z4356 u87 87) u112 112),(R Z7178 u82 82),Z565⟩,⟨(R u86 Z1546 86),(R (R Z5162 u38 38) u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2521 49),(R Z6124 u74 74),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3255 127),(R (R Z6733 u68 68) u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4678 u112 112),Z7321,(R u15 Z735 15)⟩,⟨Z1871,(R Z5650 u120 120),Z1871,Z1871⟩,⟨Z2700,(R Z6232 u82 82),Z2700,Z2700⟩,⟨Z3496,(R Z6845 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),Z3765,Z6989,(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨Z1142,(R (R Z4870 u38 38) u72 72),Z7675,Z1142⟩,⟨(R u42 Z2145 42),(R (R Z5857 u112 112) u120 120),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3031 63),Z6534,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4014 u38 38) u72 72),(R Z7108 u74 74),(R u15 Z320 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5020 u36 36),Z7809,(R (R Z1420 u20 20) u26 26)⟩,⟨Z2329,(R Z6035 u82 82),Z2329,Z2329⟩,⟨Z3177,Z6664,Z3177,Z3177⟩⟩,⟨⟨(R Z616 u68 68),(R Z4476 u36 36),(R Z7222 u82 82),(R Z616 u68 68)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5439 u87 87) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6152 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),(R (R Z6755 u68 68) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4724 u120 120),Z7365,(R u79 Z755 79)⟩,⟨Z1913,(R Z5706 u120 120),Z1913,Z1913⟩,⟨(R u113 Z2744 113),Z6278,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3557,(R Z6873 u68 68),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3823,Z7022,(R Z162 u20 20)⟩,⟨(R u90 Z1264 90),(R (R Z4894 u72 72) u112 112),Z7699,(R u90 Z1264 90)⟩,⟨Z2197,Z5938,Z2197,Z2197⟩,⟨Z3080,Z6559,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z424 1),Z4070,(R Z7128 u74 74),(R u1 Z424 1)⟩,⟨Z1467,(R Z5048 u120 120),Z7845,Z1467⟩,⟨Z2358,Z6070,Z2358,Z2358⟩,⟨Z3210,Z6688,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z659 79),(R Z4530 u96 96),(R Z7246 u82 82),(R u79 Z659 79)⟩,⟨(R Z1762 u106 106),(R (R Z5500 u87 87) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2593 u82 82),(R Z6174 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3351,(R Z6788 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4753 u72 72) u87 87),Z7436,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1971 u104 104),(R (R Z5743 u96 96) u112 112),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u86 Z2799 86),Z6318,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3602,(R Z6891 u74 74),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,Z6921,(R u1 Z16 1)⟩,⟨(R u84 Z953 84),(R (R Z4812 u72 72) u87 87),Z7586,(R u84 Z953 84)⟩,⟨(R u40 Z2050 40),(R (R Z5785 u36 36) u112 112),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2943 113),Z6438,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R (R Z7044 u74 74) u82 82),(R u65 Z233 65)⟩,⟨Z1345,(R Z4964 u87 87),Z7739,Z1345⟩,⟨(R u42 Z2245 42),(R Z5992 u68 68),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3113,Z6594,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z529 15),(R Z4147 u96 96),(R Z7162 u74 74),(R u15 Z529 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5138 u36 36) u96 96),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6099,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),(R Z6719 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4608 u38 38) u112 112),(R Z7284 u82 82),(R Z718 u74 74)⟩,⟨Z1815,(R Z5616 u36 36),Z1815,Z1815⟩,⟨(R Z2668 u36 36),(R Z6216 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3452,(R Z6831 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3729,Z6969,Z35⟩,⟨(R Z1075 u87 87),(R (R (R Z4856 u72 72) u96 96) u120 120),Z7648,(R Z1075 u87 87)⟩,⟨(R Z2131 u106 106),(R (R Z5815 u38 38) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u90 Z2998 90),Z6495,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u86 Z283 86),(R Z3976 u72 72),(R Z7070 u74 74),(R u86 Z283 86)⟩,⟨Z1389,(R (R Z5003 u38 38) u96 96),Z7765,Z1389⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6019 u68 68),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3139 63),Z6619,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z579,Z4422,(R Z7185 u82 82),Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5169 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6131 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R (R Z6739 u68 68) u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4688,Z7344,(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),(R Z5661 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2712 49),Z6246,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3506,(R Z6852 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,Z6996,(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),(R (R Z4874 u38 38) u72 72),Z7681,(R Z1153 u24 24)⟩,⟨(R u42 Z2149 42),(R Z5864 u112 112),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3049 127),Z6539,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4028 u72 72),(R Z7114 u74 74),(R u40 Z357 40)⟩,⟨(R u84 Z1428 84),(R (R Z5026 u38 38) u120 120),Z7817,(R u84 Z1428 84)⟩,⟨Z2340,Z6042,Z2340,Z2340⟩,⟨Z3190,Z6672,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z622 15),Z4484,(R Z7233 u82 82),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5451 u87 87) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6158 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z6761 u68 68) u82 82),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4738 u72 72),Z7391,(R u15 Z760 15)⟩,⟨Z1922,(R (R (R Z5714 u36 36) u96 96) u120 120),Z1922,Z1922⟩,⟨Z2764,Z6286,Z2764,Z2764⟩,⟨Z3575,(R Z6877 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3854,Z7026,(R (R Z166 u20 20) u36 36)⟩,⟨(R u90 Z1271 90),(R (R Z4900 u72 72) u112 112),Z7708,(R u90 Z1271 90)⟩,⟨Z2212,(R Z5956 u68 68),Z2212,Z2212⟩,⟨Z3087,Z6563,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z449 65),(R Z4086 u38 38),(R Z7133 u74 74),(R u65 Z449 65)⟩,⟨Z1478,(R Z5052 u112 112),Z7849,Z1478⟩,⟨(R u42 Z2367 42),Z6080,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3216,Z6695,Z3216,Z3216⟩⟩,⟨⟨Z676,(R (R Z4544 u96 96) u120 120),(R Z7251 u82 82),Z676⟩,⟨(R Z1786 u36 36),(R (R Z5506 u87 87) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),(R Z6188 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R Z6807 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4759 u38 38) u72 72),Z7444,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1975,(R (R Z5750 u96 96) u120 120),Z1975,Z1975⟩,⟨(R u63 Z2826 63),Z6338,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3616,(R Z6896 u74 74),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,Z6928,(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4829 u38 38) u72 72),Z7609,(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2083,(R Z5790 u38 38),Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6454,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,Z3885,(R (R Z7049 u74 74) u82 82),Z244⟩,⟨Z1355,(R Z4982 u38 38),Z7747,Z1355⟩,⟨Z2252,(R Z5998 u68 68),Z2252,Z2252⟩,⟨Z3118,Z6599,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z543 79),Z4168,(R Z7166 u74 74),(R u79 Z543 79)⟩,⟨(R u90 Z1532 90),(R Z5147 u96 96),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2477,(R (R Z6104 u74 74) u82 82),Z2477,Z2477⟩,⟨(R u63 Z3247 63),(R Z6725 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4620 u38 38),(R Z7288 u82 82),(R Z722 u74 74)⟩,⟨Z1852,(R Z5628 u112 112),Z1852,Z1852⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6222 u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3462,(R Z6836 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,Z6977,(R u1 Z39 1)⟩,⟨(R u86 Z1110 86),(R (R Z4860 u36 36) u72 72),Z7654,(R u86 Z1110 86)⟩,⟨(R u42 Z2137 42),(R Z5829 u120 120),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u90 Z3009 90),Z6514,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z3990 u72 72) u87 87),(R Z7076 u74 74),(R u86 Z293 86)⟩,⟨Z1394,(R (R Z5009 u96 96) u120 120),Z7783,Z1394⟩,⟨Z2300,(R Z6024 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z6628,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z587,Z4440,(R Z7191 u82 82),Z587⟩,⟨Z1619,Z5186,Z1619,Z1619⟩,⟨(R u113 Z2531 113),(R Z6138 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R (R Z6744 u68 68) u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z747 79),(R Z4700 u120 120),Z7351,(R u79 Z747 79)⟩,⟨Z1899,(R (R Z5676 u38 38) u112 112),Z1899,Z1899⟩,⟨(R u49 Z2719 49),Z6256,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,(R Z6859 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,Z7000,(R u65 Z126 65)⟩,⟨Z1247,(R (R Z4879 u72 72) u112 112),Z7686,Z1247⟩,⟨(R u42 Z2153 42),(R (R Z5870 u112 112) u120 120),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3057 127),Z6548,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u40 Z368 40),(R (R Z4036 u72 72) u112 112),(R Z7118 u74 74),(R u40 Z368 40)⟩,⟨(R u90 Z1436 90),(R Z5032 u112 112),Z7837,(R u90 Z1436 90)⟩,⟨Z2345,Z6056,Z2345,Z2345⟩,⟨Z3196,Z6678,Z3196,Z3196⟩⟩,⟨⟨Z643,Z4496,(R Z7237 u82 82),Z643⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5469 u36 36) u87 87) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2550 49),(R Z6162 u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R Z6769 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4742 u38 38) u72 72),Z7397,(R u15 Z764 15)⟩,⟨Z1957,(R (R (R Z5722 u38 38) u96 96) u120 120),Z1957,Z1957⟩,⟨(R (R Z2777 u22 22) u38 38),Z6292,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3582,(R Z6881 u68 68),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3861,Z7030,(R u1 Z199 1)⟩,⟨(R u90 Z1315 90),Z4909,Z7722,(R u90 Z1315 90)⟩,⟨Z2219,(R (R Z5962 u68 68) u82 82),Z2219,Z2219⟩,⟨Z3094,Z6568,Z3094,Z3094⟩⟩,⟨⟨Z460,(R Z4106 u112 112),(R Z7141 u74 74),Z460⟩,⟨Z1492,(R (R Z5091 u87 87) u96 96),Z1492,Z1492⟩,⟨Z2384,Z6086,Z2384,Z2384⟩,⟨Z3222,Z6703,Z3222,Z3222⟩⟩,⟨⟨Z685,(R Z4560 u36 36),(R Z7255 u82 82),Z685⟩,⟨Z1796,(R Z5595 u120 120),Z1796,Z1796⟩,⟨(R u113 Z2621 113),(R Z6196 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,(R Z6816 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4765 u72 72) u120 120),Z7474,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u40 Z1980 40),(R (R (R Z5758 u36 36) u38 38) u120 120),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u40 Z2862 40),Z6343,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3632,(R Z6900 u74 74),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R Z6911 u82 82),(R u1 Z5 1)⟩,⟨Z934,(R (R (R Z4802 u72 72) u87 87) u96 96),Z7482,Z934⟩,⟨(R Z2024 u104 104),(R (R Z5776 u36 36) u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z6414,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z212 1),Z3873,Z7035,(R u1 Z212 1)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z4916,Z7727,(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2236,(R Z5970 u68 68),Z2236,Z2236⟩,⟨Z3100,Z6582,Z3100,Z3100⟩⟩,⟨⟨(R Z480 u26 26),Z4116,(R Z7149 u74 74),(R Z480 u26 26)⟩,⟨Z1499,(R Z5117 u36 36),Z1499,Z1499⟩,⟨(R Z2399 u106 106),Z6091,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3227,Z6708,Z3227,Z3227⟩⟩,⟨⟨Z692,(R (R Z4576 u36 36) u112 112),(R Z7267 u82 82),Z692⟩,⟨Z1801,(R (R Z5605 u96 96) u120 120),Z1801,Z1801⟩,⟨(R u113 Z2633 113),(R Z6203 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,(R Z6823 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3697,Z6943,(R u65 Z26 65)⟩,⟨(R Z1044 u22 22),(R (R Z4840 u38 38) u72 72),Z7638,(R Z1044 u22 22)⟩,⟨Z2102,(R Z5805 u38 38),Z2102,Z2102⟩,⟨Z2965,Z6476,Z2965,Z2965⟩⟩,⟨⟨(R Z269 u38 38),Z3926,(R Z7057 u74 74),(R Z269 u38 38)⟩,⟨Z1364,(R Z4991 u96 96),Z7758,Z1364⟩,⟨(R Z2267 u36 36),(R Z6010 u68 68),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3123,Z6610,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z555 79),(R Z4178 u120 120),(R Z7171 u74 74),(R u79 Z555 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5156 u36 36),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2515 49),(R Z6120 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R Z6730 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4637 u120 120),Z7296,(R u15 Z731 15)⟩,⟨(R Z1868 u68 68),(R (R Z5647 u112 112) u120 120),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u84 Z2689 84),(R Z6228 u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3491,(R Z6842 u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z6982,(R u1 Z44 1)⟩,⟨(R u86 Z1122 86),(R (R Z4866 u36 36) u72 72),Z7666,(R u86 Z1122 86)⟩,⟨(R u42 Z2142 42),(R Z5836 u120 120),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3024 63),Z6524,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4006 u72 72) u96 96),(R Z7104 u74 74),(R u15 Z308 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5017 u36 36) u112 112),Z7803,(R (R Z1415 u20 20) u26 26)⟩,⟨Z2319,(R Z6031 u74 74),Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6660,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),(R Z4458 u120 120),(R Z7201 u82 82),(R (R Z613 u68 68) u74 74)⟩,⟨(R Z1631 u24 24),Z5192,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2538 113),(R Z6148 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R (R Z6752 u68 68) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4716 u112 112),Z7359,(R u79 Z752 79)⟩,⟨Z1907,(R Z5698 u112 112),Z1907,Z1907⟩,⟨(R u113 Z2738 113),Z6272,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3543,(R Z6870 u68 68),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3814,Z7008,(R Z139 u68 68)⟩,⟨(R Z1260 u26 26),(R (R Z4891 u72 72) u120 120),Z7694,(R Z1260 u26 26)⟩,⟨(R u42 Z2159 42),Z5915,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3071,Z6555,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4046 u72 72),(R Z7125 u74 74),(R u1 Z415 1)⟩,⟨Z1456,(R Z5044 u120 120),Z7842,Z1456⟩,⟨Z2352,Z6066,Z2352,Z2352⟩,⟨Z3201,Z6684,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),Z4506,(R Z7243 u82 82),(R u79 Z656 79)⟩,⟨(R Z1759 u106 106),(R (R Z5495 u87 87) u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2572 113),(R Z6168 u74 74),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,(R Z6782 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4748 u72 72) u120 120),Z7428,(R u79 Z785 79)⟩,⟨Z1968,(R Z5730 u96 96),Z1968,Z1968⟩,⟨(R u86 Z2789 86),Z6311,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3595,(R Z6886 u74 74),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R Z6915 u82 82),(R u1 Z9 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4809 u72 72) u87 87) u112 112),Z7567,(R Z941 u20 20)⟩,⟨(R u40 Z2038 40),(R Z5781 u36 36),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2930 49),Z6430,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R (R Z7041 u74 74) u82 82),(R u65 Z226 65)⟩,⟨Z1341,Z4920,Z7736,Z1341⟩,⟨Z2241,(R Z5989 u68 68),Z2241,Z2241⟩,⟨Z3110,Z6588,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z519 15),Z4142,(R Z7159 u74 74),(R u15 Z519 15)⟩,⟨Z1510,(R Z5134 u112 112),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6095,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z6713 u68 68) u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z706,(R Z4600 u38 38),(R Z7281 u82 82),Z706⟩,⟨Z1812,(R (R Z5613 u36 36) u112 112),Z1812,Z1812⟩,⟨Z2645,(R Z6212 u82 82),Z2645,Z2645⟩,⟨Z3437,(R Z6827 u68 68),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,Z6960,(R u65 Z30 65)⟩,⟨(R u86 Z1057 86),(R (R (R Z4850 u38 38) u72 72) u96 96),Z7643,(R u86 Z1057 86)⟩,⟨Z2125,(R (R Z5812 u38 38) u112 112),Z2125,Z2125⟩,⟨(R Z2987 u26 26),Z6491,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z3959 u112 112),(R Z7064 u74 74),(R (R Z273 u22 22) u38 38)⟩,⟨Z1381,Z5000,Z7762,Z1381⟩,⟨Z2288,(R Z6015 u68 68),Z2288,Z2288⟩,⟨(R u63 Z3136 63),Z6615,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z567,(R (R Z4358 u87 87) u120 120),(R Z7179 u82 82),Z567⟩,⟨Z1553,(R Z5164 u38 38),Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z6126 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),(R (R Z6736 u68 68) u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4680 u112 112),Z7332,(R u15 Z737 15)⟩,⟨Z1886,(R (R Z5653 u36 36) u96 96),Z1886,Z1886⟩,⟨(R u49 Z2705 49),Z6234,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3498,(R Z6846 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z6990,Z88⟩,⟨Z1145,(R (R Z4871 u38 38) u72 72),Z7678,Z1145⟩,⟨(R u42 Z2146 42),(R Z5858 u112 112),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3036 63),Z6535,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4016 u38 38) u72 72),(R Z7109 u74 74),(R u79 Z341 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5023 u38 38),Z7810,(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2330,(R Z6036 u82 82),Z2330,Z2330⟩,⟨Z3182,Z6666,Z3182,Z3182⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R Z4478 u38 38),(R Z7227 u82 82),(R (R Z617 u68 68) u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5440 u87 87) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6154 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),(R (R Z6758 u68 68) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4726 u120 120),Z7368,(R u79 Z757 79)⟩,⟨Z1918,Z5707,Z1918,Z1918⟩,⟨(R u113 Z2745 113),Z6280,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3559,(R Z6874 u68 68),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3830,Z7023,(R Z163 u36 36)⟩,⟨(R u90 Z1265 90),(R (R Z4895 u72 72) u120 120),Z7701,(R u90 Z1265 90)⟩,⟨Z2203,Z5942,Z2203,Z2203⟩,⟨Z3082,Z6560,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z426 1),Z4076,(R Z7129 u74 74),(R u1 Z426 1)⟩,⟨Z1468,Z5049,Z7846,Z1468⟩,⟨(R u42 Z2360 42),Z6071,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3211,Z6690,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4538 u96 96) u112 112),(R Z7247 u82 82),(R u79 Z660 79)⟩,⟨(R Z1763 u106 106),(R (R (R Z5503 u87 87) u112 112) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2594,(R Z6176 u82 82),Z2594,Z2594⟩,⟨Z3352,(R Z6790 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4756 u72 72),Z7439,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1972 u104 104),(R (R (R Z5747 u96 96) u112 112) u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2800 u120 120),Z6326,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3613,(R Z6892 u74 74),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,Z6922,(R u1 Z18 1)⟩,⟨(R Z969 u87 87),(R Z4826 u72 72),Z7592,(R Z969 u87 87)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z5786 u36 36) u120 120),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u113 Z2946 113),Z6440,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,(R (R Z7045 u74 74) u82 82),(R u65 Z237 65)⟩,⟨Z1349,Z4979,Z7740,Z1349⟩,⟨(R u42 Z2246 42),(R Z5994 u68 68),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3114,Z6595,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z530 15),(R Z4154 u38 38),(R Z7163 u74 74),(R u15 Z530 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5144 u96 96) u112 112),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6100,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6720 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4610 u38 38) u120 120),(R Z7285 u82 82),(R Z719 u74 74)⟩,⟨Z1817,(R (R Z5621 u38 38) u112 112),Z1817,Z1817⟩,⟨(R Z2669 u20 20),(R Z6218 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3456,(R Z6833 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,Z6971,(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4857 u72 72) u96 96),Z7649,(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2133 u106 106),(R Z5824 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3002,Z6496,Z3002,Z3002⟩⟩,⟨⟨(R u86 Z290 86),(R Z3978 u72 72),(R Z7071 u74 74),(R u86 Z290 86)⟩,⟨Z1390,(R Z5004 u96 96),Z7766,Z1390⟩,⟨(R Z2292 u106 106),(R Z6020 u68 68),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3140 63),Z6620,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z580,Z4424,(R Z7186 u82 82),Z580⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5179 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6132 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R (R Z6740 u68 68) u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4692,Z7345,(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),(R (R Z5668 u36 36) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2713 49),Z6248,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3517,(R Z6855 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,Z6997,(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),(R (R Z4875 u38 38) u72 72),Z7682,(R Z1154 u24 24)⟩,⟨(R u42 Z2150 42),(R Z5865 u112 112),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3050 127),Z6540,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4030 u72 72),(R Z7115 u74 74),(R u40 Z360 40)⟩,⟨(R u84 Z1429 84),(R Z5027 u38 38),Z7833,(R u84 Z1429 84)⟩,⟨Z2342,Z6043,Z2342,Z2342⟩,⟨Z3192,Z6674,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z630 15),Z4490,(R Z7234 u82 82),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5452 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6159 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R (R Z6762 u68 68) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z761 15),(R Z4739 u72 72),Z7392,(R u15 Z761 15)⟩,⟨Z1923,(R (R Z5715 u36 36) u96 96),Z1923,Z1923⟩,⟨(R Z2774 u38 38),Z6288,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3577,(R Z6878 u68 68),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3858,Z7027,(R (R Z167 u20 20) u36 36)⟩,⟨Z1277,(R (R Z4901 u72 72) u120 120),Z7709,Z1277⟩,⟨Z2214,(R (R Z5958 u68 68) u74 74),Z2214,Z2214⟩,⟨Z3091,Z6564,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z450 65),(R Z4088 u38 38),(R Z7134 u74 74),(R u65 Z450 65)⟩,⟨Z1479,(R Z5053 u112 112),Z7850,Z1479⟩,⟨(R Z2372 u38 38),Z6082,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3217,Z6696,Z3217,Z3217⟩⟩,⟨⟨Z677,(R Z4546 u96 96),(R Z7252 u82 82),Z677⟩,⟨(R Z1787 u36 36),(R (R Z5507 u87 87) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6190 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,(R Z6808 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4760 u72 72),Z7448,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1976 u104 104),(R (R Z5751 u96 96) u120 120),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2846 127),Z6339,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3618,(R Z6897 u74 74),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z6929,(R u65 Z22 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R Z4834 u72 72) u112 112),Z7625,(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u42 Z2084 42),(R (R Z5792 u38 38) u112 112),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2955 113),Z6456,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,Z3886,(R (R Z7050 u74 74) u82 82),Z247⟩,⟨Z1356,Z4983,Z7754,Z1356⟩,⟨(R u42 Z2254 42),(R Z6000 u68 68),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3119,Z6600,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z544 79),Z4170,(R Z7167 u74 74),(R u79 Z544 79)⟩,⟨(R u90 Z1533 90),(R Z5149 u36 36),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2509 49),(R Z6106 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R Z6726 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z723 u74 74),Z4628,(R Z7289 u82 82),(R Z723 u74 74)⟩,⟨Z1858,Z5630,Z1858,Z1858⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6223 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3463,(R Z6837 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,Z6978,(R u1 Z40 1)⟩,⟨(R u86 Z1112 86),(R (R Z4862 u36 36) u72 72),Z7655,(R u86 Z1112 86)⟩,⟨(R u42 Z2138 42),(R (R Z5832 u112 112) u120 120),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3012 u106 106),Z6518,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z295 u72 72),(R Z3998 u72 72),(R Z7077 u74 74),(R Z295 u72 72)⟩,⟨Z1400,(R Z5010 u96 96),Z7786,Z1400⟩,⟨Z2312,(R Z6026 u68 68),Z2312,Z2312⟩,⟨(R u127 Z3154 127),Z6654,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z588,Z4448,(R Z7192 u82 82),Z588⟩,⟨(R Z1627 u24 24),(R (R Z5187 u112 112) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2532 113),(R Z6139 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R (R Z6745 u68 68) u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4708,Z7352,(R u79 Z748 79)⟩,⟨Z1900,(R (R Z5677 u38 38) u120 120),Z1900,Z1900⟩,⟨(R u113 Z2727 113),Z6258,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3536,(R Z6860 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,Z7004,(R u65 Z127 65)⟩,⟨Z1248,(R (R Z4880 u72 72) u120 120),Z7688,Z1248⟩,⟨(R u42 Z2154 42),(R Z5872 u120 120),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3061 127),Z6550,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z4038 u72 72) u120 120),(R Z7119 u74 74),(R u40 Z371 40)⟩,⟨(R u84 Z1440 84),(R Z5033 u120 120),Z7838,(R u84 Z1440 84)⟩,⟨Z2347,Z6058,Z2347,Z2347⟩,⟨Z3197,Z6679,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R Z4498 u112 112),(R Z7238 u82 82),(R u79 Z645 79)⟩,⟨Z1750,(R (R Z5471 u36 36) u87 87),Z1750,Z1750⟩,⟨(R u49 Z2551 49),(R Z6163 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3321,(R Z6774 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z765 15),(R Z4743 u72 72),Z7412,(R u15 Z765 15)⟩,⟨Z1958,(R (R Z5723 u38 38) u96 96),Z1958,Z1958⟩,⟨(R (R Z2778 u22 22) u38 38),Z6298,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3585,(R Z6882 u68 68),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3863,Z7031,(R u1 Z200 1)⟩,⟨(R u90 Z1318 90),(R Z4910 u96 96),Z7723,(R u90 Z1318 90)⟩,⟨Z2223,(R (R Z5963 u68 68) u82 82),Z2223,Z2223⟩,⟨Z3095,Z6570,Z3095,Z3095⟩⟩,⟨⟨(R u42 Z463 42),(R Z4108 u112 112),(R Z7143 u74 74),(R u42 Z463 42)⟩,⟨Z1494,(R (R Z5098 u87 87) u112 112),Z1494,Z1494⟩,⟨Z2394,Z6087,Z2394,Z2394⟩,⟨Z3223,Z6704,Z3223,Z3223⟩⟩,⟨⟨Z688,(R Z4568 u36 36),(R Z7256 u82 82),Z688⟩,⟨Z1797,(R (R Z5598 u36 36) u96 96),Z1797,Z1797⟩,⟨(R u113 Z2622 113),(R Z6198 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,(R Z6818 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4766 u72 72),Z7475,(R (R Z887 u20 20) u22 22)⟩,⟨Z2015,(R (R Z5759 u36 36) u38 38),Z2015,Z2015⟩,⟨(R u40 Z2871 40),Z6346,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3633,(R Z6905 u82 82),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z6912 u82 82),(R u1 Z6 1)⟩,⟨Z935,(R (R (R Z4803 u36 36) u72 72) u87 87),Z7485,Z935⟩,⟨(R Z2025 u104 104),(R Z5777 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),Z6416,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3874,Z7036,(R u1 Z213 1)⟩,⟨(R u90 (R (R Z1338 u74 74) u82 82) 90),(R Z4917 u112 112),Z7728,(R u90 (R (R Z1338 u74 74) u82 82) 90)⟩,⟨Z2237,(R Z5978 u68 68),Z2237,Z2237⟩,⟨Z3107,Z6583,Z3107,Z3107⟩⟩,⟨⟨Z512,Z4120,(R Z7150 u74 74),Z512⟩,⟨Z1500,Z5125,Z1500,Z1500⟩,⟨(R (R Z2400 u106 106) u112 112),Z6092,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3228,Z6710,Z3228,Z3228⟩⟩,⟨⟨Z693,(R (R Z4580 u36 36) u120 120),(R Z7278 u82 82),Z693⟩,⟨Z1808,(R Z5607 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R Z6204 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,(R Z6824 u68 68),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3701,Z6944,(R u65 Z27 65)⟩,⟨(R Z1045 u22 22),(R (R Z4845 u72 72) u112 112),Z7639,(R Z1045 u22 22)⟩,⟨Z2109,(R (R Z5807 u38 38) u112 112),Z2109,Z2109⟩,⟨(R u42 Z2968 42),Z6480,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3934 u36 36),(R Z7058 u74 74),(R (R Z270 u22 22) u38 38)⟩,⟨Z1366,(R Z4992 u36 36),Z7759,Z1366⟩,⟨Z2276,(R Z6011 u68 68),Z2276,Z2276⟩,⟨Z3124,Z6611,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4188,(R Z7172 u74 74),(R u79 Z556 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5160 u38 38),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2517 49),(R Z6122 u74 74),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z6731 u68 68) u74 74) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4640 u120 120),Z7301,(R u15 Z732 15)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5648 u112 112),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u84 Z2693 84),(R Z6230 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3493,(R Z6843 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,Z6987,(R u1 Z45 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4867 u36 36) u72 72),Z7673,(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 Z2143 42),(R Z5853 u112 112),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3025 63),Z6526,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4008 u72 72) u96 96),(R Z7105 u74 74),(R u15 Z314 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5018 u36 36) u120 120),Z7807,(R (R Z1416 u20 20) u26 26)⟩,⟨Z2326,(R Z6032 u74 74),Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6662,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z614 u74 74),(R Z4460 u120 120),(R Z7216 u82 82),(R Z614 u74 74)⟩,⟨Z1659,(R Z5431 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2540 113),(R Z6150 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),(R (R Z6753 u68 68) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4718 u112 112),Z7360,(R u79 Z753 79)⟩,⟨Z1911,(R (R Z5702 u112 112) u120 120),Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6274,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,(R Z6871 u68 68),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z146,Z3816,Z7013,Z146⟩,⟨Z1261,(R Z4892 u72 72),Z7695,Z1261⟩,⟨Z2189,Z5918,Z2189,Z2189⟩,⟨Z3073,Z6556,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z420 1),(R Z4048 u72 72),(R Z7126 u74 74),(R u1 Z420 1)⟩,⟨Z1464,Z5045,Z7843,Z1464⟩,⟨(R u42 Z2354 42),Z6067,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3208,Z6686,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z657 79),Z4512,(R Z7244 u82 82),(R u79 Z657 79)⟩,⟨(R Z1760 u106 106),(R (R Z5496 u87 87) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2573 113),(R Z6170 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,(R Z6783 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R Z4749 u72 72),Z7429,(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z1969,(R (R Z5739 u96 96) u112 112),Z1969,Z1969⟩,⟨(R u86 Z2797 86),Z6312,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3596,(R Z6889 u74 74),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,(R Z6916 u82 82),(R u1 Z11 1)⟩,⟨(R u84 Z951 84),(R (R (R Z4810 u72 72) u87 87) u120 120),Z7579,(R u84 Z951 84)⟩,⟨(R u40 Z2039 40),(R (R (R Z5783 u36 36) u112 112) u120 120),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u49 Z2932 49),Z6434,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R (R Z7042 u74 74) u82 82),(R u65 Z227 65)⟩,⟨Z1343,(R (R Z4962 u87 87) u112 112),Z7737,Z1343⟩,⟨Z2242,(R Z5990 u68 68),Z2242,Z2242⟩,⟨Z3111,Z6590,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z524 15),Z4144,(R Z7160 u74 74),(R u15 Z524 15)⟩,⟨Z1516,(R Z5135 u120 120),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6096,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z6714 u68 68) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z712,(R Z4604 u38 38),(R Z7282 u82 82),Z712⟩,⟨Z1813,(R (R Z5614 u36 36) u120 120),Z1813,Z1813⟩,⟨Z2647,(R Z6214 u82 82),Z2647,Z2647⟩,⟨Z3446,(R Z6828 u68 68),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z6962,(R u65 Z32 65)⟩,⟨(R u86 Z1058 86),(R (R Z4851 u72 72) u96 96),Z7646,(R u86 Z1058 86)⟩,⟨Z2128,(R (R Z5813 u38 38) u112 112),Z2128,Z2128⟩,⟨Z2992,Z6492,Z2992,Z2992⟩⟩,⟨⟨(R u86 Z281 86),(R Z3963 u120 120),(R Z7066 u74 74),(R u86 Z281 86)⟩,⟨Z1382,Z5001,Z7763,Z1382⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6016 u68 68),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3137 63),Z6616,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z576,(R (R Z4360 u87 87) u120 120),(R Z7182 u82 82),Z576⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5167,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6128 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R (R Z6737 u68 68) u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4682 u120 120),Z7338,(R u15 Z741 15)⟩,⟨Z1887,(R (R Z5659 u96 96) u112 112),Z1887,Z1887⟩,⟨(R u49 Z2706 49),Z6242,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,(R Z6847 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,Z6992,(R u1 Z89 1)⟩,⟨(R Z1150 u24 24),(R (R (R Z4872 u38 38) u72 72) u112 112),Z7679,(R Z1150 u24 24)⟩,⟨(R u42 Z2147 42),(R Z5859 u112 112),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3037 63),Z6536,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4020 u72 72),(R Z7110 u74 74),(R u79 Z344 79)⟩,⟨(R u90 Z1423 90),(R Z5024 u38 38),Z7811,(R u90 Z1423 90)⟩,⟨Z2338,Z6038,Z2338,Z2338⟩,⟨Z3186,Z6668,Z3186,Z3186⟩⟩,⟨⟨Z618,(R Z4480 u38 38),(R Z7228 u82 82),Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5443 u87 87) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6155 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),(R (R Z6759 u68 68) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z758,(R Z4728 u120 120),Z7387,Z758⟩,⟨Z1919,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1919,Z1919⟩,⟨Z2750,Z6282,Z2750,Z2750⟩,⟨Z3561,(R Z6875 u68 68),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3832,Z7024,(R (R Z164 u20 20) u36 36)⟩,⟨(R u90 Z1267 90),(R Z4897 u72 72),Z7702,(R u90 Z1267 90)⟩,⟨Z2204,(R Z5954 u68 68),Z2204,Z2204⟩,⟨Z3085,Z6561,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z446 65),(R Z4078 u96 96),(R Z7131 u74 74),(R u65 Z446 65)⟩,⟨Z1470,Z5050,Z7847,Z1470⟩,⟨(R u42 Z2361 42),Z6078,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3214,Z6691,Z3214,Z3214⟩⟩,⟨⟨Z669,(R (R Z4540 u96 96) u112 112),(R Z7248 u82 82),Z669⟩,⟨Z1765,(R (R Z5504 u87 87) u112 112),Z1765,Z1765⟩,⟨(R u49 Z2595 49),(R Z6182 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3353,(R Z6791 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4757 u72 72) u96 96),Z7440,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1973 u104 104),(R (R Z5748 u96 96) u112 112),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2815 63),Z6330,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,(R Z6893 u74 74),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,Z6923,(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4827 u72 72) u96 96),Z7594,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5787 u36 36) u120 120),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u113 Z2947 113),Z6442,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3883,(R (R Z7047 u74 74) u82 82),(R u65 Z238 65)⟩,⟨Z1350,(R Z4980 u96 96),Z7742,Z1350⟩,⟨Z2248,(R Z5995 u68 68),Z2248,Z2248⟩,⟨Z3116,Z6596,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z531 15),(R Z4156 u38 38),(R Z7164 u74 74),(R u15 Z531 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5145 u96 96) u120 120),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6102 u74 74) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3242 63),(R Z6721 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4611 u38 38) u120 120),(R Z7286 u82 82),(R Z720 u74 74)⟩,⟨Z1846,(R (R Z5622 u38 38) u120 120),Z1846,Z1846⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6219 u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3458,(R Z6834 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z6972,(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4858 u72 72) u96 96),Z7650,(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2134 u106 106),(R Z5825 u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u90 Z3004 90),Z6502,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z291,(R Z3979 u72 72),(R Z7072 u74 74),Z291⟩,⟨Z1392,(R Z5006 u96 96),Z7767,Z1392⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6022 u68 68),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u127 Z3151 127),Z6622,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z581,(R Z4432 u36 36),(R Z7187 u82 82),Z581⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5183 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6135 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R (R Z6742 u68 68) u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4694 u112 112),Z7349,(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),(R (R Z5669 u36 36) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2717 49),Z6250,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3521,(R Z6857 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,Z6998,(R u1 Z102 1)⟩,⟨Z1155,(R Z4877 u72 72),Z7683,Z1155⟩,⟨(R u42 Z2151 42),(R Z5867 u120 120),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3051 127),Z6546,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z364,(R Z4032 u72 72),(R Z7116 u74 74),Z364⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5028 u38 38),Z7835,(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2343,Z6050,Z2343,Z2343⟩,⟨Z3194,Z6675,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z632 15),Z4492,(R Z7235 u82 82),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5460 u87 87) u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6160 u74 74),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R (R Z6763 u68 68) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4740 u72 72) u96 96),Z7393,(R u15 Z762 15)⟩,⟨Z1955,(R (R Z5716 u36 36) u96 96),Z1955,Z1955⟩,⟨(R Z2775 u22 22),Z6290,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3578,(R Z6879 u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z194,Z3859,Z7028,Z194⟩,⟨Z1280,(R (R Z4902 u72 72) u120 120),Z7718,Z1280⟩,⟨Z2217,(R (R Z5959 u68 68) u74 74),Z2217,Z2217⟩,⟨Z3092,Z6566,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z452 65),Z4092,(R Z7135 u74 74),(R u65 Z452 65)⟩,⟨Z1490,(R Z5054 u120 120),Z7852,Z1490⟩,⟨Z2382,Z6083,Z2382,Z2382⟩,⟨Z3220,Z6700,Z3220,Z3220⟩⟩,⟨⟨Z682,(R (R Z4553 u36 36) u38 38),(R Z7253 u82 82),Z682⟩,⟨(R Z1788 u36 36),(R Z5588 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2609 49),(R Z6194 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3372,(R Z6814 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4763 u72 72),Z7450,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R Z5752 u96 96),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6340,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3619,(R Z6898 u74 74),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,Z6930,(R u65 Z23 65)⟩,⟨Z1023,(R Z4836 u72 72),Z7627,Z1023⟩,⟨(R u42 Z2089 42),(R (R Z5793 u38 38) u120 120),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2956 113),Z6460,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z249,(R Z3895 u72 72),(R (R Z7051 u74 74) u82 82),Z249⟩,⟨Z1357,Z4985,Z7755,Z1357⟩,⟨(R u42 Z2255 42),(R Z6006 u68 68),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3120,Z6606,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z545 79),Z4172,(R Z7168 u74 74),(R u79 Z545 79)⟩,⟨(R u86 Z1534 86),(R (R Z5153 u36 36) u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2510 49),(R Z6108 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R Z6727 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4632,(R Z7290 u82 82),(R u15 Z727 15)⟩,⟨(R Z1865 u104 104),(R Z5639 u112 112),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u84 Z2682 84),(R Z6224 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3465,(R Z6838 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,Z6979,(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4863 u36 36) u72 72),Z7659,(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2139 42),(R Z5833 u112 112),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3018,Z6519,Z3018,Z3018⟩⟩,⟨⟨Z300,(R Z4000 u72 72),(R Z7078 u74 74),Z300⟩,⟨Z1401,(R Z5011 u96 96),Z7792,Z1401⟩,⟨Z2316,(R Z6027 u68 68),Z2316,Z2316⟩,⟨(R u127 Z3162 127),Z6655,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z590,Z4452,(R Z7196 u82 82),Z590⟩,⟨(R Z1628 u24 24),(R Z5189 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2534 113),(R Z6140 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R (R Z6746 u68 68) u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4710 u112 112) u120 120),Z7353,(R u79 Z749 79)⟩,⟨Z1901,(R Z5683 u112 112),Z1901,Z1901⟩,⟨(R u113 Z2731 113),Z6260,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3539,(R Z6861 u68 68),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,Z7005,(R u65 Z128 65)⟩,⟨(R Z1256 u26 26),(R Z4881 u72 72),Z7691,(R Z1256 u26 26)⟩,⟨(R u42 Z2155 42),(R Z5882 u74 74),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3062 127),Z6551,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4040 u72 72) u120 120),(R Z7120 u74 74),(R Z374 u24 24)⟩,⟨Z1447,Z5034,Z7839,Z1447⟩,⟨Z2348,Z6062,Z2348,Z2348⟩,⟨Z3198,Z6680,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),(R Z4500 u112 112),(R Z7239 u82 82),(R u79 Z646 79)⟩,⟨Z1751,(R (R (R Z5477 u38 38) u87 87) u112 112),Z1751,Z1751⟩,⟨(R u113 Z2568 113),(R Z6164 u74 74),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3322,(R Z6777 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z766 15),(R Z4745 u72 72),Z7421,(R u15 Z766 15)⟩,⟨Z1959,(R (R Z5724 u38 38) u96 96),Z1959,Z1959⟩,⟨(R (R Z2779 u22 22) u38 38),Z6302,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3589,(R Z6883 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3864,Z7032,(R u1 Z201 1)⟩,⟨(R u90 Z1321 90),(R Z4911 u36 36),Z7724,(R u90 Z1321 90)⟩,⟨Z2224,(R (R Z5964 u68 68) u82 82),Z2224,Z2224⟩,⟨Z3096,Z6572,Z3096,Z3096⟩⟩,⟨⟨(R u42 Z466 42),(R Z4110 u120 120),(R Z7144 u74 74),(R u42 Z466 42)⟩,⟨Z1495,(R (R Z5099 u87 87) u120 120),Z1495,Z1495⟩,⟨(R (R Z2395 u106 106) u112 112),Z6088,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3224,Z6705,Z3224,Z3224⟩⟩,⟨⟨Z689,(R Z4570 u36 36),(R Z7260 u82 82),Z689⟩,⟨Z1798,(R (R Z5599 u38 38) u96 96),Z1798,Z1798⟩,⟨(R u113 Z2623 113),(R Z6199 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,(R Z6819 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4767 u72 72),Z7477,(R (R Z888 u20 20) u26 26)⟩,⟨Z2016,(R (R Z5764 u36 36) u112 112),Z2016,Z2016⟩,⟨(R u40 Z2873 40),Z6406,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3635,(R Z6906 u82 82),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35292 ok35292)
