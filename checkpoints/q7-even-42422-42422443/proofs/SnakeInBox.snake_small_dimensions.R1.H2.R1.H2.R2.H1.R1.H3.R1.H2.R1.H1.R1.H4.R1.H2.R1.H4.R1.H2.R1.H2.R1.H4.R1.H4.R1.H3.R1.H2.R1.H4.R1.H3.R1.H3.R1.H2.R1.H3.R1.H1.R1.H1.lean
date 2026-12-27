import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s30907 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13087408144) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 74774576095240) (lf 15100813457) (lf 15100813457)) (node (lf 1062963875027697804) (lf 765686707470549000) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986798647) (lf 91264968589350) (lf 7986798647) (lf 7986798647))) (node (node (lf 83572548509830) (lf 123154966773776) (lf 83572548509830) (lf 83572548509830)) (node (lf 11745419407) (lf 860278799299035172) (lf 11745419407) (lf 11745419407)) (node (lf 16846119067) (lf 738667309266403340) (lf 16846119067) (lf 16846119067)) (node (lf 2105583) (lf 1044943977147056178) (lf 2105583) (lf 2105583))) (node (node (lf 1224988445433233416) (lf 8265060175009817395246) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107859607) (lf 114361558097976) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693637) (lf 828752495148040212) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 127556636950596) (lf 3178789) (lf 3178789))) (node (node (lf 12416458905) (lf 123159664394326) (lf 12416458905) (lf 12416458905)) (node (lf 1663171) (lf 15570960575) (lf 1663171) (lf 1663171)) (node (lf 16980517101) (lf 747687705881919524) (lf 16980517101) (lf 16980517101)) (lf 3359063))) (node (node (node (lf 1597587) (lf 589859) (lf 1597587) (lf 1597587)) (node (lf 3691372583) (lf 76972189843468) (lf 3691372583) (lf 3691372583)) (node (lf 123709085573325) (lf 828737102790721544) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583224) (lf 7453286339975785627690) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 13624369291) (lf 10201137176) (lf 13624369291) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 122606553022500) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16980385997) (lf 6789167508031340363788) (lf 16980385997) (lf 16980385997)) (node (lf 8658034801) (lf 127555697344568) (lf 8658034801) (lf 8658034801))) (node (node (lf 14027071633) (lf 1008905279020531764) (lf 14027071633) (lf 14027071633)) (node (lf 66524279136281) (lf 13959422012) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638257831) (lf 828760191729549332) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 127557309087814) (lf 3457327) (lf 3457327))) (node (node (lf 14698373275) (lf 1008926169741606984) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 129757942898796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194319) (lf 8707691955289546227748) (lf 16175194319) (lf 16175194319)) (lf 3162467))) (node (node (node (lf 90169349832837) (lf 15033172003) (lf 90169349832837) (lf 90169349832837)) (node (lf 3825508361) (lf 122604942688268) (lf 3825508361) (lf 3825508361)) (node (lf 50033618214931) (lf 1062924286098440200) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599027) (lf 93466273546282) (lf 16980599027) (lf 16980599027))) (node (node (lf 13758472331) (lf 6862999529118679597084) (lf 13758472331) (lf 13758472331)) (node (lf 31339638579237) (lf 105014501195814) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843297) (lf 936849886958518284) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 114361557991480) (lf 3318163) (lf 3318163))) (node (node (lf 10182728842672787832836) (lf 963870381587365942) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 32439015923739) (lf 12818464836) (lf 32439015923739) (lf 32439015923739)) (node (lf 7449976939) (lf 108856349261844) (lf 7449976939) (lf 7449976939)) (node (lf 3522875) (lf 129757943038060) (lf 3522875) (lf 3522875))) (node (node (lf 270363) (lf 74773166194696) (lf 270363) (lf 270363)) (node (lf 50032947060747) (lf 7305541231908302716936) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194321) (lf 114360215814180) (lf 16175194321) (lf 16175194321)) (lf 3506545))) (node (node (node (lf 7305658333200028598407) (lf 83572547584016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400997) (lf 108858027065364) (lf 1400997) (lf 1400997)) (node (lf 2040023) (lf 738667307118788620) (lf 2040023) (lf 2040023)) (node (lf 14020102025499227619436) (lf 828760195756130354) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5301985295) (lf 6862999539014284247086) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299813) (lf 97860763222066) (lf 64325524299813) (lf 64325524299813)) (node (lf 1892581) (lf 76973599129612) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 1062958370958917692) (lf 3277077) (lf 3277077))) (node (node (lf 14429642887) (lf 15033172040) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 127558315720774) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129722712141) (lf 1062960569982205972) (lf 62129722712141) (lf 62129722712141)) (lf 3162443)) (node (node (lf 1237135) (lf 1004411577682149384) (lf 1237135) (lf 1237135)) (node (lf 8634058123378647646346) (lf 6789140484234552836104) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528306159669) (lf 8707664934791293583398) (lf 66528306159669) (lf 66528306159669)) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 122604941901836) (lf 352291) (lf 352291)) (node (lf 12322920488879339945998) (lf 1044928581165465608) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130775) (lf 936857585284857894) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885787659) (lf 918813493921644560) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 105014366797860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101288653) (lf 8707601870102859120652) (lf 15101288653) (lf 15101288653)) (node (lf 2056431) (lf 114361155338290) (lf 2056431) (lf 2056431))) (node (node (lf 9731956877) (lf 9297978767246163886132) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418967) (lf 127558315606072) (lf 135801968418967) (lf 135801968418967)) (node (lf 6778560549) (lf 127554354970644) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 127556905418820) (lf 3326245) (lf 3326245))) (node (node (lf 1946378259) (lf 131956025983066) (lf 1946378259) (lf 1946378259)) (node (lf 11953832472922519257092) (lf 129756331606111) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16980484301) (lf 1044928583044513828) (lf 16980484301) (lf 16980484301)) (lf 3440987))) (node (node (node (lf 1409359877) (lf 13690830883) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137479) (lf 114362028228620) (lf 56628540137479) (lf 56628540137479)) (node (lf 123709085573265) (lf 8707691939896383438856) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905775456441) (lf 7453313361573549899818) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944059559947) (lf 119856968712216) (lf 15944059559947) (lf 15944059559947)) (node (lf 133602945179827) (lf 1062954526426628132) (lf 133602945179827) (lf 133602945179827)) (node (lf 2072733) (lf 1044928581433901068) (lf 2072733) (lf 2072733)) (node (lf 17249050865) (lf 114361557876792) (lf 17249050865) (lf 17249050865))) (node (node (lf 1812111379) (lf 7527109351664846848054) (lf 1812111379) (lf 1812111379)) (node (lf 8120639513) (lf 15570821180) (lf 8120639513) (lf 8120639513)) (node (lf 16577781927) (lf 97862038208532) (lf 16577781927) (lf 16577781927)) (node (lf 3227955) (lf 1062977068696698950) (lf 3227955) (lf 3227955))) (node (node (lf 33537051025429) (lf 8265105227498765598796) (lf 33537051025429) (lf 33537051025429)) (node (lf 963883583311200390) (lf 15570206815) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911023) (lf 127554355167268) (lf 16040911023) (lf 16040911023)) (lf 3342691))) (node (node (node (lf 2617319431) (lf 16107044899) (lf 2617319431) (lf 2617319431)) (node (lf 162731479302152) (lf 105014769303572) (lf 162731479302152) (lf 162731479302152)) (node (lf 12470512451469747699730) (lf 8707773004689676255240) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315739) (lf 936859784576581674) (lf 16846315739) (lf 16846315739))) (node (node (lf 13758505101) (lf 102265050841116) (lf 13758505101) (lf 13758505101)) (node (lf 33538661834773) (lf 105014501474342) (lf 33538661834773) (lf 33538661834773)) (node (lf 1585337444088922144) (lf 76970377838604) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3178765) (lf 127555697524792) (lf 3178765) (lf 3178765))) (node (node (lf 10182836931263069331460) (lf 12482838586) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 94905178124557991190806554) (lf 15571083332) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16040960235) (lf 129749620326420) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 129757942284396) (lf 3178821) (lf 3178821))) (node (node (lf 221199) (lf 1004392885984198664) (lf 221199) (lf 221199)) (node (lf 99740291179273090748661770) (lf 1044912088490803208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177937) (lf 1062977066414997540) (lf 16175177937) (lf 16175177937)) (lf 3277173))) (node (node (node (lf 40133852209159) (lf 95667175669776) (lf 40133852209159) (lf 40133852209159)) (node (lf 1351821) (lf 122609103093780) (lf 1351821) (lf 1351821)) (node (lf 2040033) (lf 828739301008375820) (lf 2040033) (lf 2040033)) (node (lf 17249050861) (lf 97862038290482) (lf 17249050861) (lf 17249050861))) (node (node (lf 13892722831) (lf 102266258800686) (lf 13892722831) (lf 13892722831)) (node (lf 101167217918116) (lf 122607492431922) (lf 101167217918116) (lf 101167217918116)) (node (lf 1876131) (lf 936859782563315724) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 1062960569982206012) (lf 3490073) (lf 3490073))) (node (node (lf 13745439023113) (lf 113263388508236) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 122608835002438) (lf 516155) (lf 516155)) (node (lf 68727060930637) (lf 13959594004) (lf 68727060930637) (lf 68727060930637)) (lf 3391821)) (node (node (lf 8191210140627507527822) (lf 122609506254856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 42336231399437) (lf 1044925282630533128) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681444) (lf 936849888703348774) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 13087653934) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 747674510333100044) (lf 1400995) (lf 1400995)) (node (lf 114912858300559) (lf 801715505026449416) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577781975) (lf 127557308825638) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033517067) (lf 95667712540696) (lf 5033517067) (lf 5033517067)) (node (lf 16107552912) (lf 891817740586237988) (lf 16107552912) (lf 16107552912)) (node (lf 2072795) (lf 747674507984289804) (lf 2072795) (lf 2072795)) (node (lf 2023647) (lf 127555294871602) (lf 2023647) (lf 2023647))) (node (node (lf 9731940489) (lf 113261777895476) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 6375899196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 129757943210148) (lf 114360349671444) (lf 129757943210148) (lf 129757943210148)) (node (lf 3506473) (lf 15570960452) (lf 3506473) (lf 3506473))) (node (node (lf 10537361555) (lf 136354475212896) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 14966980724) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 936846590034198564) (lf 7584211047) (lf 7584211047)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 13825761358) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 122604942409740) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 132505178579089) (lf 74772294107144) (lf 132505178579089) (lf 132505178579089)) (node (lf 17249018041) (lf 909820588183748650) (lf 17249018041) (lf 17249018041))) (node (node (lf 9887580933094851559428) (lf 138548666662936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 90167738884132) (lf 133603213631667) (lf 133603213631667)) (node (lf 794719) (lf 936846588423585804) (lf 794719) (lf 794719)) (node (lf 1157563659344281824) (lf 101162854940728) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 12013723795) (lf 113261912113206) (lf 12013723795) (lf 12013723795)) (node (lf 136901614280857) (lf 12818743356) (lf 136901614280857) (lf 136901614280857)) (node (lf 136905372803301) (lf 101159633616916) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 1062963874825601098) (lf 3359031) (lf 3359031))) (node (node (lf 10477894764999764770828) (lf 105012488036360) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 40136939708425) (lf 630578715964833800) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200723052) (lf 127554355232804) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309933))) (node (node (node (lf 10134560903) (lf 16643981347) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380318601250) (lf 122607894986772) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 47834326425623) (lf 1062963870396416008) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 127557308858410) (lf 16846119099) (lf 16846119099))) (node (node (lf 7526974222789667537028) (lf 119857237147676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 105014769451050) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843361) (lf 127552744554508) (lf 1843361) (lf 1843361)) (node (lf 3326221) (lf 108856349327420) (lf 3326221) (lf 3326221))) (node (node (lf 3691192343) (lf 123157785346106) (lf 3691192343) (lf 3691192343)) (node (lf 138001260044443) (lf 12818743364) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040943819) (lf 5503483924) (lf 16040943819) (lf 16040943819)) (lf 3293509)) (node (node (lf 1319063) (lf 860285394489851912) (lf 1319063) (lf 1319063)) (node (lf 129206509478091) (lf 828737101985120264) (lf 129206509478091) (lf 129206509478091)) (node (lf 9445818464107210014928) (lf 765703200144965670) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3375481))) (node (node (node (lf 4899151881) (lf 9297969740255699828752) (lf 4899151881) (lf 4899151881)) (node (lf 129753781928076) (lf 14965948436) (lf 129753781928076) (lf 129753781928076)) (node (lf 1794139) (lf 909804095509004300) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 909824986230325298) (lf 1056879) (lf 1056879))) (node (node (lf 13892706439) (lf 117659421818926) (lf 13892706439) (lf 13892706439)) (node (lf 12349513892) (lf 127556168073266) (lf 12349513892) (lf 12349513892)) (node (lf 1892515) (lf 127557308612620) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 129756331606076) (lf 3440925) (lf 3440925))) (node (node (lf 10330428896601853558792) (lf 131955086458956) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564855) (lf 127556906377290) (lf 1564855) (lf 1564855)) (node (lf 13429788191944845590604) (lf 6272640672762163413028) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3457359)) (node (node (lf 6509830173) (lf 127556167729160) (lf 6509830173) (lf 6509830173)) (node (lf 1495254455082893324) (lf 747672308961034248) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 13724936101522781798452) (lf 91264028999718) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 105012756185100) (lf 12148056197) (lf 12148056197)) (node (lf 8191291231262545068174) (lf 1044932979212042248) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2039929) (lf 1062977066549215270) (lf 2039929) (lf 2039929))) (node (node (lf 13624254603) (lf 9297969744653746339864) (lf 13624254603) (lf 13624254603)) (node (lf 63225610002451) (lf 114362028425252) (lf 63225610002451) (lf 63225610002451)) (node (lf 16980336797) (lf 747674509460684812) (lf 16980336797) (lf 16980336797)) (node (lf 9445859000902036996286) (lf 1062947376379822130) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14026940557) (lf 131953475846196) (lf 14026940557) (lf 14026940557)) (node (lf 31339772813337) (lf 122608834625596) (lf 31339772813337) (lf 31339772813337)) (node (lf 6912794663) (lf 909820588183601172) (lf 6912794663) (lf 6912794663)) (node (lf 3260715) (lf 129749620506692) (lf 3260715) (lf 3260715))) (node (node (lf 12550627475) (lf 138555109113976) (lf 12550627475) (lf 12550627475)) (node (lf 56630687883271) (lf 129749620613202) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449927727) (lf 828752495953510436) (lf 7449927727) (lf 7449927727)) (lf 3473761))) (node (node (node (lf 4630814725) (lf 14630469667) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1062954524816015372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080978823360118928) (lf 909801896486141960) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8389615707) (lf 114360618352682) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887797112474035109892) (lf 8265069170114444247064) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061900174174208146) (lf 105014501015590) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843423) (lf 801717707270930444) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 891813889074315320) (lf 3227907) (lf 3227907))) (node (node (lf 29139004465171) (lf 131953610063926) (lf 29139004465171) (lf 29139004465171)) (node (lf 136351858475160) (lf 111063492804676) (lf 136351858475160) (lf 136351858475160)) (node (lf 136355080093924) (lf 127555697311764) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359035) (lf 127556905762890) (lf 3359035) (lf 3359035))) (node (node (lf 10478020867438799912972) (lf 860264503768612872) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 180324806459400) (lf 6567671468958578475016) (lf 180324806459400) (lf 180324806459400)) (node (lf 202318730371180) (lf 1044943976207532068) (lf 202318730371180) (lf 202318730371180)) (lf 3408241))) (node (node (node (lf 13355835527) (lf 16913031292) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 14965768212) (lf 15772016811) (lf 15772016811)) (node (lf 14430036119) (lf 74774575988744) (lf 14430036119) (lf 14430036119)) (node (lf 70926889558125) (lf 828760191998033970) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3154255887) (lf 138548935098396) (lf 3154255887) (lf 3154255887)) (node (lf 31339638464533) (lf 127556168007722) (lf 31339638464533) (lf 31339638464533)) (node (lf 942181) (lf 114358605086732) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 129749620391996) (lf 3457297) (lf 3457297))) (node (node (lf 10268893319) (lf 13690830920) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998013082) (lf 122609506762822) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15772246187) (lf 114362497417236) (lf 15772246187) (lf 15772246187)) (lf 3375433)) (node (node (lf 1269911) (lf 105012487749640) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 114358336258056) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 8707628905994274553894) (lf 7718199347) (lf 7718199347)) (lf 3506553))) (node (node (node (lf 684626317392527492) (lf 112159850332176) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11142328850567594852366) (lf 129749620613140) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12765696389844703002650) (lf 76973598736396) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 974959) (lf 1062947375842623538) (lf 974959) (lf 974959))) (node (node (lf 9346855575561) (lf 136351119769646) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 105015709040696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990819) (lf 1062977064804384780) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 129757942218812) (lf 3408159) (lf 3408159))) (node (node (lf 10268893321) (lf 123159127523406) (lf 10268893321) (lf 10268893321)) (node (lf 581699) (lf 122609103437898) (lf 581699) (lf 581699)) (node (lf 16980484331) (lf 7453232293481722200100) (lf 16980484331) (lf 16980484331)) (lf 3227987)) (node (node (lf 10805813401) (lf 1062924286098661384) (lf 10805813401) (lf 10805813401)) (node (lf 15906480331) (lf 8707610875103090622472) (lf 15906480331) (lf 15906480331)) (node (lf 8121147495) (lf 127554489384998) (lf 8121147495) (lf 8121147495)) (lf 1597475))))) (node (node (node (node (node (lf 155653) (lf 10939990040) (lf 155653) (lf 155653)) (node (lf 1008894837687255184) (lf 122604674252808) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1695823) (lf 765686708007419912) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 127554489450534) (lf 7986667575) (lf 7986667575))) (node (node (lf 83572548509828) (lf 131951059927056) (lf 83572548509828) (lf 83572548509828)) (node (lf 16040452263) (lf 860280998322323492) (lf 16040452263) (lf 16040452263)) (node (lf 138003407790235) (lf 7453223273088327909388) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105567) (lf 8707755013380910923826) (lf 2105567) (lf 2105567))) (node (node (lf 1224996691971784716) (lf 6863008549512073887796) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669479) (lf 122607895199800) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315693605) (lf 90163980304404) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 1062958370958917700) (lf 3227941) (lf 3227941))) (node (node (lf 12416393353) (lf 131955757547606) (lf 12416393353) (lf 12416393353)) (node (lf 55530505183301) (lf 15570960479) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177933) (lf 6789167521225479897124) (lf 16175177933) (lf 16175177933)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 1335368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 122604942295052) (lf 6912598055) (lf 6912598055)) (node (lf 132505178595533) (lf 7453313342881852227592) (lf 132505178595533) (lf 132505178595533)) (node (lf 1693423836756623416) (lf 1044932981493743658) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 13624500363) (lf 112160387203096) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 127556167958564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980385949) (lf 765688907030675468) (lf 16980385949) (lf 16980385949)) (node (lf 8658034785) (lf 101162854875192) (lf 8658034785) (lf 8658034785))) (node (node (lf 7674566190327676371080) (lf 9298167918430513791028) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825639449) (lf 12818464828) (lf 3825639449) (lf 3825639449)) (node (lf 16040911047) (lf 97860561813524) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 1062963874557165638) (lf 3506479) (lf 3506479))) (node (node (lf 8043618171440365453450) (lf 1080987063388209224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 129757942218847) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943823) (lf 828752499174735908) (lf 16040943823) (lf 16040943823)) (lf 3195235))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (node (lf 162731479318564) (lf 105014366601236) (lf 162731479318564) (lf 162731479318564)) (node (lf 63228026183699) (lf 74774575874056) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599019) (lf 7453376411968333201450) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638579221) (lf 127556167974950) (lf 31339638579221) (lf 31339638579221)) (node (lf 193522637217886) (lf 1044936278015410188) (lf 193522637217886) (lf 193522637217886)) (node (lf 3326211) (lf 127557308973112) (lf 3326211) (lf 3326211))) (node (node (lf 10182836931263069331474) (lf 1008906378532159542) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 67623924949035) (lf 6376013892) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315742795) (lf 111055640952852) (lf 7315742795) (lf 7315742795)) (node (lf 3309885) (lf 15570960500) (lf 3309885) (lf 3309885))) (node (node (lf 270359) (lf 122604673466376) (lf 270359) (lf 270359)) (node (lf 58829979639883) (lf 7453115184498247565320) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507057856721) (lf 127557308809252) (lf 132507057856721) (lf 132507057856721)) (lf 3539313))) (node (node (node (lf 1122313) (lf 7526956208386795044880) (lf 1122313) (lf 1122313)) (node (lf 1400973) (lf 122608834625556) (lf 1400973) (lf 1400973)) (node (lf 1761433) (lf 747674506507747340) (lf 1761433) (lf 1761433)) (node (lf 14020102025499227619388) (lf 97861098766386) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 9731956875) (lf 98967723868206) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299797) (lf 105015306321970) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925349) (lf 936857583540027404) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 108859436351548) (lf 3293461) (lf 3293461))) (node (node (lf 14429905047) (lf 16107044936) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 1062958376529264710) (lf 68723570810909) (lf 68723570810909)) (node (lf 68726792478797) (lf 111058459639828) (lf 68726792478797) (lf 68726792478797)) (lf 3244363)) (node (node (lf 1564823) (lf 1004413776705437704) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 738665109706276872) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867109) (lf 801732000922091558) (lf 68727597867109) (lf 68727597867109)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 13087506460) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 860277698176778252) (lf 417827) (lf 417827)) (node (lf 12322920488879339913230) (lf 8707628889501600137224) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130743) (lf 8707755006783841157158) (lf 16712130743) (lf 16712130743))) (node (node (lf 5033271307) (lf 9298077826646756917264) (lf 5033271307) (lf 5033271307)) (node (lf 1433745) (lf 122606552842276) (lf 1433745) (lf 1433745)) (node (lf 16980386011) (lf 6272640659568023879692) (lf 16980386011) (lf 16980386011)) (node (lf 2056415) (lf 127557308923954) (lf 2056415) (lf 2056415))) (node (node (lf 9731956873) (lf 102266661453876) (lf 9731956873) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 1062954527768805432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906709733) (lf 90167738400788) (lf 15906709733) (lf 15906709733)) (node (lf 3375401) (lf 1062960569982206020) (lf 3375401) (lf 3375401))) (node (node (lf 3959660571) (lf 136354072559706) (lf 3959660571) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 129757339058284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9298240007368016167116) (lf 6789203550022498926628) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3473755))) (node (node (node (lf 2483101701) (lf 13691543628) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360903) (lf 114358605307916) (lf 100617059360903) (lf 100617059360903)) (node (lf 132505178595473) (lf 828737106011947016) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712130745) (lf 936849888971784234) (lf 16712130745) (lf 16712130745))) (node (node (lf 42333143932939) (lf 123155503644696) (lf 42333143932939) (lf 42333143932939)) (node (lf 102816485367955) (lf 1062939679261450276) (lf 102816485367955) (lf 102816485367955)) (node (lf 16980222109) (lf 765688910251900940) (lf 16980222109) (lf 16980222109)) (node (lf 17249018097) (lf 101160573239352) (lf 17249018097) (lf 17249018097))) (node (node (lf 3422724115) (lf 9297996782744185028662) (lf 3422724115) (lf 3422724115)) (node (lf 101717107974297) (lf 15571083324) (lf 101717107974297) (lf 101717107974297)) (node (lf 15503777959) (lf 127555294609428) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 127556637327430) (lf 3277107) (lf 3277107))) (node (node (lf 18143888187405) (lf 9150593979034708475980) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 15571083380) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040714415) (lf 90167738597412) (lf 16040714415) (lf 16040714415)) (lf 3178861))) (node (node (node (lf 4764803079) (lf 16107462768) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 122606955347988) (lf 1400875) (lf 1400875)) (node (lf 12470512453668770955282) (lf 909801899304763400) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315707) (lf 1044946175633473578) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537246853) (lf 10469572636) (lf 10537246853) (lf 10537246853)) (node (lf 64325524299827) (lf 91267250511910) (lf 64325524299827) (lf 64325524299827)) (node (lf 1585337444088922144) (lf 891789696731414540) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3244301) (lf 1062977067757174840) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 112162668904506) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 129755190755396) (lf 102816351084699) (lf 102816351084699)) (node (lf 16846266603) (lf 7785119764) (lf 16846266603) (lf 16846266603)) (lf 3195205)) (node (node (lf 188431) (lf 747672311309844488) (lf 188431) (lf 188431)) (node (lf 99740291233316286277107722) (lf 8707493781512778776584) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 17248952553) (lf 127554355626020) (lf 17248952553) (lf 17248952553)) (lf 3309941))) (node (node (node (lf 1677860873) (lf 98965710602256) (lf 1677860873) (lf 1677860873)) (node (lf 1941669) (lf 13960208404) (lf 1941669) (lf 1941669)) (node (lf 1843353) (lf 76969840640012) (lf 1843353) (lf 1843353)) (node (lf 140754468946156) (lf 127555294691378) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 11745222795) (lf 9297996778346138517550) (lf 11745222795) (lf 11745222795)) (node (lf 12349513906) (lf 891817741525762098) (lf 12349513906) (lf 12349513906)) (node (lf 1925351) (lf 1044946173620207628) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 111058459639868) (lf 3522841) (lf 3522841))) (node (node (lf 31337759285257) (lf 117661435084876) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 122609506795594) (lf 516151) (lf 516151)) (node (lf 13429788193594314408036) (lf 129757942218772) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359055)) (node (node (lf 1318945) (lf 105012487929864) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 8707601867903835865096) (lf 59928551710733) (lf 59928551710733)) (node (lf 112434676557187077582389300) (lf 1044936279760240678) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 12080021539) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 860280996711710732) (lf 1466531) (lf 1466531)) (node (lf 131405666967751) (lf 7453286321284087955464) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577781943) (lf 1062963872409681958) (lf 16577781943) (lf 16577781943))) (node (node (lf 9597722763) (lf 8264925054926368129048) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1004411579561197604) (lf 1466419) (lf 1466419)) (node (lf 1794205) (lf 7305658327697637818380) (lf 1794205) (lf 1794205)) (node (lf 2023615) (lf 1062947375842738226) (lf 2023615) (lf 2023615))) (node (node (lf 114908697043081) (lf 117659824472116) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 14965833788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 1062940778772611092) (lf 1892455) (lf 1892455)) (node (lf 3522857) (lf 129756331606084) (lf 3522857) (lf 3522857))) (node (node (lf 10537361547) (lf 138553498501216) (lf 10537361547) (lf 10537361547)) (node (lf 47834058006599) (lf 15570821202) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211023) (lf 1044932981091090468) (lf 7584211023) (lf 7584211023)) (lf 3375457))) (node (node (node (lf 4630618117) (lf 13826023502) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652258) (lf 127556167761932) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 132506252353681) (lf 127552476119048) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712016057) (lf 114360618287146) (lf 16712016057) (lf 16712016057))) (node (node (lf 81000833945388945089052676) (lf 918817891968155672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6863008549520194945170) (lf 122606553301028) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778331) (lf 801717704989229068) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 936857586492817464) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 117659958689846) (lf 12013756563) (lf 12013756563)) (node (lf 101717040857240) (lf 7785406524) (lf 101717040857240) (lf 101717040857240)) (node (lf 1117024664621465828) (lf 891813885987192852) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424567) (lf 114362766229578) (lf 3424567) (lf 3424567))) (node (node (lf 10478020867438799962132) (lf 105012756471820) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 180324806475844) (lf 6051162634893771505672) (lf 180324806475844) (lf 180324806475844)) (node (lf 202317723713644) (lf 1062939679261229092) (lf 202317723713644) (lf 202317723713644)) (lf 3342701))) (node (node (node (lf 11208302727) (lf 16644333688) (lf 11208302727) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 4228349972) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248672278) (lf 114358337044488) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 114360618745898) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1171471) (lf 123155772080156) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 93464864194602) (lf 33538930286629) (lf 33538930286629)) (node (lf 17248821457) (lf 1062926485121630220) (lf 17248821457) (lf 17248821457)) (node (lf 3375377) (lf 111055641018428) (lf 3375377) (lf 3375377))) (node (node (lf 5838675991) (lf 131953878499386) (lf 5838675991) (lf 5838675991)) (node (lf 855786745484361882) (lf 7785406532) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040943787) (lf 15569813524) (lf 16040943787) (lf 16040943787)) (lf 3342661)) (node (node (lf 1319055) (lf 860288693024784392) (lf 1319055) (lf 1319055)) (node (lf 113813212455051) (lf 74770817384456) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990771) (lf 7453250308979743342630) (lf 1990771) (lf 1990771)) (lf 3424633))) (node (node (node (lf 79791760533807327459983364) (lf 100065222246416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 15570821140) (lf 1433647) (lf 1433647)) (node (lf 67626072694859) (lf 114358604693516) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056863) (lf 114361155223602) (lf 1056863) (lf 1056863))) (node (node (lf 13892968591) (lf 119858445107246) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 105015306780722) (lf 1499191) (lf 1499191)) (node (lf 1990891) (lf 1062963870664851468) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 13959594044) (lf 3473693) (lf 3473693))) (node (node (lf 10330428900450345598984) (lf 136353133035596) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564847) (lf 127558315753546) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314358860) (lf 6567788577942053109796) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3490127)) (node (node (lf 2214797329) (lf 127552476405768) (lf 2214797329) (lf 2214797329)) (node (lf 14027432139) (lf 747672309497905160) (lf 14027432139) (lf 14027432139)) (node (lf 13724936103172250566708) (lf 891803990382575654) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 13087719478) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 76972189777932) (lf 15369412773) (lf 15369412773)) (node (lf 8781650092566125297806) (lf 8707664918298619166728) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1693423836756623476) (lf 127554489843750) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 11476787339) (lf 100065759117336) (lf 11476787339) (lf 11476787339)) (node (lf 63225878437907) (lf 114360215920676) (lf 63225878437907) (lf 63225878437907)) (node (lf 1843405) (lf 1044926382410612748) (lf 1843405) (lf 1843405)) (node (lf 8658067577) (lf 101159633649720) (lf 8658067577) (lf 8658067577))) (node (node (lf 10805715081) (lf 136351522422836) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136309) (lf 111057050353724) (lf 66524279136309) (lf 66524279136309)) (node (lf 16040927463) (lf 114360618139668) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 129757942218820) (lf 3309867) (lf 3309867))) (node (node (lf 14698111123) (lf 1008918473160097864) (lf 14698111123) (lf 14698111123)) (node (lf 98530627489893313900199942) (lf 12818743378) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449731119) (lf 7305739405685070168100) (lf 7449731119) (lf 7449731119)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 14631067738) (lf 9463472261) (lf 9463472261)) (node (lf 3825524773) (lf 1062926485121916940) (lf 3825524773) (lf 3825524773)) (node (lf 1080987069898670224) (lf 114358336651272) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8389615675) (lf 93463991844906) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887797112474236461060) (lf 8265105198911463276568) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8929061901273685835922) (lf 105014501081126) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 828739301813977100) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 936859785516105784) (lf 3260675) (lf 3260675))) (node (node (lf 15944596496389) (lf 136351656640566) (lf 15944596496389) (lf 15944596496389)) (node (lf 136351858458776) (lf 122609103093828) (lf 136351858458776) (lf 136351858458776)) (node (lf 136355549880550) (lf 1062950674377408532) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391803) (lf 1062960570519355466) (lf 3391803) (lf 3391803))) (node (node (lf 10537361549) (lf 630578720997998600) (lf 10537361549) (lf 10537361549)) (node (lf 1663051) (lf 6789032397843495747592) (lf 1663051) (lf 1663051)) (node (lf 132507192107241) (lf 936859784173928484) (lf 132507192107241) (lf 132507192107241)) (lf 3441009))) (node (node (node (lf 11208417415) (lf 123151745351715) (lf 11208417415) (lf 11208417415)) (node (lf 12550758539) (lf 12818350100) (lf 12550758539) (lf 12550758539)) (node (lf 16577650839) (lf 1062977064535949320) (lf 16577650839) (lf 16577650839)) (node (lf 70926889558077) (lf 828760192534904882) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5301739535) (lf 963856087936204828) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864357) (lf 1062942977796333610) (lf 64325255864357) (lf 64325255864357)) (node (lf 942183) (lf 76971317428236) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 7785185340) (lf 3490065) (lf 3490065))) (node (node (lf 12282175639) (lf 13825065032) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 108858027163718) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224444023324234301610) (lf 127556636950548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424585)) (node (node (lf 1269903) (lf 74773166522376) (lf 1269903) (lf 1269903)) (node (lf 8634058124478226456770) (lf 127552475791368) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880243) (lf 765703203903062054) (lf 16577880243) (lf 16577880243)) (lf 3539321))) (node (node (node (lf 684626317392527492) (lf 113259361976336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11142328850567594819598) (lf 129757338238996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12765696389844702937114) (lf 6125057699778824273932) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 115457138689183988937637950) (lf 97864320057394) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143082815497) (lf 138550143057966) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107957927) (lf 122607895085112) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929278100447367282850) (lf 127552745013260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 15570206780) (lf 3440927) (lf 3440927))) (node (node (lf 12416393367) (lf 131955220676686) (lf 12416393367) (lf 12416393367)) (node (lf 614467) (lf 13960208466) (lf 614467) (lf 614467)) (node (lf 15906726093) (lf 936839992964333604) (lf 15906726093) (lf 15906726093)) (lf 3277139)) (node (node (lf 10805813393) (lf 1062972116733624328) (lf 10805813393) (lf 10805813393)) (node (lf 13758980237) (lf 747672312719130632) (lf 13758980237) (lf 13758980237)) (node (lf 8121147479) (lf 1062940778772791334) (lf 8121147479) (lf 8121147479)) (lf 9663963152))))) (node (node (node (node (node (lf 155659) (lf 13087473688) (lf 155659) (lf 155659)) (node (lf 303139) (lf 105012755857420) (lf 303139) (lf 303139)) (node (lf 61028197556295) (lf 7453250292487068925960) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130803) (lf 1062940778772856870) (lf 16712130803) (lf 16712130803))) (node (node (lf 1138699) (lf 136349106503696) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 860285396368900132) (lf 96218744414351) (lf 96218744414351)) (node (lf 1126021967331803290) (lf 936838891842076684) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105535) (lf 891810590539431986) (lf 2105535) (lf 2105535))) (node (node (lf 1224996691971784712) (lf 100067638165556) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 100617327796375) (lf 127556168122424) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852564549) (lf 90164517175316) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 108859436351556) (lf 3260709) (lf 3260709))) (node (node (lf 828750302635278472) (lf 138552827412566) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 42336097181701) (lf 15571083472) (lf 42336097181701) (lf 42336097181701)) (node (lf 16980484325) (lf 7453250307880231714852) (lf 16980484325) (lf 16980484325)) (lf 3359067))) (node (node (node (lf 1089541) (lf 589891) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 891789698409218060) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858316945) (lf 936849886690082824) (lf 114912858316945) (lf 114912858316945)) (node (lf 1693423836756607032) (lf 801734199945347114) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 7453250302387237781643) (lf 113259898847256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619602099) (lf 127554355453988) (lf 102816619602099) (lf 102816619602099)) (node (lf 2072781) (lf 7453250294686092181516) (lf 2072781) (lf 2072781)) (node (lf 8657969249) (lf 891813885987291192) (lf 8657969249) (lf 8657969249))) (node (node (lf 1204243) (lf 9298239976024551850036) (lf 1204243) (lf 1204243)) (node (lf 8120639541) (lf 6376013884) (lf 8120639541) (lf 8120639541)) (node (lf 16040911015) (lf 97861098684436) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 114362497794118) (lf 3522863) (lf 3522863))) (node (node (lf 1286173) (lf 1117015860944044104) (lf 1286173) (lf 1286173)) (node (lf 118211393151111) (lf 129757943160940) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943791) (lf 90164517371940) (lf 16040943791) (lf 16040943791)) (lf 3260771))) (node (node (node (lf 1006706695) (lf 15033172035) (lf 1006706695) (lf 1006706695)) (node (lf 162730271342600) (lf 122606552645652) (lf 162730271342600) (lf 162730271342600)) (node (lf 12470512453668972421186) (lf 936859782294880264) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980599003) (lf 936857585553293354) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731940485) (lf 100066027552796) (lf 9731940485) (lf 9731940485)) (node (lf 64325255864371) (lf 127558315458598) (lf 64325255864371) (lf 64325255864371)) (node (lf 193520556818464) (lf 8707691942095406694412) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211529) (lf 1062963873617641528) (lf 3211529) (lf 3211529))) (node (node (lf 10182836929063844724740) (lf 8265060179407863906358) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 14965948484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742763) (lf 13959135252) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 129756331671660) (lf 3350935) (lf 3350935))) (node (node (lf 270351) (lf 860277697908342792) (lf 270351) (lf 270351)) (node (lf 99740291233317385855918146) (lf 936825697433911304) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175177961) (lf 1062963872275464228) (lf 16175177961) (lf 16175177961)) (lf 3178869))) (node (node (node (lf 13745036271623) (lf 85771570872336) (lf 13745036271623) (lf 13745036271623)) (node (lf 1941675) (lf 111063492804628) (lf 1941675) (lf 1941675)) (node (lf 16711950551) (lf 765688905285664780) (lf 16711950551) (lf 16711950551)) (node (lf 14020102025499227553852) (lf 891810587452342322) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 9731956871) (lf 9297969756748374245422) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 97862910705714) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990885) (lf 1044943974596919308) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 114362765885500) (lf 3326229) (lf 3326229))) (node (node (lf 7896026202252887867526) (lf 16643981384) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1423171021246464028) (lf 1062958370959122502) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 68727060930661) (lf 15570960404) (lf 68727060930661) (lf 68727060930661)) (lf 3293515)) (node (node (lf 1826967) (lf 114362028195848) (lf 1826967) (lf 1826967)) (node (lf 1679437) (lf 738665110243147784) (lf 1679437) (lf 1679437)) (node (lf 68727597867061) (lf 828753594928267302) (lf 68727597867061) (lf 68727597867061)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 1134996726765027356) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 738667311078342668) (lf 1351843) (lf 1351843)) (node (lf 114912858300615) (lf 765686711228645384) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880279) (lf 936859784308146214) (lf 16577880279) (lf 16577880279))) (node (node (lf 2885804043) (lf 85772107743256) (lf 2885804043) (lf 2885804043)) (node (lf 1974447) (lf 105014366863396) (lf 1974447) (lf 1974447)) (node (lf 15101288605) (lf 6567788564747913576460) (lf 15101288605) (lf 15101288605)) (node (lf 2056383) (lf 1062963873214988338) (lf 2056383) (lf 2056383))) (node (node (lf 114908697059465) (lf 12080185396) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925158) (lf 122607895478328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638241445) (lf 91263491948564) (lf 15638241445) (lf 15638241445)) (node (lf 3424553) (lf 111058459639876) (lf 3424553) (lf 3424553))) (node (node (lf 6107144219) (lf 138553095848026) (lf 6107144219) (lf 6107144219)) (node (lf 11953940559313576148996) (lf 13960208500) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 801730897652367396) (lf 1957999) (lf 1957999)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 13690830915) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 105012756365324) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353741) (lf 74771354583048) (lf 132506252353741) (lf 132506252353741)) (node (lf 17249018089) (lf 1044936280028676138) (lf 17249018089) (lf 17249018089))) (node (node (lf 15944059559941) (lf 131951596797976) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213615283) (lf 1062972118612672548) (lf 133603213615283) (lf 133603213615283)) (node (lf 1135030266031079580) (lf 801717703512834060) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 17249018081) (lf 127555697410104) (lf 17249018081) (lf 17249018081))) (node (node (lf 5570207763) (lf 12214403126) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297269) (lf 129749620351036) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076870068535266164902) (lf 97864319909908) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309875) (lf 1062958371496099910) (lf 3309875) (lf 3309875))) (node (node (lf 33537319477261) (lf 9298240000213807661152) (lf 33537319477261) (lf 33537319477261)) (node (lf 1035945575395639430) (lf 129750157590623) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855513644349823500462) (lf 909817289648930852) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244397))) (node (node (node (lf 4765048839) (lf 16107044931) (lf 4765048839) (lf 4765048839)) (node (lf 58827831894059) (lf 105015306240020) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 114358336765960) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 8707773023381373927466) (lf 16846250203) (lf 16846250203))) (node (node (lf 13758472325) (lf 112160655638556) (lf 13758472325) (lf 13758472325)) (node (lf 29140480991253) (lf 122606687518758) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843409) (lf 909804095509331980) (lf 1843409) (lf 1843409)) (node (lf 3260685) (lf 127555697803320) (lf 3260685) (lf 3260685))) (node (node (lf 1677910035) (lf 113262180548666) (lf 1677910035) (lf 1677910035)) (node (lf 138001260109995) (lf 129749620613188) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906726091) (lf 111055641018388) (lf 15906726091) (lf 15906726091)) (lf 3227973)) (node (node (lf 86441664369572614215221262) (lf 1004393985495842824) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 630578722407284744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145169) (lf 1062939679798427684) (lf 16175145169) (lf 16175145169)) (lf 3342709))) (node (node (node (lf 40133852274697) (lf 810727102596153360) (lf 40133852274697) (lf 40133852274697)) (node (lf 1941645) (lf 14966980628) (lf 1941645) (lf 1941645)) (node (lf 2039961) (lf 76970377510924) (lf 2039961) (lf 2039961)) (node (lf 1056891) (lf 1062947375842558002) (lf 1056891) (lf 1056891))) (node (node (lf 13892706443) (lf 11677532206) (lf 13892706443) (lf 13892706443)) (node (lf 101167217918116) (lf 105015306502194) (lf 101167217918116) (lf 101167217918116)) (node (lf 1990887) (lf 909804098328018956) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 13959315516) (lf 3375389) (lf 3375389))) (node (node (lf 10330320810210796666888) (lf 119860458373196) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516143) (lf 111063492870218) (lf 516143) (lf 516143)) (node (lf 13429734148749317144652) (lf 15570206740) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408207)) (node (node (lf 2214830105) (lf 74773166702600) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 738665113464373256) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936103172250681396) (lf 8707691956389057855526) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 12080930868) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 860285394758287372) (lf 1351717) (lf 1351717)) (node (lf 114912858267791) (lf 936846588155150344) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577650871) (lf 114360350310438) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403029131) (lf 98966247473176) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 909832139095752740) (lf 32439284441139) (lf 32439284441139)) (node (lf 16980336845) (lf 7453232280287582666764) (lf 16980336845) (lf 16980336845)) (node (lf 1958111) (lf 1062977067354521650) (lf 1958111) (lf 1958111))) (node (node (lf 10805715085) (lf 119858847760436) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 108864469516348) (lf 1515577) (lf 1515577)) (node (lf 7449927719) (lf 828755793682972692) (lf 7449927719) (lf 7449927719)) (node (lf 3162411) (lf 13959594052) (lf 3162411) (lf 3162411))) (node (node (lf 12550643867) (lf 136355548954736) (lf 12550643867) (lf 12550643867)) (node (lf 56630151028807) (lf 15571083346) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584210991) (lf 801730901410463780) (lf 7584210991) (lf 7584210991)) (lf 3408225))) (node (node (node (lf 2483200005) (lf 14362632278) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 127552744841228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1080987069898670284) (lf 1062924286098374664) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1153058410315186360) (lf 127554757820458) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9887797105876965343236) (lf 1008889885857742872) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929061901273753084066) (lf 860285396503117862) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778327) (lf 1044932979480477708) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 1044943977549709368) (lf 3187075) (lf 3187075))) (node (node (lf 97866870866067) (lf 119858981978166) (lf 97866870866067) (lf 97866870866067)) (node (lf 136351858475188) (lf 14966227004) (lf 136351858475188) (lf 136351858475188)) (node (lf 1117024664621465828) (lf 909828284765110292) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473719) (lf 127556905484362) (lf 3473719) (lf 3473719))) (node (node (lf 10478020867438799962124) (lf 15571083327) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1477220814650114056) (lf 6124949611188743929864) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1657395039200723052) (lf 90167738662948) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 16644595832) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 12818284564) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248573974) (lf 127552476299272) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 1062977066817650730) (lf 2072701) (lf 2072701))) (node (node (lf 1140973579) (lf 131951865233436) (lf 1140973579) (lf 1140973579)) (node (lf 33538930286613) (lf 122606955495466) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101206689) (lf 76973599064076) (lf 15101206689) (lf 15101206689)) (node (lf 3408145) (lf 13959200828) (lf 3408145) (lf 3408145))) (node (node (lf 5838921751) (lf 136351925076026) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 14966227012) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16846250187) (lf 129749620391956) (lf 16846250187) (lf 16846250187)) (lf 3162439)) (node (node (lf 1564833) (lf 1004403881100640264) (lf 1564833) (lf 1564833)) (node (lf 129207314784459) (lf 74771354255368) (lf 129207314784459) (lf 129207314784459)) (node (lf 7852679251) (lf 936842192121839654) (lf 7852679251) (lf 7852679251)) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 102264245534736) (lf 84122371432583) (lf 84122371432583)) (node (lf 25841409253391) (lf 15571083284) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033349713947) (lf 127552744226828) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007735) (lf 97862038356018) (lf 1007735) (lf 1007735))) (node (node (lf 7600842263877932630150) (lf 123156980039726) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 122607492825138) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925315) (lf 114358605479948) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 15569928252) (lf 3522845) (lf 3522845))) (node (node (lf 10330428900450345582600) (lf 138552156323916) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1597507) (lf 1062960569982378058) (lf 1597507) (lf 1597507)) (node (lf 139104396091627) (lf 747687702123823140) (lf 139104396091627) (lf 139104396091627)) (lf 3162451)) (node (node (lf 6509830169) (lf 127558315212808) (lf 6509830169) (lf 6509830169)) (node (lf 130306155323595) (lf 936839991085285384) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023543) (lf 909818389160493094) (lf 2023543) (lf 2023543)) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 12483584058) (lf 1335435) (lf 1335435)) (node (lf 1026919682161262724) (lf 122604942229516) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8781650092566125265038) (lf 801715508247674888) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13872528070710259515448) (lf 1062940779310055462) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624270987) (lf 8264961083723387158552) (lf 13624270987) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 122609506484260) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2072801) (lf 8707610877302113878028) (lf 2072801) (lf 2072801)) (node (lf 8658067569) (lf 891813885987225656) (lf 8658067569) (lf 8658067569))) (node (node (lf 114909770817673) (lf 138550545711156) (lf 114909770817673) (lf 114909770817673)) (node (lf 3825655833) (lf 13959159868) (lf 3825655833) (lf 3825655833)) (node (lf 16577798375) (lf 127554757672980) (lf 16577798375) (lf 16577798375)) (node (lf 3326251) (lf 15570206788) (lf 3326251) (lf 3326251))) (node (node (lf 12550627467) (lf 1008919572671742024) (lf 12550627467) (lf 12550627467)) (node (lf 98531217785703672605851654) (lf 7785406546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194347) (lf 936849888569131044) (lf 16175194347) (lf 16175194347)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 14630469699) (lf 11074084997) (lf 11074084997)) (node (lf 2617548809) (lf 105012756643852) (lf 2617548809) (lf 2617548809)) (node (lf 1080987069898653840) (lf 74772294172680) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8255332443) (lf 127554757885994) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731940491) (lf 95667980976156) (lf 9731940491) (lf 9731940491)) (node (lf 1482805) (lf 122606687125542) (lf 1482805) (lf 1482805)) (node (lf 1827031) (lf 7305739392490930634764) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 1044946176572997688) (lf 3285391) (lf 3285391))) (node (node (lf 29139004497941) (lf 138550679928886) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 13959422020) (lf 1531963) (lf 1531963)) (node (lf 136355549880548) (lf 101162854842388) (lf 136355549880548) (lf 136355549880548)) (node (lf 3440955) (lf 15570960466) (lf 3440955) (lf 3440955))) (node (node (lf 10805813389) (lf 1004379691844468744) (lf 10805813389) (lf 10805813389)) (node (lf 50033081294923) (lf 630578718649188360) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194349) (lf 1044946175230820388) (lf 16175194349) (lf 16175194349)) (lf 3457393))) (node (node (node (lf 13355901063) (lf 136347495497763) (lf 13355901063) (lf 13355901063)) (node (lf 15772115115) (lf 6375899156) (lf 15772115115) (lf 15772115115)) (node (lf 1108007568553853078) (lf 127552476577800) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889492541) (lf 936849889508655154) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3154239499) (lf 1008892084880998428) (lf 3154239499) (lf 3154239499)) (node (lf 64325255864341) (lf 105014769909802) (lf 64325255864341) (lf 64325255864341)) (node (lf 942187) (lf 127552744620044) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 114362497417276) (lf 3522833) (lf 3522833))) (node (node (lf 12282159251) (lf 14362001480) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504349) (lf 122608834723910) (lf 33539064504349) (lf 33539064504349)) (node (lf 1941613) (lf 108859436351508) (lf 1941613) (lf 1941613)) (lf 3457353)) (node (node (lf 1564827) (lf 122604673794056) (lf 1564827) (lf 1564827)) (node (lf 8043708269824413548682) (lf 1062924286098046984) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315699) (lf 801731997163995174) (lf 16846315699) (lf 16846315699)) (lf 3187075))) (node (node (node (lf 79174032212100) (lf 117657408552976) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 12818743316) (lf 11745452199) (lf 11745452199)) (node (lf 16846119115) (lf 6789140486433576091660) (lf 16846119115) (lf 16846119115)) (node (lf 2105595) (lf 936857586090164274) (lf 2105595) (lf 2105595))) (node (node (lf 10035172900632860393480) (lf 918829986596061230) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957911) (lf 1004411580903374904) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876069) (lf 1062926485658894348) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 129750157590588) (lf 3490079) (lf 3490079))) (node (node (lf 101715631349897) (lf 136353267253326) (lf 101715631349897) (lf 101715631349897)) (node (lf 680003) (lf 13959422034) (lf 680003) (lf 680003)) (node (lf 139104396091621) (lf 1044926384021225508) (lf 139104396091621) (lf 139104396091621)) (lf 3293523)) (node (node (lf 10805780625) (lf 74774575833096) (lf 10805780625) (lf 10805780625)) (node (lf 15906513101) (lf 6567806576947399835656) (lf 15906513101) (lf 15906513101)) (node (lf 8121147447) (lf 91267250225190) (lf 8121147447) (lf 8121147447)) (lf 10939924496))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810737553593761820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 76972189450252) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 936842190108573704) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130791) (lf 91267250290726) (lf 16712130791) (lf 16712130791))) (node (node (lf 1006739467) (lf 138548129792016) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 860288694903832612) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843419) (lf 1044925282898968588) (lf 1843419) (lf 1843419)) (node (lf 2056439) (lf 909824986767245362) (lf 2056439) (lf 2056439))) (node (node (lf 1224996691971768328) (lf 819754093060210740) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968418983) (lf 127555697631288) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564517) (lf 114360215437332) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 114362765885508) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 123159932829786) (lf 1269787) (lf 1269787)) (node (lf 11953940561512800755778) (lf 129756332286060) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676941) (lf 936842191987621924) (lf 15906676941) (lf 15906676941)) (lf 3391835))) (node (node (node (lf 872488965) (lf 1597512) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 909804096918732812) (lf 56628540203047) (lf 56628540203047)) (node (lf 132506252353743) (lf 1044936277746974728) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130793) (lf 828755794488393770) (lf 16712130793) (lf 16712130793))) (node (node (lf 1155085) (lf 117657945423896) (lf 1155085) (lf 1155085)) (node (lf 100617462112403) (lf 127558315442212) (lf 100617462112403) (lf 100617462112403)) (node (lf 1679517) (lf 936842190377009164) (lf 1679517) (lf 1679517)) (node (lf 17249050873) (lf 909828284765208632) (lf 17249050873) (lf 17249050873))) (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119897) (lf 14965948476) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577781959) (lf 114361155076116) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 127556637048902) (lf 3162419) (lf 3162419))) (node (node (lf 15944730714125) (lf 8265069198701746569292) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575865442498) (lf 15570821236) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911055) (lf 114360215633956) (lf 16040911055) (lf 16040911055)) (lf 3309923))) (node (node (node (lf 1543577607) (lf 15033983072) (lf 1543577607) (lf 1543577607)) (node (lf 162731479318536) (lf 105014500835348) (lf 162731479318536) (lf 162731479318536)) (node (lf 12470404365078690807826) (lf 1044946173351772168) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980598971) (lf 1044943976610185258) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537279629) (lf 819740898920677404) (lf 10537279629) (lf 10537279629)) (node (lf 33538661834789) (lf 1062954526560845862) (lf 33538661834789) (lf 33538661834789)) (node (lf 1585337444088922144) (lf 828739305035202572) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3326217) (lf 114361558270008) (lf 3326217) (lf 3326217))) (node (node (lf 10182836931262867980292) (lf 9150503894947532996662) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550600218) (lf 15570821188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7181262891) (lf 15569747988) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 129757942218834) (lf 3547567) (lf 3547567))) (node (node (lf 221207) (lf 738665112055087112) (lf 221207) (lf 221207)) (node (lf 99739700883462732043010058) (lf 630578720125583368) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248952557) (lf 114360216092708) (lf 17248952557) (lf 17248952557)) (lf 3228021))) (node (node (node (lf 1140924423) (lf 702640711539064848) (lf 1140924423) (lf 1140924423)) (node (lf 11476967565) (lf 111057050353684) (lf 11476967565) (lf 11476967565)) (node (lf 15101255833) (lf 801717702841499660) (lf 15101255833) (lf 15101255833)) (node (lf 16980599021) (lf 114361155158066) (lf 16980599021) (lf 16980599021))) (node (node (lf 11745239183) (lf 100067235512366) (lf 11745239183) (lf 11745239183)) (node (lf 101716973740197) (lf 105015306387506) (lf 101716973740197) (lf 101716973740197)) (node (lf 1876163) (lf 891789699818504204) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 127556905418812) (lf 3424537) (lf 3424537))) (node (node (lf 1253401) (lf 16912449608) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 108859436556358) (lf 1564735) (lf 1564735)) (node (lf 62129722662989) (lf 129756331606036) (lf 62129722662989) (lf 62129722662989)) (lf 3342667)) (node (node (lf 1564815) (lf 114358336872456) (lf 1564815) (lf 1564815)) (node (lf 59928551710789) (lf 936838891573641224) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528306044981) (lf 828753595465138214) (lf 66528306044981) (lf 66528306044981)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 11678277678) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 860278797688422412) (lf 1368227) (lf 1368227)) (node (lf 131405666967755) (lf 801715504489578504) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880247) (lf 8707773021182350671910) (lf 16577880247) (lf 16577880247))) (node (node (lf 5033287691) (lf 702645109585575960) (lf 5033287691) (lf 5033287691)) (node (lf 1974417) (lf 122606552907812) (lf 1974417) (lf 1974417)) (node (lf 1794253) (lf 6789149493632830849036) (lf 1794253) (lf 1794253)) (node (lf 2023663) (lf 114361155616818) (lf 2023663) (lf 2023663))) (node (node (lf 14026940559) (lf 112162266251316) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925142) (lf 12818350140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906676901) (lf 91264028819476) (lf 15906676901) (lf 15906676901)) (node (lf 3457321) (lf 13959315524) (lf 3457321) (lf 3457321))) (node (node (lf 6107389979) (lf 131956428636256) (lf 6107389979) (lf 6107389979)) (node (lf 11953940561512599404548) (lf 13959594079) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211051) (lf 801730898189238308) (lf 7584211051) (lf 7584211051)) (lf 3539291))) (node (node (node (lf 1409392645) (lf 13691805772) (lf 1409392645) (lf 1409392645)) (node (lf 127005338427527) (lf 76972189958156) (lf 127005338427527) (lf 127005338427527)) (node (lf 123709085556881) (lf 114358336585736) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185273) (lf 93463052255274) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 42333143965709) (lf 136349643374616) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816619585683) (lf 105014367256612) (lf 102816619585683) (lf 102816619585683)) (node (lf 1826911) (lf 801717704049704972) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 1062950674377506872) (lf 17248952545) (lf 17248952545))) (node (node (lf 5570453523) (lf 112162400469046) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297241) (lf 129749620613180) (lf 136901614297241) (lf 136901614297241)) (node (lf 136905372803303) (lf 101159096746004) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326259) (lf 127557309120586) (lf 3326259) (lf 3326259))) (node (node (lf 33537050976269) (lf 9298276037806919712880) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 129757338304620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 114360215699492) (lf 1974385) (lf 1974385)) (lf 3260781))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (node (lf 10994520702000933650442) (lf 105015708942356) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 65426781003847) (lf 127557308579848) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250171) (lf 909820591002435626) (lf 16846250171) (lf 16846250171))) (node (node (lf 13758603405) (lf 113260167282716) (lf 13758603405) (lf 13758603405)) (node (lf 64324987412517) (lf 860288695306485802) (lf 64324987412517) (lf 64324987412517)) (node (lf 2105569) (lf 114358605021196) (lf 2105569) (lf 2105569)) (node (lf 3293453) (lf 1062950674914705464) (lf 3293453) (lf 3293453))) (node (node (lf 1677910023) (lf 119859250413626) (lf 1677910023) (lf 1677910023)) (node (lf 138001260109979) (lf 129757338239044) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906726059) (lf 13959200788) (lf 15906726059) (lf 15906726059)) (lf 3260741)) (node (node (lf 1319067) (lf 860280996443275272) (lf 1319067) (lf 1319067)) (node (lf 120410416455883) (lf 738665108095533064) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248952529) (lf 6789167522324991524902) (lf 17248952529) (lf 17248952529)) (lf 3252619))) (node (node (node (lf 4899086345) (lf 8264952072126085890064) (lf 4899086345) (lf 4899086345)) (node (lf 15906152589) (lf 6376013844) (lf 15906152589) (lf 15906152589)) (node (lf 136354475983000) (lf 891789696731086860) (lf 136354475983000) (lf 136354475983000)) (node (lf 1056887) (lf 97864319991858) (lf 1056887) (lf 1056887))) (node (node (lf 11745222791) (lf 112161863598126) (lf 11745222791) (lf 11745222791)) (node (lf 12148162724) (lf 122607492546610) (lf 12148162724) (lf 12148162724)) (node (lf 1892547) (lf 114358605201420) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 15570960444) (lf 3391773) (lf 3391773))) (node (node (lf 10330428900450345598996) (lf 123158993305676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564859) (lf 111057050419274) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314408012) (lf 129750157590548) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3440975)) (node (node (lf 2214830097) (lf 122604673974280) (lf 2214830097) (lf 2214830097)) (node (lf 1495237412451287052) (lf 6789149491433807593480) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13724918087124272316468) (lf 828753598686363686) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (node (lf 10773348927598900822020) (lf 860288693293219852) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8781650092566125297862) (lf 801715505965973512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150697582724241866934) (lf 1062940778772971558) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476770955) (lf 810731500642664472) (lf 11476770955) (lf 11476770955)) (node (lf 63225878470707) (lf 909817291058266148) (lf 63225878470707) (lf 63225878470707)) (node (lf 14698520733) (lf 936839991353720844) (lf 14698520733) (lf 14698520733)) (node (lf 1958079) (lf 127555295150130) (lf 1958079) (lf 1958079))) (node (node (lf 114909770817677) (lf 123157382692916) (lf 114909770817677) (lf 114909770817677)) (node (lf 3825655861) (lf 108858027065404) (lf 3825655861) (lf 3825655861)) (node (lf 7986798663) (lf 93462515236884) (lf 7986798663) (lf 7986798663)) (node (lf 3244331) (lf 15569928260) (lf 3244331) (lf 3244331))) (node (node (lf 14698127515) (lf 138554572243056) (lf 14698127515) (lf 14698127515)) (node (lf 56630687899719) (lf 129755190755410) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927759) (lf 828752495416639524) (lf 7449927759) (lf 7449927759)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 127558315245580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1008921229322190992) (lf 74774575808520) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056315) (lf 909820588183814186) (lf 2056315) (lf 2056315))) (node (node (lf 9887797112474236461066) (lf 8265060162915189489688) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8929043885775664726162) (lf 860288695038050342) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778319) (lf 8707664920497642422284) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 8707755016679445807160) (lf 3219847) (lf 3219847))) (node (node (lf 15944596496403) (lf 123157516910646) (lf 15944596496403) (lf 15944596496403)) (node (lf 1116994424628740248) (lf 122608834625604) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 131957033582820) (lf 114361557778452) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522871) (lf 1062977068965134410) (lf 3522871) (lf 3522871))) (node (node (lf 10478020865789331144716) (lf 15570821215) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 180324806475784) (lf 6272523563778688778248) (lf 180324806475784) (lf 180324806475784)) (node (lf 202318730371182) (lf 936857585150640164) (lf 202318730371182) (lf 202318730371182)) (lf 3375473))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (node (lf 12550791339) (lf 6375833620) (lf 12550791339) (lf 12550791339)) (node (lf 16577650887) (lf 1062924286098554888) (lf 16577650887) (lf 16577650887)) (node (lf 68727732084845) (lf 1062942978333311018) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1140973575) (lf 136349911810076) (lf 1140973575) (lf 1140973575)) (node (lf 64325524332597) (lf 105014769516586) (lf 64325524332597) (lf 64325524332597)) (node (lf 876645) (lf 891789696731480076) (lf 876645) (lf 876645)) (node (lf 3440913) (lf 15569813564) (lf 3440913) (lf 3440913))) (node (node (lf 10268893331) (lf 138550948364346) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078618) (lf 114362498408518) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846250155) (lf 7785185300) (lf 16846250155) (lf 16846250155)) (lf 3211591)) (node (node (lf 1826977) (lf 74771019038728) (lf 1826977) (lf 1826977)) (node (lf 129206375243915) (lf 891787497707831304) (lf 129206375243915) (lf 129206375243915)) (node (lf 7852679219) (lf 1044928583178731558) (lf 7852679219) (lf 7852679219)) (lf 3473785))) (node (node (node (lf 84122371432581) (lf 9664266256) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049810471) (lf 129755190755348) (lf 61026049810471) (lf 61026049810471)) (node (lf 12765696389844703002698) (lf 1062926485121302540) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007727) (lf 127555294756914) (lf 1007727) (lf 1007727))) (node (node (lf 1187857) (lf 131953073193006) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 105015708975160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925283) (lf 127552744734732) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 129749620506684) (lf 3359007) (lf 3359007))) (node (node (lf 101715094462601) (lf 117661569302606) (lf 101715094462601) (lf 101715094462601)) (node (lf 565315) (lf 111063493148746) (lf 565315) (lf 565315)) (node (lf 16175177963) (lf 747687702660694052) (lf 16175177963) (lf 16175177963)) (lf 3195219)) (node (node (lf 6509830161) (lf 1062954524547579912) (lf 6509830161) (lf 6509830161)) (node (lf 114912724082829) (lf 1044926382142177288) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147507) (lf 114360349851686) (lf 8121147507) (lf 8121147507)) (lf 3539327)))) (node (node (node (node (lf 1597579) (lf 13087752250) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 105012756250636) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 828737102253850632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515448) (lf 801734196724121642) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11476885643) (lf 102264782405656) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319406406334308386) (lf 105014366978084) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1843357) (lf 747674511742386188) (lf 1843357) (lf 1843357)) (node (lf 8658067553) (lf 114361557811256) (lf 8658067553) (lf 8658067553))) (node (node (lf 14026940553) (lf 927840484519903284) (lf 14026940553) (lf 14026940553)) (node (lf 8120639543) (lf 13960208444) (lf 8120639543) (lf 8120639543)) (node (lf 15638257863) (lf 93466273333268) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 129750157590596) (lf 3359023) (lf 3359023))) (node (node (lf 14698111115) (lf 1008923970718318664) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821732469624815622) (lf 14966227026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194343) (lf 1044936279626022948) (lf 16175194343) (lf 16175194343)) (lf 3539297))) (node (node (node (lf 11074117765) (lf 14631329882) (lf 11074117765) (lf 11074117765)) (node (lf 3825524745) (lf 76973599350796) (lf 3825524745) (lf 3825524745)) (node (lf 63228026216531) (lf 127552476184584) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255135803) (lf 1062942977796112426) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537246859) (lf 783712101901647900) (lf 10537246859) (lf 10537246859)) (node (lf 33538930286643) (lf 122609506500646) (lf 33538930286643) (lf 33538930286643)) (node (lf 1827023) (lf 7453313345080875483148) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 8707773031077955321912) (lf 3293443) (lf 3293443))) (node (node (lf 83417800140907063963435012) (lf 918834384642572342) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064487979) (lf 14966980676) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925227) (lf 4563894292) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 129756331606098) (lf 3506491) (lf 3506491))) (node (node (lf 87971467575436) (lf 105012487421960) (lf 87971467575436) (lf 87971467575436)) (node (lf 58829979623499) (lf 630578719186059272) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194345) (lf 8707773020082839044132) (lf 16175194345) (lf 16175194345)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 6641512492847125954576) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 14965833748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1843415) (lf 1062924286635638792) (lf 1843415) (lf 1843415)) (node (lf 68727329366077) (lf 1044936280565547058) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3154239495) (lf 1116978477548503068) (lf 3154239495) (lf 3154239495)) (node (lf 33538661720085) (lf 122606955954218) (lf 33538661720085) (lf 33538661720085)) (node (lf 106994141370981130044981282) (lf 1062926485121695756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 127556636950588) (lf 3178773) (lf 3178773))) (node (node (lf 12282159239) (lf 14630469704) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 127556637941830) (lf 68723570860085) (lf 68723570860085)) (node (lf 68727060930667) (lf 127556905418772) (lf 68727060930667) (lf 68727060930667)) (lf 3539273)) (node (node (lf 1826971) (lf 122604673859592) (lf 1826971) (lf 1826971)) (node (lf 8634004080183119200394) (lf 74774575480840) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 137455464243378) (lf 801731997700866086) (lf 137455464243378) (lf 137455464243378)) (lf 3219847))) (node (node (node (lf 83572078723204) (lf 119856431841296) (lf 83572078723204) (lf 83572078723204)) (node (lf 11745452175) (lf 14966226964) (lf 11745452175) (lf 11745452175)) (node (lf 14698504347) (lf 738667308729532428) (lf 14698504347) (lf 14698504347)) (node (lf 2105591) (lf 891810588257730610) (lf 2105591) (lf 2105591))) (node (node (lf 10035172900632860393480) (lf 1008901980485648430) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 114362028589112) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852630117) (lf 801730896981164052) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 909835981346619460) (lf 3522847) (lf 3522847))) (node (node (lf 10805780617) (lf 138552290541646) (lf 10805780617) (lf 10805780617)) (node (lf 1630403) (lf 14966980690) (lf 1630403) (lf 1630403)) (node (lf 16175177957) (lf 8707610890496253411364) (lf 16175177957) (lf 16175177957)) (lf 3342675)) (node (node (lf 15100813465) (lf 105012488208392) (lf 15100813465) (lf 15100813465)) (node (lf 14027432077) (lf 6789167505832317108232) (lf 14027432077) (lf 14027432077)) (node (lf 7986896983) (lf 114360349917222) (lf 7986896983) (lf 7986896983)) (lf 9664225296))))))
set_option maxRecDepth 524288 in
private def p30907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83410e441f897e107a1f1c38107c50f761c083dc87b70e041ed4419897e106220bc4bf082d107625f841c861b0dc4186431186e20c42189c37106250d6e1b7835a86ab0dbc1aa435386de0d4a11bc20f046d08ce10782328473083c11c427f842209fa159c21305650ade10982b68463083c11843ad86fe0eb222ec4bd08b90c2e1b8830a861f0dc418742bb84260aea15ac21305690ae610982b884bf084412f43af86fe0eba1d5c37f07550e9e1bf83a687530dfc1d443df87020f7a1f0c38107c1121625d84849da70e04769504986fe4122821c32f20853e2e1b88f8a8ae7083c2b9506582560a847f58146a0c71e5c373c7d50dcd1be637c81cca0c300dc1c6505f828e41767fb838ca0b704b4813470d8faa1c32399c7d50e65416682785eea0af06540df5055846208cc00484e10439414e2f79051871a413e3a887caa09b04ac8134c9d835e3272825c6e30f9515f629485210c6915d62ba857d09f5412602f852b075d411e10986470c820aea075c0ef01d6008a1c6c3770719411627780191f8d410e1b8860b02b60c3a820c8a1063a24b281fc18b036540f62858538a07707c43cf81b30deb1d1c37a503983fa061281bc64706a9132e25884caa06b148429c459d8b3e167427d503386e2056c18550318f2e1f4e3ea87d2a05f0ca418f889aa05b30cc5e481af17b540ae2908534a0530f9c1f68ceca04f0ddc01b81451fee0e3249dc93b115d40960c980bf037d408e35485810cd540861c0855909f50d5e1b78356a03f073c0ec81848e3b151404484df04a61ea43a2871c92770c7449d501d83ae07940c2501b80a608da80cc5290a4a1a62150c20b0541405e0fc8184a02b191c1ab50138622056c0af807ea023083c29082329ecf16dc38fcf670e3d403e06c827a86b30dbc1ac500d86de191c1ac500b811215140589007a00e40222d4c5a90b4a13ea804c2090112095235ac6b51d51401e3bd86c886330c6480389050642246a803c3191129401634e86629ec30dec2a38f612001400e019838ea00308240488254871f14041c746b587da14042a283770412022401986b48ea31e443a84fff825a00d41728f811ffb3dec0a246e38f221b8a7fdc5cb0b7e1a627fcc3290bdd3fde3a986e58e8a1b927fac4eb09da194a7a5c52b1e9508be3468689045e0a227f9c59506da036413c47b98b6a1f8c3f287b89fe312c435284c89fdf09a46644fa789fe3e9a7f6c77b0e013fae39386de9fd33f2435386988c5f0dfc25f84bd075d18a6314862f0d313f9e04882528e4f1f743934fe583fa3f8e07481229fc33f84120823f1aed3f866f3823d1b313f7e7ef85070a063c7a7efcdb309fe36d23a5c74b1e2614147a2474b89fe140478a42f786d60bda362c02d071601cc362874a9fbb00b41c54fdb86fe016407983ae846b083c02f828304693f6604c83dc9faf065c0c983dc9fab1fb438f4fd383aa079c0914fd18f2a3f3e3f286ee9f9b1a94258859308163f2e2db8f670ed53f26321864109f53f1e10782349f8b02641ef4f4b841e3d2a7dfcf311e263efc7834f319e620fa41f38cf29e633cc41f68ce89f8708f46e24c45987631441f38c449f83063423d4fbf87d60f9c66c4fbd8b2a16da7ddc595044209ea20dc4bf01e6106a7dcc09907c13ede61d8c5107da2f123cdc79d0f353ed631f818f06893ece1b7864f0b3a1a627d8c4bb06de194434c4fa589be3e942b84faf85a204ac0a34fad863a24ba3efc519009a0e7a362c7df0d893eae32386989f531eb4381438786ee0e1a7d3c65f0ae13e963d587dd0f413e8e1028031042d3e862a1856c9f3f08147cec2e1042d3e6e1bb838e9f3315142b64f978cbe15ba7cac38b1f2715c47c8c74d0f5b1f3c3d64f8f85c23e3632f85f08e2b1eac2b646bd8d7a1f242f846b584aa1c5435a8749071d3e2e30a8163061d3e2608f807c8ec31d843ee87489f0f141401b838e9f0b177432882b89f0704b40a34f818a0e0b9410b44c783e2073426386f70fda1e4a7bfc37d0baa04b42254f7d828e3dee38286e18f6a1b827bcc7610fba1b22374c1530bf605cc31186e90f3a1f627bbc36b02a217f417c80838c461cc43f687d08103020c00480809eeb14cc7b9c6270c5a1a627b8c3811ee115ce290830100b608da2b7c57309ae15ba7b8c55901460f7a20dc5ab08353dbe25f85ab083d3db60ad832b03093dae25f841a9ebb3d7438a4f698cf616dc3f58f678fda1eda7b2c7dd0ec11d5635a87549ec715142a18d848ef71f7438a47578d7a1dea395c6bd0e551ade35b87569ec30f24360871a9ebf15c43b08f5d8fba1eaa7adc69d0b6d3d66286850f1e351d962e685368d831b043b24f578e521c5e3e787169eab041c7a9c7990db31efc36c4f5182be05740114f4f82b2055c0114f4d81b204127a5c05f046d0c9e39c87ed0fc109fe04d827f04bd0c6e192831712750c6618c83270636226a18cc93b063222ba769c193032e0f8275fc6830d020dfc1c0841e9d4f3b4c75f83ed1d4d3b4e1f583e91d5d362e1f68ed28583083c27682b104710afe15f8f4b1e9a36ac1608e6e857f362c16b82bf05a636527a6c2c505b636327a5cf4b1b173d3416582e11b153d366d182c71cc13d2e6cb8e59059e3a8a1c4c37707112ece5d98f4b004e00ac6304f4b97662f3c0188bb0976700a401780351765) (ReplayFast.packedGroup 6 0x44e63cb87990fa61ef431186790b6144de3de86f2a12b07c40c69094a25f0c8489751258fa2062c1b0863b224944d60b1845ca0df18e4837513383ea05ca898c5fb0c3d44be0a8912aa25b06440df512b8d4643460fa90d0a2530dbc0ca81e8a20306541ac42c185824402893c5ab01e610721e9c0ed07a50bde0aa82f6a24b1ce41a34fe78c7e42ea49dc5690d3a07c47b0893b20dd14f60f7869d015e3f9a29dc53b09c214f2891cf53020544860fb909aa23f01b40b9511d838e0d1a88dc13d03da06ca88cc1f11ec1445e31c86648ee31dc43cc50d58616183c15c47378e6e1faa837c69f20dd0bde30182f68ddf1bbc0b9476fa1aa1dba85ec18b0c7642f40da46ef8dce1bba49dc7990cee24ea88ac0b50d7f1b443a941898d7e1c6a09cc139031101e68098078a0db41b42655113a1b6132a3c3c7870f2944460fc81bea21f07cc886c06b0209442e06d8102a213433c1c64fe78ad23f9a883c5db0c2d053e2868538829b053c0a682a10e561aea86cc18b21b144160c88193004543661b090d8a2070e4420f5101860a0ada87fc7870ed943f6037907aa1f7132c8318174a1f315c487bc6d10f6543d612f8270a1e71a94878d0db200143be23580808c1b183434c50ed877a43ae2cd8408a1d3176c34c50e78b3609e2872ced3083d438e01980b8a1c3155c12f50df8d661c0410b4fe781b216547f350dd8f2e1d6c1db459986c2166286dc7990f7a3ef286cc63b068d435e3ae8798a1ab1e0c22a50d380da0412842d0850b694346265906302e5433e3848752a11b01b484650cd9faa1b4a865c1e10309432631f83bd08f5096612c855aa18f3d4418850c581c2102a861c651090906260c481b2a18315fc27d45998c76062c1b4869f03e212c43c987950e723f3c3e48347068a06cc0da86650cc61fdc04485450bae04ac057856d0f561dec39386ff04a60a8430085990f4542fe0ad830ea13b164c84e50a78ad21a740c68639077a1994853847aa17b19943f4c6f50fd141e60da9079020542ee0c7847aa173056c18850b780a63f1a85ac5211f8d42ce0c18080a163054c0b950af8b261022856c52b075942ae0ed8122a15318e423d50a78e8a1f9a852c5030ce3419c7d4857087a70f4c05245b9879e106a2d9c5b90ce216ca851c1f10995428601e821ca13f1e6c391509d81b6102284dd08b0209426636c8104a12f1ef42db5095836a424e7e884caa123164c1c9840aa11f00f4817508d820e422e36c8799099542261c983b6a10f404c03e50858996420e3cd87c0a1031dac369507f823e020283ec59b04f5406e290901aa0f704147ee85b6a0f31b6437950778eae1d3a83ac7b50d7541ce1f48daea0e3051c00280b8a0df132c332906d8f921e52835d00120a73d4c082502f8a1a0872809c04f00a207a2807c6bf0df5400e28585349eab3d548004fff839a1e9a7f3c1030b6a3f7636e87c29f83168420e4faf802601e27cfc50520a53e563da84de9f1f16842e84f818c721e727bbc0db02093d8634f84ca92771ef42da47418e821e7a3fbc66309fe199238ec2090e39131e25884c68feb0ddc7ca47f386e2404a362c3770d891fc62838f8e8fdf0c847bb47ed87da400a3f2c0911ec11f8e1b6900e8fbb40bc49d47d5840a3ffa1c7c377071d1f3e1bb8fdc8f7f151c7f3479d89663f023c8c0351f011e362838f9e8e8f00dc7d7429d84160a7213cc36d04f10946104825084ab082412a42538412094a1e6c37b07990e7e1bc839e85f30dac17c427b86da09ea1e4c37b0791093e104824e842f081410b42a384160a8a14fc20b053d0e2e1bb838a88930df4224439b86f20e6a1cec37907390e861bc83a0888b0df4222444786fa111a23dc4b308f5102625b840888ef12cc23b46f78e8e1bda3a0c7470e811cde3a387368e4b1d1c39247138e8e1c4a375c7470dd51b763a386dc839b1e740e647738f3a1dca3a2c79d0f191b6e3ce86da800f1d1400347098e8a1c22368c7450da11b1e3a286c68e5f1d1439746bf8f221afa367c7910d9d1df63c8877c8f7b1efc3de47718f7e1dc23aec7bf0eb91c863df87208e1f1efc38747838faa1e0a3adc7d50eb51f263f287e28f0f1f943c347698fca1da239dc7e50e751e8e3f687a28d871fb436147858fda1e123c0c7ed0f011dae3f6876a8e731fb439c47318fda1cc23dac7b50f911d8e3e787628d971f3c36546ff8fba1bfa359c7dd0d651dd63ee87748cf71fcc33d47eb8fee19ea3d4c7ef0cf51e9e3fa867a8f4b1fc433d47a38fd619ea26fc7a509bd1e863d184de8dff1e8426f46fd8f52137a37dc7a709bd073637e81cc8def1bfc0e646ef8df60732361c6f70399001e36180068d7f1afc00346bb8d76001a35cc6b9000d1ace3598006899307c425884c90f2a1f94377818b03661f8c31d86630f2641a63f6873905a20d127cec20509fe3e721a4c36906910d161b48344868f0da41a34479896611e2229c4b508a5115625a8454881712dc20543c786f60f1a1e5c37b07950f161bd83c488970df422544c38962130a262c4b1098940de1b79036a037083c80d50218422408280ac36f202940060fb8ff0845f151c80040ef81de08ba7ebc3811fad3f661c08fd89f730e047dc4f8786ee3e1a833c5031f453e161098f849f6b0da47da4fc587023f123efc3790fbd0a261b98288843b)) (q (ReplayFast.packedGroup 6 0x2a442d78a99152a046420684388efb13cc04b8a830a8a13942768a9f0baa0af4544865f0be217a43e3877d0f5a112c7d3847107ca26fa516c5d50ea228b41f28f868bd31ec43e5856b0bd216bc30c8533154528b63be875108963e1c23889bf87ce3ee454a49b3955e290c54489bf136627ae1368aa8937f1a3434289b784da19aa1b3c36722b126ce171865f12390d9e1b389b70fb226cc4df8269140926fe342855d0d1a19ac15e89bf04d204b42ea81d503ba28640df8f8d0f8a1f2c3ba875108963e1c23883e5095a133451449bf84d228b24dbc26b04d228e23ecc08f0fb2141454689b384d2287a3ecc08f155e0d9e1348a3c811f023c284850716a1023e1b387d9136e28f41b387d9136e281401c82e5145a26cc14c8207011d26de01c8299040e26fc4f589b717262e9c172808f8476023a527c23b160927ae01c829913d618645bd8b9b172e08f44ff8a4f042d2e5e16f8b3096f70b9414c820706e61e4438287b5052217bc2e685d516f527ae4f58b96a2cf13b42728538959300ec5645157801a006c0684a4f8076020403e81670086293a5cbc2990476455c8b08afe96473e6c7c8856c93d700e41b889eb17360ce419a8167057a459a527c3770532081c1b783710e021c1c35986e30ea202140a281411f360af40d283e50566003406849eb86de0dc452785d30baa0aec0068015053201f411e89ea949f00e41b8833902ce1f54591826d172e1fc455b8f9c937f29cc8ce8a4f0c660a641b88339030608f44df49b18e0e1d447cd47d9853208ec3ec492786c2249a3ecc367053208f43ec8a05022226fa3ecc2990072081c3ec89b3145a28f4172808f811e1e423ecc299047a26c417287d8936304444ff47d9853208f401c8217022226c404789ea86cf287c52d91932321023e2ea812d06fa0a6410383670e021c1c38287750dc61ed4224844b1f0605142f785f10bf6054c31c818d03da1a6c31186e90fb201243a281cd0d66023c23d519d84760a628c9c2e516a146461368b4b161e00d45a082170e0a1ed45a88f8d8baa3e3204bc36f06e6025a8c3c3ff0879455e14c823b047a274a5a3c36f06e6153c04b465b9f5215b214cc65b22ae0a62519c0c905210a6614c9187146608548cd4299a30e28cc4f8802b0cb60a648c982168533461c383875105322d1a8bbc08b07910a66519802b05320f948d1838a96bf0cfc8bb4a3394662d7a8c0d1710e361b3c8b94b5fa30e2d1a519d18705320f9432d918122ae2d7c55189f1076246743e78261232209ac134874915b22bc45d08b2914661dec8b851a3a30e196c8c083b116bd468619f8ad696af0ec45ab42998cb645f414c519f89e6097a5cdc12d1735463e30c85ee8f4302240458ad7231a2ce214cc65b231e0a641358ba0853346745a3826115b208248c08b5f22ae27c41d8804b005a0ddc1b883730a8a08c41199191002613ac2898af105322dc41ef8403073a1adc3d085d9172546765a38505174d463e8c7919b968e1424551518f8cb6463c551915723022d7c5a389f10762012c01c837106e608c41199191002613ac2898af106de0dcc12f8ad9042e2ca4380833f0ef61d54117839d16e2100c1ef519989d6162a38fd1530e3e1f8a8cbc6850d2618d218cc61906320cdc57c5195858e2c3a8c7c2bd231e464c5428aaf05a2290a8c9c2bd23260b1c5945193a31e2bc28c8c36f06e20dcc1188015057613b4119518f86de0dc41b982b5056613b400a8238812f025c12f4929811202d214dc4cd08790a662a2837704160dbc1b883e701220e2c3a486ff0d660a6c14c8928a31b0dbc1b9918b8ab2028c12f5187a2fa196a4a3d187128d462627583dea30f0c844b95185825a175422451838efa1c1a8c0c37106e614ac02f8238a2fb0dc41b99010959301ec561c01301a12b067cd8ac30ea52aee2e6843495731b3c05c4ab5881a3dc2540c0550759291e04885470795283e04580b88cb7283c540865b0a122aea32dcac9141e2a0455a82bd148e00d410b87050f6a1c1c371836f06e245f455c8ac11f061f542f885ef0cb60d843f78926a2ff15342c5517d8baa2b028bdc7ad0ad545e68b680b4a2ef000400182551eae0a8a392c7250fd5283e1348a0ea2eb175c095917505421cb439386e30f8a3fe67fc8144a2eb0c7418f8ac7828a412c2f74a0f948e283c0ea81dd04d62ae40df81af15722b1c3468685159219ac32f88d8a2e7022405c5171867e45be2a29008a2db1b2c381439f80960e7a8b5c51f075945a62ec812f08912ade3da8704956b2adc1b88ac9148e2ad4482515986de0dc415a82b309ca003410e4ab5a2b20b4455a5167828a1b843828216a2cb175c2f751638a0e175c8aec5ef0f9a2b0e3848216956f2adc8ae8633158545861b9811f22b717341484ab7a2b62adc8b0846d22b9458618e8894a2bf11b4199515da2b60dc448d8335063e2ada8add159156a2b241688a46a2b30dbc1b882b5056613940068a47043a2b241728a80a2af0dc41b9915580a608c28a9c5950b693f062158fc0a2a30da431d87a2a29f24341af8948a1d31774874514d8c7619928a5cd371d8e0b946ce5149899a10da875c0e121d5451e04e80930801451603b80750045450e0c5863b068945063098312a21707dc885513f83ee132a89ec60302aa0be289dc1530bf6114a85ec3612179) (ReplayFast.packedGroup 6 0xf041d886cc90bb2d2422083e51f9a2dcc5c284bf09720fa451b8113086d11062208b4890b7046421b46bb8eae1aea35cc6b90ec62812220d193175614147cd874f0f6a2e542ea8a75088246742f746cda34e2d8223ac1f508a31a8c227c4cb2062188a220c4b9097a0f240b384078c3211ba202c3290dd10f2653a83c9000a00048d187530dca05148ce8baa8793468c3a986e5169229d401b8977089e2dcc366854307ce1d247b283cb172a11040a0847507920dec20289b509722eac2368b0913ea469c5b084510726012c203800710b621748d4c6a3098d469e25e84bf20920ea45628043040e001a8d1c6cd1692113c5b983e7071e464e01b8a748d9b1b348c98a368d7b1af43a7426f85ca09ba595c3e91f351b368d18a7517562cac3664b09880a060c5ca8b09025a0b740a251a3889e2dcc1f48b48965706bc59546cd805e113c5b9808b01721b343708149233b0b8c595444f889e2e52484c9090ea5113e25f84bb089e28dc7ec83f71709113e2278a74a31f029c138479d897612fc317c0a30ab20f8a227c44f174a42ac1fa8b84889f113c5a484af805e04b41be919d0fd9113e0d284af089e18bc5a444af897212ec32a84ad089f0fcc5c244058972468c8c783e5234e29d45a48b95175604b42ea8f870e921dd42258639080a2dcc3ce83f907f61e145d28a370f2619640d584cb115510168c783e5234e2e545d585d514ea04b45a48f870e921dd4225818d234618e47b2803706ee25dc4da84bd095e12fc5c283ff07fa28dc5d281ab01161964502840516c2412456283a9040e010c359440588a2113c20384051ffd469e53a8b49172a2eac01b8f87025a46728c7c4bb0972468c32a84ad034a12f453a8b49172a2eac01b8505025a17540a086e30f962cac23782e3231d46967e683e716e5468e53a8bab16560b8c5d58b49172a00dc282812d0baa412a8c9c26d1749412e0a28aa7a09617c2137c26f154d18be25d84bf1fb20f6c1ee90ab146e14fc2758013174a18bc5b083790a023f347c987eca1cf0384873518d83e242b685684ca92ef464c8c683e512ee16bc2c18ba507e60ffc5b98b49146e00cc5cd519d9fee05028c9c977231a1a5434185830ba146364bb828f2319464609685d5201d463625f84b9086e2e127e6c4bb097e3f648558a3707da2e924bbc4bd130612f425f918d12ee12f42c98fcd226a21f27e6cb85097a0a2c08f88f112ba27d40708fcd07622d228c6c4b9097a260289ac6a5200242b684185b6945b175c095838d0e921d4c3a787270dca28b2287c50f214142ae25d84bf1ffb15341ed4feb80aa0ea27d5c65103420d627afc361113d2e6e2a18b238a022c8a5cbd03109952e4e02f90ac96f71aa47d54b478256175c168814516633fac1514af9839e42aa57bc5370a7216843144af38c6614e2576c27d1f8d2b8e1518f5722dd2abe28f83aa9553051c37086cc953f3df48334a958d1e1742548c2e3035e3e0a542c54d07bd2a0e2ac83e094fb133421a4a7781160fac05a4a55830205ec0f44a058116150c5024a4d8a860f22524c2e31f1a06bc3e586e31f05290e17d8236940b0fac1e449bf85f60ada4d9c77f12131b940a249039ffa419a472c3ed07151cae343867f0cd51c6630a913486cf004c1ef43378116150c1f58f5f07910bd612d819d06a50a5e09782c7054626fc10b4251806a0cfc09582550e321dec39587010546136410b4225812e023c128850900720bbc14b8a05044a2bcc10b87070e0a1b8c3da836715c6293417a8aed1f06175426b42f585320dbc4d942258a1200e41bb829906de0dcc17a8a7d166204ac10b87010e120d9c4848367067e089456e42f585320dbc1b8837305ea295448188e514910bd62eb850900720a641b8812b1486085c38087070e0a1c9c37187b5054205142f782f502ce186419b8af6948704ac2eb85090072290c10b4a05852e142401c8a15140a286451e812b042e175c521c7010e0e1c1439386e3145b1ed4505c2a30e8e135e1b085f0853b142401c8216852f0a5c52682e515e5094604b808f143e2b9c14c8a5b053a0bd457c812b059a00d45878a0b042e135c26c850316962d1c56b833f05460884394871704a1282e5738a5b02560b3401a87070dc605140b3837105de0cca14ec12b059a00d41368b4b04c6140c5878ad7042e0cfc3808727053927ae15089bf8e4e1c0237ec7d30de10a5e16782cd14f9089e1f385430ae1089614c820706de0dcc14b88e3044e089437e86b30a7e021412f49b1800a0a8a481c509007246345a38a6514ee085c1f389b0812f023c5428a0b05de290c54482c9151a0a641b7837106e6025c54188e5867e238647082211205025e54482c906ee46345a38097152a2aa429f8aaf07ce14042eb88e493670dcc484c22111c1239614c82070d1a1a141b883730cbe19ac4728fa5044e24222f4c7b50f5d0d9e1b88904811f023c1b385e9155d1f6608c80d08bd3023c1b38a0b13d6023c1b38a9f0fb2282c4d982bd151a17a4521836f06e20aec0928015137e3e3454449bf8baa0ddc3e287cb0f6a1dd4224844d137e28b44f549bf8532081c29f84eb09be0eb428c8a908efb1acc36f45e993d613cc04b8a8309ca13b454f85d5057a0ddc14c82070a8a1df40018a890cbe17c42f487c50f8e1d4437f87ad1f3614642b583e507ce))) (q (q (ReplayFast.packedGroup 6 0xec03d529183ee11421d2c3a500c14a3e007801d01a12b0e0048ac2a51b1a6c4c9528b86ba252217ac2a505e94a267658cc307da3ab2943c09f24e1435e86b83b6a50b15a4842524d86fe4932941c8d312a20d844c952819d1e0b1c6e3527f87d2355293ec56920dd49361c0924d24f703a420c52799232254c1ae88d4a4ef1a8c4c7527581ca0182939c1f103ea2232938c55304bd49be29183a6a4c71384931526d85923982935c99711aa0d844a94e599d4634bc1688e58a4d322544468363116125060a981511281499e45581ed11a549962859246a4c7138c2d6524d89de4932930c6890d0219ac26685890869497e2a883dea4bb025404981e8a44317ec1c9922108a9477e35181f123bd496e8419224a4b307641874327864e453292bc18d098d49562668ef0a4a7084c189477187261dc426550c58a3614da3b8c7712189490e1959242a4a313b427985aca49f0c3c186815f1f8d05be34f813d02dd493627a85aca4970a941ab5249841e084c18651ffa06218820b7c1ed09961e5c3ca86e71f9e47fc0b752478a3614ca8d6c5a72359477e26582f70f2d418e831816c9dd33ba48ef8ed8a48b0aa418742f78d121a3c39982f6a4870aa485f466f8c7e063c23c46259b720ec46d842f785ee0a4c2ef46218c4a19bc31052418562177a91fc69f098548f60f88864a4771dc48765133a19243fe87f90eca0db0544899460381c2055430147e98fd206ca37cc73b0df11dbe836914c8c070e4c301876ea4731c6423752378d3e434291ac3bf0dfd48ce35184caa463006c00a80f4a27b0a947c5503b82c60c4a0e3c13d06c644643cb87950dce3f3c0b681c72325364e81d84ca9a1346d46848d931b95349e6938dc71a0e0b446c84d9385a20b946c9473786d6180c39b913ca45f0a94177476f8ede102a916c1f5210948ae0a890d0a02b0a9480a922983b20c4a913c3930bf61152912c6a5098534268da8d08a4473e542f852218396102a90fc0391f35482e9058c50a43b0d2c0f4521b8bfa0c8431150858d4a421290cc13303d1331635290d0997f3a9c6628cbb07ce32fa90bcc5b188e0fac5e452158a320e82909c3e7071d484609684489f8b0fdc7e2520f82c60c42906cc5b1e360ec4794517ba2f61c0a905cf1307623c8a904c1f701ff132c7a980fe8107020c89e4eb39d5230941d88eb29c8b38e472283b1180d481e39882f8a40b3cdc67c83e91e35480e3cd84c2a40318cc28841c19c0a0ec470541b98c6614ea0dbc1b7038206e20bac6890d0219aa0b8c175038605c28ffc1c7036547f61728ac089931a7c26451fb88ba11ba6dfc329115936ce02d8236991336cc64483e91b7d47e60d0835aa3ef017c7e34db797ce36dc6d751f580ba11641d6461f8d36179430f51f38016004c03f4fff8bfa05447ff51f180a6014418951ef8d4647b60fa84ca9b3736646cd8be0a3d70f9c3e751e99f220e3a7d7c00b1f5d479e3688a769b6f0ec46db4d9b8762366a86bd0d7099536b63508dac97cb00a45f251e58eba1f5a8f1c39308a94786234843a8177133421d40b78bfa188a000c0bb000202da557c055155d110622086229b5b17f42d886230fa61eea143c2870b59333666683e71991320e6418dad07d63202641c3ed07ce320a8efc3e919a547763be8146a3b73c7c79d83e919f947660fd81be9f8b103c7e251d782a643428eac5d702560a8a8e9c12b05410a5e2ec8296953f00c454f49038062240a128c2c904a145d616e9174a1f707d487d508d83e642323fac5010fe93e361718f8c949313fc5244b9b87ce2e6a38fc5950e3d0b0602d82c089930d7c26451bf8a3646fa790cf21189d46ce09991b2965700cc5954b7b86de2dea548c02f1521089e2808226a1db038487650c9831e432282ac20d20a93eee1b68fbaa3a31a8c3f751cd8a1247328a1c36122851fb61bb87ec8f2308143c84fc181d23f028e7c0c72395473601c838aa397207442b836110112b062848ac084a702242a28252a393146c28e869895db148457651c784ae3eaa8e2c4cb0ee2102a899c071063a44ca8e1c05d075147062a883e2a37f152428584faa37b01640f451bb989e46e67908f10a36f0cb41194d279a4e0b341728e8e9a4f35a41678d26a36b46d474b82e51a5546d616782cd1ad93c861d88f20949f293c14c51b383be07748d8d0e9057146be25f80e903d146b62d184faa357036c2c9840aa34f0fcc8d2c0a108fe0f82560c0391581468e2c99134a33b0634898519383e206ca898c1f1036942ae35191308543175c1505095897212fc08c843a95df04b40958aee9f9b1a8c84a4f558be2069432a84ac8f7f08143c88fed0f7d2eae17d833494d33dec5344ba58076044403e4b9585f60adc00a8a4294d300d40a24a4b94d21e745254b8583ee3d525b9c5d50bdd2d863a98b498da224a226bc35d09ad217642e8f9a96133d945024a758d7e0e2a51bc4bd097e3faa4fac0db224126d6029807e92ef047c21d45b5a10616d242ec7530da202e23e6c3f921551b368b986bf071d11063e987a487930fec7ec43c18baa2a9c7c1426f969211041f28fcd16e60fa451b91a5174a2eac28283c902ce12e425e8a7504de2e542ea83c1080e17ba1e0ca75169211041f28fcd16e621744fa8b95025a2eac2ea802d0a0a0ddc3e287cb0f9a1dd43a8844b071a) (ReplayFast.packedGroup 6 0x1dfc3848790a6e702640115371896612d42ea838f20ee11129b7c26915610f1625b84b30a860f125d6c26b17590f1e04583c6888f12cc25a812d088d4db61348a3ea6d7197c27f856aa6d3428427090b6a6cf00f4029807ca6cb462c7b5536386e2182c34c50c18aee4302202c1f300d61012541c0a3150514ae02f852aa6c314c429784faa6bf182431a46258c4a2fa2295c52b0755217e038806f10bd4d7627584e30a714d6e87482b4a2bb141c8ae535980d6223a9abc521046d22ce459806b111141f6070907ca6ab4ccc33c8622a6a7181c30284faa53715e494d53518722449a2bac6ab0aea181431a507b8b2641ea9a7c3310a754d3619790b8a69729dc7bc8a04a23f07cc88f534980e233129a3c6a1227e1e5c3cc87d30f7a186c33c85b6a68b00741f053438a0a1d1c2eb8aa68d9b0fb436653418b2a036487e533f874e49bc99ec5270d314a56270821ca29f453c4b34eb9a52a3ae299dc421224d4ce61078288a66f01641d453358b2a4cce35085b68e4b12dc1b6859b0e4a09ea910c5930d4216dc3dd87c10f064882998c15b03094cbe7bd813ea4431dcc910532d80fa013c02a841c90e301bc438532b80aa01f2994c1db018e47628efc55507b542b635090ac829314c42978fc88287056c19d40038292000c0a1518d8d4a46324a6c12d025639d2467c8cf129a0d844bf4f8d8d4a1a7c4cb4a4989fe3e322a9c02f14910b0609882c084b7096c8ef42878aa60a1a975c50925d54b1e2ae92c6a51b1a8c94652778d4249da993c641204549962dd9264a487183c921520f8c2a483a8fbc52b23ed3f162a88fc495ef12fc57b414d82a20532992c973063e24ba990c965063e24b296ec5bb25b908d63448681046a19aa867d0cf20cd4c6e7df931792e60ca445153099d8a33041f68ea8846b08d417b4b6196c20e2a831c1f520c53846708823b1b8508d61478234a53b003400a807ea4e749c41384235846a05d25a3c33f168d498604f834b0266068a926c00f002e01fa923c51b0b5908d6135849d094a08d408f8235030615248f9849107c20bbc2c2828b25ba195415e924d248e16b42918f4325b218646e18f110a0e2adc14e5247842608d40c185a724f646b454082a908c20ce255bcab70be5491602992e6a3bf06741ac5051806e00e46834dad8a0a00dc82885f2846b0a3c24e8234936f08042148fe2846b1a24340866b1b5a16242c289b7046a0a2c96e826b24e62fdc82292449b5b162411a826b0656161419883150aba1634347817b248e4c2421a82ef0426117425491df1b5a26428efc58d0b6a213c4ca8939130623548ef91aca48f08d4135832b24c21614198924725a516d635285b5244949861458524846b1a2434082350cd549162d5868f041e4b9c29291ad00b6491211ac23505ef09ac1784235a5ba26dc18a8235065a4c5c93085a709521184933855d0b1a4c6c17b89611156234c038902c85ef15742c684c5210a4c843cb893913060bdc94e532380e230fa990c803245a212a98bc235065a4b74145826b0a4a4b4a11ac5850a9226dc96c837f0a4608d4984828b262d3eee0708fba8a4b1494119493382a624ca98fc937063a22aa98ec939063a22b26f2cde5183e08f46cb531b908e42144275317a62e16b298cc1af23014c5e960868f0b4e3f9419c83130552084c27d42878a4a0a1a98ac0331f3d4c4e28d93118a1a14da987c071115937b662d823f1c312fe65fc8da1261e2faa5fccded261e08ec5fc4ded985208f46f6530f848208fc6bf530d87da43e27e1ce131f863142985ce191b9208f462d530988260ff421a53078a46104c2d6530593220c7c49b530380e205ca980c3b11e554bfe643823d193537be120823d1bdd4bf611f8d80a5f7013480752f9835e0f0297bcf4f2071442614e850900724422976d2ed067131563ea8c54a5eb04b4813c505204d4bce2828dcaa5e318cc29a51cd853a433c8e649b78d121a044db52ef85e24bb617d82ee97ef35f45f48c2704762fda6bed2ed047e09046be52ed9b3e08f46f552eb8a023722974c5030a123c6a973c5251f8d4b966e283e71b754b8e2ea85d7182d4b862ea85f0a5bf30cc6d4823d1bf14b7628d92db8a1614da96cd23906714b5e35290ac9af74b5c5facd7b17ea2f9a6bdc23f048235ea96bcde91b3a08f461252d58b463ee493d52d3a5a2313a5fac23b17e936266c4823d1bad4b466e1823d1c21324e02580491925382e02580491c154b3e01b8f9e8bd717542f552cd884a3f92965c03517a94b262809026a1f3151404490f901694b1e2808fdea4e710d40fe92c10309499e9399266a32706348c952c5a44a420e84185b2a5870ec46724dad931e36b449b52c183a2078409152bf819210023f4c63b03161fa295ec639031a11e295dc4e505711fa63f486648e8344643a090d8a5730fa475d50ab8d462e5c85552b7a55a221a95ac1d903c202947a752b38aa2103c1ed46958d2e1a542a9825f250e026c0f452b186be252a957c88706c621aa956c86506c221d2955c56922990c9e19390d8a5530d741af88d8a54f0d7c4aa52a580760342951c2df1ad14a862a4858aa53f0d7c4a9529d8a924a6e2c284faa53316040ba52978d4617ec227529598560ec475852939b6e0b6c792cf151e4a0ec462952598d121a3c152925906ad4856026921480f7)) (q (ReplayFast.packedGroup 6 0x20cc3b9c42924f5119684088110b2a1a741c084b701c2429c41f864d103e48643f387e10ee645449fa8855104e42442328836a1030a2c84053afa7624eba83dc6a101b641eaa01c303046d50063508404a7ff164c84244c9a23213242cc53fd8702133467453f9815e4eaa9fac37f0bfa17ec40d8719106d42061469080a7db129c40553eb854a0ba2840d3eb1066213c2c9880101b6420442c869d27ea4fb442393f921fa209a9fdc36122994fd69fd8800a103213c4009081107e4fec9fa5081900242049fdc06f104d420642793eb1066036c84053f983e64fde2358804a10341ac42384a30942202c41781ef077a041484090aea7eb12644058495091620bc42393f3815e2e129f8c467106d4fae2d593eaa7df207c31c864d107d4fb606d906b83ee41aa9f5c37f070203cc20f53e986fe0e042d0841ea7cf168420b510b8846105a866d10b219a439a7b7c0f31edd4f961528318a7c7182c186857d249d32260fc91289907320c64453e187ca2b029efc329116144f6196913c99ff33fc17093ae99ff4f7c68582cb19fd4f7e16482e31b294f7633486670d310c9e1b08326a3cb47941db53db854a0cea9ecc5270c2a2a02227c5fd089d4f5e3538634a7ab149c3048a808a9315242a58698a7a73eac25653d18b0e15ec27d521d860a48729e7c69f064d3aee1f38ebaa5d34ba49758db092af0d8c4ab53cd968233c288ac7ed006644529e5c037071506a607480e307bd04a60d48129028d26c619f89b104a945fe1fc917ea7933bbc9e3cf430cbe3d02215c0e90b4210ac7b553c59b4e090461753c3863e241286ed0dd1fe1444e3529112a78307dc91946618f7219826d9c15b1b65417682e8002a077185481d53bf84c20a2272dc013001601f2692c40d2385253621b828f086910e61f68e7307d639c41f28e771a4a10e46ef85210b9a14dc271850d1cf6363c3c887010ef61dd472d83e108e225342258e749cb70fac1f68e710026028c7e38e1f04e6094a574c55508fa0f8255dc40d0a5510e61f68e7307d639c41f28abb08224efc087843895770fb473b8e7307d639c41f28abb081e396c70f8a8308fa4f041278ae91ee614ea72dc3ed1ce639dc2e683ed1ce639dc55d83eb1ce2103c10f824b05124f0c60881b9047e396a9e1c11f05212aee1f68e73099a2aea9dfc3ed277e39da55dc3ed07ca39dc55d8e72a7830fb49dfc5cd1ce54ef61f28abaa77711f48ef53b98b9a14ea9dbc5d522b94ed620683aaa767173421e53b1859e0b841728d22a75f4ebc16682df1cdd4ebe6a582c71a594eb6305934ca757062c1b081b4a74b230c95488c88543142c2e1858a84531c9c10385d702561bfc35982290541183625e860c958f43a415d41c589ca162a083c5d5025a2b1a080c101038a041a99cc36b02a21bda2f1c5e30aca19821abc1d906ad4ae6307831106260aa419d478789961e1c23d52ab847e188a90cc69d2555420e8419000a3430ff42c542498e1a092288ed11d05f11cd63878734a32b13ac27982b9249d2d2e5a58cf4a2db0c8c194891aa0e720bc415802296a341cc6dd4b4b9e2a0fb47a24b419e220fb47a04b398a9a0f82587ccc125723aa2573c6bf01652b8e108820d04e12b5e35f8000957314042828f48951b0fb46e24a5b8062085c8b680b0943f142c2c588e189d6138c29a48c189ee13a42c547a189ea139c2c5467184224ce22e9c37102ba486418cc60b061d0a7e88281be849f2c3c18c82bd11822a341b78373049e2b5c8c5826504c62ce45a58a1f0a860fac28186710cbe2d42127cb511182093c19f8ae7011e2a340188b410f1a1c1c3718a9114b5093e4608a8d049e2b9c0478b4100620a7c52d8b510e0e1b8c548424f849e2304546829f0062089214fc8c1151a1e345a8424f86320af414c87010ef61c9c2e984dd05460a7c0028221049d174e3bd88c12012089218cc8c1151a0a641b7837106e60c642e98b0f058e23822e9c31911822a343d08a1f006246542e947a184c646822e9c31911822a341b78373161e0cfc56b918b04ca098c59c8b4b143e150c1f5850320ce1e84338870706c22ae218cc8c1151a0dbc1b88ae716a2023c15a8b410062296c2e987d505ca059c18c915c91834e945738a5b0256230415e8b510bae4e94573826b04c209a49d58b4b15ae2b8c50f48c194b64e94573836f03aa077413493ab161e06fc50f82c9035e23029d5c2612343468458753a5811e09ac5a593a5161d2abe2068aaea75300bc0d780b8a74f1b443d98fa6a74b2d045a8855314b54e8e1b0894aa40f056c1b8869921720c4c195834f2365180e2cd8602889f1a8c18f8221016e113c3e881c3240d4e8694d866aa73f15142b8539da1ee45ca9cdc20901121aca97dc20725f54e6688a87ce88971754225419f8a3e0e9a0cdc19f03354dce01d9372a72f237445a813d12414e560d0865106ad4e4e28f8a80a7230fe4861419b8336008a9a2c1fb1fc5430e9a284fa8c9b068486146498c92193427d538f8b423daa8c1d183042d4e36074841ca6f314149bc538b88c214e29c4c51f0a714e1e13e91f6a70b0a2c8fb538380621e321e6c4b7096602442a383cca7031aac2e8537f8a8a45ec3c8537d8b424cb21e3c4b709660f1a9bdc2e500054de61c6907708894dde01e807e8e2b150c38a44458baa12cc25a8444a6eb) (ReplayFast.packedGroup 6 0x6d442181ed08d6200a822c211041e374419e84a30dda3f543c2907d1f021f941f38df0a07f084c107821106aa0d4c34392288f731ee488b480f8aba463a338c20d09d213dc108858b251e09c2251c4a31086203c145880f0ce21ff4418903f2346212a81fc28d101d40a6106820f1f85128e24d84a295c712241f144a3901e20ac146828b09d213dc571826d0b16128c8148809015e1ff2814c4e909e2005c7e0820d041e3fce97f8bc8991f323c63e823d17752b8e1458ae3093e4a3a00bc017001e01f27e0c4690a6919c607985ab0ce13d862ae85b29eaf04f403581709e1b033c2c18ae29d7f17346bd435b83420d6a75ac213042240da595c5a50511216600881491ff521560f691430e7e1e6c7b0440b87261dac3c0840b0cf2478a427c5ab24bd211e5c9883fa7b242e241bc6070a5920ce008864b0c9e4d82417d2e3183a176462c48278a324bea40dc361123920460f881ef11010d6e10982110ca20d6a405c1ef0ff920160b1861523f52006285858a8ff32fc46f983b11be11e9676b83b118651e86282838c8ee711b403f477187623ad23b6c41f08751c8630583108cf71a8c261463da3b640a478683eb19c116b618f929089eb191c81144ef8b2a4632273c4cd2375131e1b0903e88e71654942442b8bb210aa232c435087a03a420f445d87d23baa219c1df0d3110c6305830c885704bc204c33f05463d5c11743c39eca1d245954395832a0d4a1c0c50916550dfe169829c86eb0814018808b21bd0d5e2a183e70ad903fe152830d06161a1c1ab40218a0247aa00fc6870cd500661d88ce280234204010801909ce007c27a837509de00441bf87f910220db407f8859086610ac42384b1104e1194390880b03e20e0483987730f42109424a867b086220cc41f884f0b5a1a947f891c50ee2131c9018793072a20dc0a5876b097a117420485f50d0e1a4c1e187a71eea18f423990851e2e14047d2438181fe2164219837f0856211c390880b03e213143c9876b210220443b6883f21da20cc0748381083e3f0442786890b1a3afc335855d0b691db607f849110b11c8607f84a910b1119607f885908ca12a440544658e4220bc215884706fe10cc1c0927b1066420440880ff10b207c426287930ed643b423247218856211c413837f08660e0493d883321022044070859b096203fc42c836d0cf612ac40581f1098a1e4c3b586c30816052c1c988370e32117440d8609089e215233dc0ff10b2125441f818d0956202a232c491107d10ce07f885900320044010801f08661294839443381fe2164840881110020364215884703ee13143cc86d90952202c0578102885703fc24e885887e307dc08140ff87e210cc405908110220e042538493105e20fc2b4884f01fe200421588332476411207fc3f10866202c253882f0ad2213c249883f08ca211c34f9081102207dc26587930ed643b441993e903b6074c0df8465108e4204408869f03ee209c06c80a700de03fa1f8c721105e19ec427908110221e944028ff3014e424441990ed077a1db43b483f0a1230dfc1c093e6900b1e9441788051fe73fcc822c465247e211a7f9c67b109e10cc405908110221e4c3b590ed10664fa440fc1db03a606fa402c0a7100a0464400480588ca211c34f908110221fae06c87e183ee448c26547a58866202c249883e8e4310cc9f6467b88ca211c84088110b2a16d2233c59521091196219849f101510ce853908110220db41c0843308ca21549fa869b0f424114423867b06c21c843d187e108ce07bc400842f257e15743324467a10220441b6846510aa4fd434d90a708661e8482288470e421fac33d818b08cd1c862598489107d19ee82288470e4207b440293f10e42070c33d846510aa1a6c21987a1210220441b690a727ea0e0440f864d107e12cc3d28783244e209a390d0a70702207c326883f031a119442a869b27ea4204408836d08661e8425987eb208a211c233c7730dee119c41b815327ed119e1bf871908ce206c0a888048cf70e0440f864d107e0634853846510aa1a6c9fa908110220db421987a109661e9c3a290a90cf61c84822884707ca0dfc41990910842213c93d88010fca3fca853c3810c764fba822c4330f42119442a869b27ea4204408836d070212c40f884cb0f261e6c3d3915127dd1e86840881106fe0e042c685950b36213c885883288cb10cc3b98469108e1a7c232883f08c220dc840881106da495c0a98155100a206c305904526991dce840881106fe0e0406c80e1100220cc212927a88cb123c219c65508661e843b990911066121c23247738caa10cc3d0837f070243ac2d085c9082d10ce1bf8433214e43ac3b98fc1109d43ae42381f10d3e20bc8408811070220cc26587930f2a1dac7e787c921da43ac41f864d103e4eac1f593faa14f10cc42381f10d3e20bc0d286550702200426584ad0f2a19347e793f9103d1dce219884703e21a7c41781a50caa0e042b48ff10f2a1f249fd881f0a7b19342564433905e4204408837f070210cc1b0881f0c9a11944199091109e14f43b9880088cb20fc417908110220ef487f8f80886720bc0d2801f00220e04232884f08663efc14780d088674244419882f034a007c00884331002034405793fd077a121c41f509186fe0e042d08427082d1196840881106fe0e0429e880108ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd60088f508ddf00447a740238022008a27dc01109f51b161fc8ffc8ce30b743da86e11ff119860448a5a8bb304ac2eb89ea8b5b11a419d458b8a021b122a3cd89181114d6019838889f30a6456281e888670774219427783e209da277c5fd0b590d6e0fa911285d30cb49f242cf8a124bca075c01104e6128c075429786d63ffa14ac1f11b2509de34f876e838f07c40e3414d8416053213ad2d5271905be1b1816e849b12d439b40179baa08f4603400f802e12a40074211887232ba048c0e91ed500760a986ee801f003c24e8016801f210c00e828f041a084400b858104e24a3c1f285af0122003c13b8213206e1954251820f1012207419f835d044237846b9856f0f661c2414e8dde8123003c1098211002e40dc251836d041e210c00e828f1032202440e82750ffa40ec1ae80d9106a2054167832b065a200c429815323510076425880909de128a007c0911032084c1088017206e2074109820f052e377414a8277094609344218017001e15742c082e8801f083c1068d75002e19546fd8503001e15c43d98709053a37c2007c20d042209c400e820f001e0f943ec8df6852f08842514091908602441098211002e40dc13ac81d03162022048c2770946083400e820f0422003c14b80d904ea1ff4147809105d215746fb87d904e10a5e00b84a304e6083410882970522160413884a5251d0a5e14782970aba0ba62518809109607c42334297851e12c4251836d04260834274820f09e2084413880a702224b7c29a93ad0c160a5c189814b0d861bb40da8808859f084c10682e884ef128c404884304ee13bc4254277802e128c1068211001e0a3c2c087fd04e2029c94790cd10621684211932d104601bc6034251859e458a048c0170b12151a00bc251002e09dc048835b034a472c42b828f0946151c2ae881d1096165434e87b901ee0f9441d8489108607c49e787e9217a291c0178b490ecd0d6e00b835b094e20321adc01701220d6c25391ca86b7005c1288809092e0a3c2a3855d0946212c41d85950bb10a5e42181f51005094600b84a304e60a44786880910ae024400b87fd04a2128c3fe80d9103a202c106827304220a442c18271014e03f436a8fcf275509460378822802f024427c84f706b6194c13b83bb094609cc2c582911056215c41d83bd1062005c8e58250802f128c1398291041a084414b85a1041a13a410784f1084e005c7b592d31af6079c57b458b905609dc048828f041a13a427b82110b1619c413891cf0de90d6e13b8091041a13a427b821106b6215c4158661051e212c2c5856904e2044481446619056215c2518273041a084414887452396123414bc8430d3e198414b82708e8b3bbc2e28ef107ce3b5237ac20d041e3bc46fb8da707d608f46678111185d0d6e106801d0422003c42b86710b920d6c13887d910861a7c14b4671894609cc10684e909ee0844148858b0ccb0464138435b841a0074108800f0b9209c424687d884ef09dc1ad849f10110d6e048835b2396083427484f70422215c421869f052e09c4330828f094e162a330c4a304e6083410787fd052203640fb85c50b92132c968905286b709dc0488809103a210c42b869f0c760834108829704e215748a687e70e8a42ec249883a852f128c05380c70fd61ff213bc09104ee062c40e4277812206948e5885704ee0a5c3f3884306b61a7c0f8909286b70834108881d108618ec34f9131101e199214bc79b10ae09dc88c884284ef215c0488297034a472c0d284a309d2083c108835b0912151c2ae917f1bea38c4425883b04ee176634e87b88a8f128c139820d042228cc138435b841a13a410784f1042219c4460827102223f0496f4297834a472c14b881c84a308341078211002e4a3c128429786b60a5c1068211014e09c42c1878e86b70a3c405429783164eac3768785215220ec37986d9034a128c106820f09120a3c3fe928f01b203f4648823d18fd094613885c525bd024642b821304220d4c0ca8091101103761f4803322e5024625182130422201c81f881904420d5431b835b067a083410780dd052e09c42ec80911ae235e463d822f0f1e1c6c3678d7700661bd2048c213041e08443308c8d191632542a3809104a2318a330c4a300621e3c2c186f510961b3c2ca869d0e0e1e34330478f89d213dc415858b015e0a3c3fe46f5894609cc107821107ca160c14880f7125202d40458dd28bb3004427c84e909ee13c49c8429784da0d6c109820d041e08446bf8de11bb20a5c70785470122094468940dd86c640fc1088819041a157432f82710bb20374405828f0192212c2b4882a8bb3083c1088dda81bb083410780dd1b010a5e00884f909d213dc278829681bb151410682110aba09c40538213041e140c06e8de2852f0fec86140dd86b620ec259821304220d4c0c383550c6e0cf4251829708f21e3c37a81b104a200d409580dd042e4ce453442978bb22d7c14b48078946374411088069ba340fc40c4807841e08346ba82131bba201c1678dfc900f084c1088353032a08346e882ef100d3746008820f041a35d41088dd104260d4c0ca81db06aa1a241ad833d09f213a427b84f1208a37ec41d8fed1056162c25690c31bea0ef441884271ed53fb61fc8df51be208bc7f6829ca08b0d6c41d820d042608441a9855d04e241140538187233a) (ReplayFast.packedGroup 6 0x81c28c84ff0a861bfc38a43c9967e29645118b5501ba12e425f8507079210dc21d83e507e60ff42d78b3b169e419c7d48fa087932cfc08f8020870306bc52d41e5a0ce00c48bc41d789da139429b41078a321bfa010c38100420f244de402184de0e044ef8de1020e280c28381e503ae008406e823b139a148481e89fb07da29420f2c61903ae0e045208a030baa27ba0ebc38113be041c5018021062a03740f28683097212f40eb8691097e061423786190c6a27bc6c085d513c2344c9de8d928703041c1208020820f041c4e48381080e186406e8a8f04de36045498ab3076235fc9674407820e29121c0c021062a079425c84bd03ae06142374021820e0084547840706ea041c01089c904de360454983b1148a037425c84bd15662a842828e0f20b50086203838100420dd434584b9097a0ec4237826f02ce36047a88b5d0faa298a1bac63304dd008652f83810042041c3ce8a2316aa2d14283812d04de12fc25d86c516760dec06e8d81166e012c1ba479d8f3a288c5a780dd20ce1c1c36786e30a0600ac5a2837d025a1f3459d837514ee01940a247cd87e62cfa3cec0dd097212ec5118b4f16aa3f7c5a29067192a04b43828a9f0f6a3d521c0c9df004226f406e879d07021fb44f187cd13f5008601083c994b227a2010c3c9080e041c13784b9097e36040108a8f153a2a4c1ff885b086a012c1d88d8901ee170c0b38aad07ce162a010c02113aa2cfa010cd8100420ec44ea8b5890b712e425f83ff086d008625c84bf00420ffc42d402181ba08f43198abf0a4240f45c5879d00410f261e48b6b14b3275413743c9897612fc1e44a51a19e0e2a520c1071392277c01c8a8a946309f413849d58b9a42523cec7530e120a72203c1e503ae27540c284068d17037488441df8a0a3c32083c1df020e1e744ea8407961a037434184b9097a1a442378b0314a2186431a85d515f6360496783b115f9041e0ef80dd0d061a443458de1080e290431a850d1b0208fc0838b55173e29fc5b48acd025a15f46fe85c50a6d041e30c80dd020e297c5388a630baa0ec47cf4107847e1a4434186350a1a186406e8a31157a2d142be81070a6e13fc2e28b4e946303742828c7b16ba09a41d88a3120ba06bc5934a4b81ba29b45c88b7f25ea2cfa203cde10d161e740ef80dd097212f40b58df504de297c5388d810baa298c1d884071f3d1a2e0ef86830d221a2c31a8a418f3a12e425e846e8d17280c4f785d513be14146c089e11bc21e7406e84b9097a12fc13489bd08de186454585ef1b261f2c2e68a7d07fa1d44345479da03a077e0ef826e8d171fb44fd41df84d218cc56a82e704d612e425e8e0f1b0212ec0eb81df037e12e4341868b0cd612b41f28de10a761734200879d14822bbc5258adf1b26298a520cb35148229fa525caef0f421d343d68adf14b228245258a7a95bf037456f4aef9626297c5118b4f0aa62d1256fcaef12112b56286868b03be0874004800d04c20d643198ad494832bd45d78a4126322b7a56acad5163342d4146902a95ab079434883350626459c15c4a8b81ba277c7cf8a02943b244c1c9891093bb0ddc1bc8b3681bb277406e8ab3166a0b7c53f49dd81ba277454582e514b1277606e82e105c629124e1cf630cbe1fd206ec9c31ebe2bd44e182bd0d16077c25d84bf13ba09841ac826f211e143410e8de10012002c006803f1bbe0ae45b484f314fe2e7c5208adf14062d541bc804b07c604b40d7939b16f21b2406e49dd966a270e13782bd0a1a08740048ddf007e423c6f089c305c62c9c4ee8b13143a2c646e8837d025a1414025838d0e924e6c1308ad493870af4286821d0012377c01f908f1bc229644e18a5f1412298c28283b1071a1d343d68a4b04d629ea525c5050cbe0fb4113939f14953d3e7a7821c9ebf3d7c16582c914fd3d7e52c82d116693d465018b5507622da27a7c0091f8d3c36168904c9beb2c346fa8a7e8ee7014c3b990349c1f059c2374dfd94062ebc1d8816b259137d60b58a029bc3378401b802d1385378652f802913bd377e25e84bf0a3e0eba6eec28f0101376e19188a09bab13ac85b4dd193ba0ec458c4d93967e0ec44f44d8d806e41721c4c037028e3fdc1c44d89897212f4319846e9b0312f425f819e9aff17545504d798b5e14ea6bbc5f109ba3e9a6b9c2d1268535c68af833492133e1c01b89089a27141482c921e992b17545a24c9186220c4c19582b8991b090490b4a4f949e2a8a645cf5f111931fe2eb84ff0cbe15142f887c50ef61c9c4d84c7b85ba05ac0834b499f560aea0a1c14306252bde34e856922a52b160c6911a94d31a942db4a4783de4fe2519c05d237927ae35290a290af0684328924a90a707e480f81be90970ae415f48439b560b446c6483b81e2008a061c0c323b120d6407872a906306340f8878690570a348c5482389e2148428f8061004520764bc88f5126e180c4c046818d1e1a0431a48198a4214da40ac5232679004600893d0901f004494d480d80224dca405c0112741202600890c28c930044324419b8022066a14fc011053d201e0089104829300440a44575802215d2401c01126a51ff600890c68fd700449b047e9802243023ecc01125ed1ee600892b48f1f00448d6478d802246fa3b7c011228916a600885a88b3b00442ce474580223fa239bc0111f91)) (q (ReplayFast.packedGroup 6 0x4166619823f1bf1414e6d48ea1047637e2826cbd31a1a08f468149d38532274c11f823b138941161208db6a07f2964050876e95cf0dbc57349d38532274c11e8a86a0533f846105021a2f6085a2bac5750c0e4f5a80ec21f046612f614c84bca0330fb45605013a38647dc8a083a68bb3176410b467d8cfa1a242e84fa99f522282158c2ad05620cca803cfc700262b52573c07f03322bf2052c1d9014a1bd229ac03315ce14d27ffc01b014205927fdc34f02660aea7fcc3710dea008c0f4813306253fb60cd8a6c8e4b03843924d9385de415c15d4985863a24f2301c96712fe24f44c2860311f515f62be88a082cb12fc0b2493f854a364a47ec93f11f931f601c8c7c98c300dc6304fd7a2da3f5c19288ae9faf3f5c48d4fe9893611ba7ebc32911292d465a88c8491770dbc0f4431b863622ea7e4c6850d2e174254ac67f15293f0618893db0625162e025858a9f7711fc1f14fb3813e2bf48f94c7b805231ea7d7c47f07b938366ff83e71c193ea61948964927f088449f4df3809601246f94fa787be3efa7d0c37109f63604314924e904f0de44134f9f9142258491b8966999b269c666417d804205f40f44f75966e4d7c3a24d8b86762dfa593cfd723b1269e1f58d8a928f14ac1d391c3228122ee9e1891a91731aa4335489d8c520bba449c89d1172224c30188ba920325144d489010c06269a190c8a30642251a55ecb27157a0b6c6b44f738c521faa7b1cd81061d3d7e6c090be83c7062c14a418583aa078c0c24f558d42188a4d6c6a30d3626b2741cc1b1d060ec473c4dcd8a0a14249638dcc8c23026420f43c986de0dd41e486108ab71a1c2ad4eb79d5e30a41d88eb69ea32bf47d74f0d9a6e3b047638ea91f0e41dc8c2457d9136229c4488603114908e62be86350c1608e22adc55b1b013b7632891f89d4715243294e9d9f162e4a723c9170bca2642707c021075937f6519823083a7074c7b64df59b020dd26f0ccdd25862f226efc02107513746305832d27ad36ae353869882b305640304d93865642fa308c64b09f51836306861109f535860fa886099cf339c67083b1179932f62758cbc98ef49fc6b04c7198da31dc1f38c7086430c8449743ab902a0eaa6c4cd5317b60ec46ad4d818c26183c27d4d7f8aaa0dd2689d06323d932f6279861693471a8435189a2992b06840f4445b88b611ba644c62b0c620dd25d7c00f0e6e2cfa5cfcc1f1d360ec474e4b91977632ec1d88cbc9717026c07a4b7fa41e11ba5bdc40d1fad2a9e553814696f338f472383b118112dae40186348f4b1e9476f4b698a5646ea5aecf711f7d2d6659f868727ad2d563238b3e969f182c31a4b458a52500a242c4ad0c92121259fc6a70cd52cee2308b92966f1a1c33e8634966b06f40dd81e8964f2af46834b13a5da0cea0b2c16503d12c3675182e51a5d2a7e54f8ef296073b7461783b11da912e640184b888b301242c5417d88b20ea20bbc17d02ee07a257ec17902fe07a257dc2dd1b552bd640381e88213045408481e895df401c4944adf990a361c017892887af0f5c0524ad58c9229fa566cabf0e0d2b1e12e855a957f00bc37186cf20e12af616c82dd1b8d020e2fe8082956724a49cd86c8955b0cac5494aa9825a06bc0178aa900012a861a58270953f0b946a24a9d8c520ada549d0b9275a147429c4a8f91ea25e47dd8936951716fc8624a7f8aaa0f8a53dc46d010129c61a8825e90670dbc419837483cb022c0f2419d88da14ea0ccc19d0332008a536c0a107c1298e285917e8107088418f808294bf074c8654a5986e2056c0f44a5583ea01c486e4a518d4607dc03790d681cf07f407381e890874ebc4218d0294974e349964a458656405a520c4631009153e810854f080128de07582889467016c02b81e89447076c7eb8ed30b461072504c05315da09c2501c11b03d127ee282906093df0b448e949e98e8e3fdc3d049e3813e07a24f0c0db0b2643f24efc2e5221100860108a3280f3008403c48158042205242cc02110b12776010935a8a9300842a449d5804232224e6c02127b92726010921c937b00847b949778042295242dc021158d1f3601092068ba700842e9479d804246c23b9c02124b91d16010933e8e2b0084843469980424d8a348c02123911a2e0108ffa8d0700845bd4629804243a22f7c021225112fe0109012897b008480c44bb804218a225cc0210e890f260108fb2872f00847ba437580421a620f4c02103d109be0108a330755037685b8312804309bc25f84bd00420dd47f583c906ee037425c84bb0d062d645368037172214145bf85d5025a1a2c237861922ba17bc54e87c50f9600f428687750ea21dcc8f9921108963e6c55f839707ca081c37f83dd077e2daa345c68314da2dfc0968021172217541e48505006e0ddc06e84bb097e059c23687d51212051454e83e50dbe00f428687750ee64d7429c844b157e0f6c2898207246a2daa341c021097212fc2e6897686eb12e425e83750d0611bc0b38a4a8d074ee4137437588da18641e480dd0d061a441ba86350d1629b45388a7f13aa175498a8a088d170f2401080dd0d164b3c2ea907f16fd1a2e010907f172110de21f85ff08a5101e02990b48793008459f811f07922a3c59f8021146e2cdc4ee8b55192a12e425f843708764d9c1f283f307fa16bc55e8b3b169e) (ReplayFast.packedGroup 6 0x3d046788dc30caa42920b2d22f0102044494e91f302ca127c24381a282cb474c2ae828f0d6215240b291a50a763fac4b892c512dd059625380dd891e068a048c08101ba0a2c08891f30c62250404840c3a6920d6c0a988f0812318c404081650666182c06e828b0236042c088929d23e60c5490080c311260244138927104be155c644409188c20204234860b021647cc9268acd095a14f4048857d239d2b3604084690c160a2c085828f23e6493495f848f242205bc2be8d2723ee0c4c0a58917112a4d2448c489385fa22d464a889281870ccc040828b02224a748f991eb0926224c8f8807f243e0c4c0ec80c2928309c43358557240522d617e81e91542068a449d2730f3915f69c6917f0d1249020b2c32d01ba0c54318846908c2020408d810b253a0594145811123e62b3466d81a3012212442be40918102015404883ad08fa20522bec0810222336c94e91f30346123c145810b00c6068c924847f0afa3efc45a481d903a3e7c2be89411125336e55082ee959b47ac939889d1b25037606e805527aa02048f986310a92118404883ad102a11f41fc83e0956f18c46ba8c8886bf25441af8992903b15f440e40dd88d22b3419686310c66182c30c80dd0caa186404081111dde3d0c6e1925f0a0e2adc92840dd81024a74088810b05160374132855d051e336c2568fab1dde43f4962927899b7020408880f707ca3bbc7a18dc305c2141c6368ac124a2457438385d50d9e336c4948e3a81bb0a3c8ec91eb095207642539249233248a406e4acd8c661184040811b02164a740b28333051609948f98acd05de0a3c7fd8c8923c613949318b4916721062566c0810666044415e861907ca3bbc5668c6d1b852b367a18dc322ba141c56085d524a235445668cdaa4ff369c8848ed4a4bf0b849514a9f953e369a92ec5812532174271cd1cd1c7133fe92e890e908733fc421525d92ea0d8c4665257a36a36a23dfcf1d1e1238f43df8d5296a32d448848f10a4a331b410b524b85520bba783ca83083538e678a8f071c721efc6a750cb83b2432a415c82b04e1492620c938d0b4646927f4c6151fd148ee0fa8472a46f182c189832d2576428291ac2df053948ae347855aa4530ae4928879ca44f13cc499505f806e417a90fcb45216e49147fa8374a19b04c4866459f8b3e14b26a6c13d05290b3669c8d9f059a397a638cc7118ef31dc1f583ed1a9935fe6bf890e917715441ed42b5826604c445d82b4a43b15441f0431786460c5c44d52199b5e2a346424d7f8646228a2a8c5511afd484653f91c10d3105be4b0890d12ce22840b788ca8aab15442aa8c8895df151457751eb83f6415a6c8c2cb05c236427f5cf1123d63cba540cddb121902467f58a810b4e0242903cdab0665480e323825ea33313848cc4b6b8b0a2daa636c03918d947e68df88009beb0dc46fa51eb87d233c28f1c2352541476e2bc8d8123a708d44e651cfa4be2ba41ba519f8696467c15d51cb8c2642da8e4cdbf132946fe27584e30a6d31860198c6098db00c401a8c6c975f08d42968baea37b01549bb51b1832a24ca56acc89106e4e3456a462f8c5e462a8d6ca83272a462a3c7c6890bbe1e3a55fc1af157d18be9ca862ea353133491c518f83f606fc0ee89cd1d4507560ea81be959b06bc566517f8f1e10728bdcff5097936966c087fc838b13cc0e24d8f9b1e34141648da4a2f30b848e650cb83a206fa419c6ab10650e0616f83809923056c6484c7f859631fa14fc00f053d27a601b89e88d9b00cc366464b8c96432a4d6c6a1135929160ad8a449ff717747fd44bd843e12f28b6c52906e9458e0169398a2bf1a8c86b51398d4244e24e4c3711391178e35085e2a2a723bc110892ea2970ca4442514585be0b8469e4b5d87ca2d7275dcebb1d892b8e5718400a2670cac85c4abd957a452a7ddcfbb08010f8e200848f07c53eb67d688a2a25347c47fc50fda1fa264a891c8ab0646245a88dd28d0d3e266288bc30f24921bd27b1cf63041e0c2a885c90f064a25ca882c8a1027a232a7b9c5e90ad516ee1ed83dd09d6004c7e342138d56084c2dd8f72a1ff22ac1948990a1fb245c1b188d2a1d71a8c4cc4e479c8e264a3fed2490ff943a6471890b122a44cc48850df9f2215aa867cfed03d1433609981e8a1970ab41aa50c78d5618d2462c8d7063e2312861cc2107da30a24c2c98511613836469891706ba2542480c23d1c190ac61588354916b24044cd4893912622d2860c4810959206e40d890a92af4aa44ab41e587d6079285dc1f51145429e4768221125942560a488b8889f24bc4b9844f11dd2f0e84a8bc307ce2f2a84ac3ed07d23122499c09f04bd180e4a588cd06c225d2126c95d11da24b44ad869f0b3609322bec6030afa1a7c91b922b126504761499142821b047408681e88c1b18341ba4dbb829212ea13bc36104ed10ae6c88dc11b76361c2158da681cf36cc0fe8a3301ce3f1a6fbcdf71b4e08f461750938c4a362416f87a4a12302841ee508787920aea840ca331f8d41de32f8c52a0e72e7c32f8eb89d47065c751507186e241c483981bb15f141ce0fe811100ea01dc14f507182b6042488850678c8e22e22bac57516b13a8e0ee8433032a3a8a6bac34f0f392fc65f88241047e35d25f8cbe304762fc2831cef1199e0fb476a50619d4236a482ec2411865))) (q (q (ReplayFast.packedGroup 6 0x16fc2d783e5094a123c52f8185083a1a441f18653010a0cf40aa93210e96391490585451f323d7412a41558d6a24b4853896512ba05542fe824296ff47a42b749e3819602fc4ecc6ef202d202604d89e2861b297c14440a5814a11a4404857f0aee16044ec80a50d5e003c2de87dd1fae34846c0830d1bea0aa42438652969f0eb470780130345202605284691012276405286af1f521f7490784cd0cfa3e3c7e48745237527fe1d383a906cf13ac1b349dd8d5e10b42008f8f152a3f2494c855100262b8a4ecc0a5099a2024761489b9d5a1dc461348098b8a202423480a49013173405286af051e226c4048d7b0a1a098429c89d91f52452c98b806f1f6d276628f916726ba2bfc3489309090e1274329833d12b21ad67628b910d6a38aa44dc49b014915f61358bf6814b2dfc052857d0c16431a32ec26917ed15f632e857d062d1df620881e88cbb1974135865d014a4a8232ec0a517ed15f60528b7f0d562d3c0528b7f232e15f2302c3bb1edd15f60528b7f001e1aac31a86050c0e1fa45bf80a5051e003c2ba877d051a478c4c2857d1f5a410444d865d00da07cc4ec80d9020a1b643cc923f263d276618e88e691372244430889b1e9a37b4037822107da2fca32ec31d10e515f63be80a516fe003c2ba89850d021aac2e8842320823dd490687a50cba15f23bed1e3014a180e2d78bf725523d322bec28f084641042be831d00e221cc49b89f5126115f6430806f0afa22aa298c34d225114be3be813e874b0fdc2a88fb882c305841d2415d9daa3b941f38ef0814b2dfc298852f0d56003c2e685bf0c4e20cc146860306e21a643908fa102ba46542ab85511012078405288fd84320102301c5cd0c060c5c57f8603062e17142e685af101223f413093091d8a38ac74f8ca10a8a4ab495848fd96fe16fc00785c50c4e20cc30185cd051a0c5c35589dd10124c2413882bf23161004487480984d235ea301cb7f0b8a1734298852f2422180c57f8985170e2e3432f8b1e8fd727644ff865f13ed180e5bf85bf0b8a003c31391e30a5e14c490885cd0d560dd432486030fd63eb472f8551249a20223f5c4a70a62003c29786ab0c4e0dd432487eb0959180e2e2828f23c60a342e693090c06129c47e887900de3092301cb7f0b7e171400786271066478c2e693090a5e14c490887eb0c063a7a3f5c00f0d56189c2008551249a1faa308c0930c213c361f692ac874b03c41d24cbba55e219253fca7f121932865dd8cbb194200b49514ebfa1862eea5bfcb7f1d7e09ac7868ebf254316bc9508cc32553098495452b19a623aac2a98eb0a55b00cc59152a9a5123b2c7568e2d00664a8e2a28b22870f09841c352a184d23afa786cebf0b9a17141348f0ca53702741f04f0d88de11349848f0c96ff2dfc3ee4ebf9d7e2fda94cc67d23763e3c1d552919d662562947cf9107154976354925ca50b07840524dd7981208fc6eb5273813a07a2926c62905d522e645c849123bd34863ee80ff1fad0f2629683c885570b2c1718d2084b71a1c296406184b60d541558359004607640ed8060a483004c5745237851a47da1c3cead1c5a4a246a883870e9a1eb47cc8ecaa4531dcc068521f84361442908c00f0e6e408a901c431062d196e281865b042d452e8a58860a3e325041948c8a91174ab444550df807e40ba5f7c50121be0e3247ec8b311fa2fba8f1c26905e1473e32f83c09d773aec7544c8b991622c26e7cd831b9e08f45ff4e3b802a38ea894c5570ca5149e2958526a1f7360411690b8a1632594192890c87af008c1eb84fa9cbb094472e4fe9883a03c485a4faf9b020c42293d20f074e470c29383109f3f16ac07982889e9b330c5e4cbc9047e326a72fc5c50b9a3efa30bc375102a185a71dc013034628ca70ec23f1c3935d692790109aa314047654cdb9a723ab476681df1cbd17ce86682ba8bdb0d2c0d144d98be613642f6490587da323a18bc317112a0c744824c959bde368a39aca332169090e121873505f12ebe36c8f4c961b17346124ad58a3e14da566cb0d1b2d207686682b88e873eac7dc4365957e1d0c1b2478f8f1e0dc419c8469012246f43c781e70d2e0dc419c8081023e1074135868d167e0c54230837106e6018c40e48b5835e22d255bced51c663bc43668cce936b4ac44ba478f81020244130878f0676086c048833b05ce0ce48de811f0236042c135803d041a47cc9bb89b50dea12fc8f892b90d1e156c7f4917f1f5d250646b895506c226623c7c62b0c660244040828b023e046c085828f007a09ac106831500c61e3c199846126d247cc94e93770dea44a425f9237156e17bc0ba8469128129fe4b38363119525069338eef1e8643f47c684cb24d21e5c87d86e705c642c4489478f8c5618cc04891bd01020a2c08f811b04d209ac196821b22aa2ebc9bb84bf0f1e25042aa91a492833efc7a08eef1e86197c4ba478f8102046c0489377097e47cc135828b065a455431591bd0c66086c173811f04d20834200855515aa1e3c7dd48b5805e4602449c24f044a0fb45c340918102047c0488371067218cc5c04091a0fe02422bec9f511490596200847d14fd0246048833b05de024419c833b05fe0bf4040810b023607a491782bd051e14ec1458111253a47cc0b28271231649c412f8fbf0a7e155c1ba857d093e121c45a457d8d62) (ReplayFast.packedGroup 6 0x10d41458121021e0ac42be81b925be3fcc333846d086a1a9c32a84a91dca499c5d98413081a322434c824f233635c44e283e9057a29922bec26500c2162421a843d0516048408782b1001e15e42c28803012209ac13681b912b215f41b8909e8afb27348e9840f13b90ac600786a70b12087c8fb829908da0ac425e85a70c8a107c59c800b002615f418082308563087c14c8585001e203c39b8fc7056212442548e3a9957243c466835d12952dde6298b6d847a38525a8c22f1955018624e80608bb747dc96945a983ee4ffa0d4c41d01da2ce2030c26d0122018472285790b12099413585db057a2db42d48af916ee0ce42318977037203940d483a923762d444ac4b7784ca09b403080910b5209ac2ed800f1f4116a6136826b04ca024403085db1c8a0a442d4833908c60bbc0dc8f6b25a614a488345a9852209b41358265012216142bc80610bb639140078d81001e273492585a896db09b41358265012201842ed800f16da0a447f28fa106712db61328f9f224e3d2c00785850af236041328f4d1f3d176e19d81810372176c5b4c56d121a2da496945db9fc60a447cf912708c62e4a030c4cd0bb606e42bc85890b0a0244007826504d609b421e828b00c20cd41b88d811dca4c1c4e640618b12176c21e80f7086a06e4048826504d609b415e8061081a1e946f08a5b8b32296a030c589087a08d403082bd021e04840dc86550122003c135826d0cd23e845d982ef1fb6093c8cd8225165229941f48ac1154529965bb8a6525f22db27edd0cd10b5277648692df1fe63f6c4ee90588bb7176c2bc8585001e157424e86670cd20cd46fa858d12c616d62da8960a10b11ac19d49c592e223bc233896e8c9749e470690850b2a238c474835d1179176e2ed80618122003c132826b04da0dbc3258647101e010433484bd00c1176e24e89c504d60bbc2ed924b0b1210f4145909f23a52716266800f101e0af40dc8589012209ac13684910cce19a425e82ef087a03dc090810f1f420aec7f9801b219a2ce4127919b138a2dc2722c3731c89050e0a18334a187029417086248efb46943be509fa14e0a6282cc3e91b79117622e8cd4a093142c56a428185024b4a7b5c28b125609ac4e6828325a50ebe1418281045641247b583f9075d3f6e5e482e31aa5147628e89cc9f934b047e98af903f64ca40f44fa186e216148ed4f7584ee25227aec08922c5271604583e922c647344e24f4d843e0a648e989cd05060a42772d1bb1bc202945bc86250f4a3624266843d0a0e022407b83809c8b3f4c14843af86e246641d78fdb1f3e106c180854d234a07a2716c1e9069e20726ebc6f5062536d616785071e3936468bd8fc694b7378431280a516f202242838a5a9ac726dc6a8cf9f0521348651b829099430d7c48b476d87ea1db25f9c87b00d62292030c81500c12f266da8c43047a381a54fc2331bfa3fec25e4a6d815e04024eec2df05c231e46a983e91ac524ae1fe843c812309ac048492783061e3a3dfcac10f7d02460c1809086cb06bc1b248eb91d6088449548cf9b224a02445c6870d1e1a4c306465d8a9a29b215ac2b5056d1936195878e8c073eac15c457d8a9a1044867456d953e497c6e382e31a0d156e051834d04bd0e1e84f907c83ff0fa41f68f36835b0a9449f868706a90556947856c814b31749808f1c803f007c23680a4803f003c05289e3035a02942c086a902aa007c85c415582aa06b40ff925d0b02195432e828f070e45242ad88c50afa37843d28599835e36222bec28f02aa06b40ff925d0b02197432a83872292156c4629325081a31c47a681af20b1156e2018cc311363b2c2068ead1d7a354419b4387894a06b20ffc1ad014a07fc2c093210e5642e2121cfab1ee219320ffc1ad0cba05542d78581070d06b60d681550af906b60ff81ad0ab605540528bf71bda098412184cd02aa375c10490590cba3d34147859907da12b47d592b700de30fa2ccc28f0b5e4c948858973057a03fc946896f111644fc41688cd12ea16644a541ff835a156c0aa80a50cba0a3c5fb8f4d04c2416430181ff26624c82301c959095a3eac46580af256d06b60aa86031d9619746618ec30b5e2fdc9448261099a06b2301c1550cba16bc1c3c38717ed156e0aa80a50ab6180c5e4865d13ba0f9414785af17ee37b413090591bae15141218423124e3e643d5877b20120cf44a09283256e4a3403789f5119d249e2808c3f047e380a121d0590cfa2a5485c89270485180e0aa865d0ab627741f285af1e9a3b2c5fb8261035b226c1c88ead1c5a3a8401985010a8a3e643d587b10ef61b3c804892922e60cf403781ad1282457c941455b82aa0294007860317e6170499090b117ee42e4130821b07e6156a5f9c60302aa029454a90b926412f2632e81551791180e0aa865d0c052e5e67583e719b92e362a285431c612e1e1ec8d808cbb19740aac5cd02a9297e31f88308c371a8c5cb86a30c350b1694b895c85870b0c16e82c51a450b0e6a582c31cdd278e4f18852927b1cdc335426f82562422010c02103d209bc0768022924f407c1ac46b59b0242e2121c941063e2314493893c82ab35ec130850d04d208542e2828d0b9616fc052935d0a722a4c28f815504861ad49928fbf030a0f6c23e86908d6b4c24948424394be10720aac51f0b8a459c9ae84630b96)) (q (ReplayFast.packedGroup 6 0x35ac1f68c749ac33b5c78e8e771c7a31fc78d4c39988230e41f58bbe953b07dc6b0481b90362a7276ecedd05fe3ec2771c37706f23bfa38fc71f11dd2a7e54f89169d6b08cc2928ff522d92e2e0c182f08693062c1a4452d86ea14b43244285850a2e2a72cc803218d39167618c4f0482370a71cc4ad1f5604ca70dc09d22fd2dae2bc866916d5153e279854e901b2b0c4064e15813e467a707c6a51f79156e2ac855a8afb13042be4ddf8b9a06e26dac0c723d5364e35290da84530b441144d63801e41c2645c1ef20f12fce0fe903e979f083c803454f89d6153a41aceb51069202e007880a8137026c7d94b698b1e164437f4b579b3a473475440cd819a01025a4cf071f3d2bee32e92731671183e276860f249d2b3647181eb122d296e5668a5b16922bec6814b4985ae0b546854acd959a45146d182e31a01222e33f888a953f07dc435480f8af2161487d880e94cb07dc91e4a5b85b20b4c16d8d4a85870b0c72c4a43863e21ca4eecd371d8e36744ef8ea88c9b193419c43f99e963dbc1fc4091883647dc04849c5938a00bc01a8c84938b341c0188c728187030c19a49bf801a26be4df84ed148526b6266892a92af134c35849078d2a107a467c1af19e10b3e6da82cf1b61225e7d583e0907703b420e481b86de0aca406c00f22ae20323dfd1af1bbd16662cc8de08e8b38ec7e34725a076404a325c24f16ae27922edcedb1dc60ec461b457b8a561e922a4cc1104a2310a233c009205d117649088971236474448344198016087220bc45d1db50a060168037179d03be077896683d7119c48c4023817e032c0114143a1d2243a077c9611eea232a061cd810285024620c841701e24b9a030c26d04d609940488061018606e4140846908be11ac2a485db01de15ec2c383e5093e0af400783391b0207ac8dd8dc317262b046b191c31f824c8c64540ef9dde1e9459484d3085e10841d38745075203bc14845db80c2466413680c308be099404881b90502139c5c98d63074d01661b883a720261d148e183a909da01647164549818611a4842447385fa0bfc716843303d10a06061849f00c20a040618a7f07ea11ac234826b245e0ce21fac96712920d8446542b198ba08f470d4281818611ac23481eb04d60cec15e927e83d7133406140e59b52442476b40c381ca18cc0f580910186039413592d3167646ea0f5c0e50c6607aa099c13312ae4e920f5c0c3012209ac96982810aba09b4132809100c203940618e4505620a2c57c83f51bfa07ac4b0896308ce23b2158c0e508c22e4c140855d04da09ac04880c308da0a44893896308e60ccc15e82b10a92129c24988b31ffa3faa2a4d26712c24ffc5f94473865a0bec467890c87eb0cb417d8353229d0ac65f3910918750a0677780c381ca18cc1fe826d04d60994048806101ca0a041fa828b02420c540e282b106620cb42d3847308c24f4c9358c8b01864a0a239d1990f4a2ca423086310c56383c86089ac856335c4140843500c207148cc826d04d6099404880e507ea0a2c239810f02421574197860b056218c42a48ee50826463a2a4d267095a3eac32542b18c160dc43d2863123ea0ac4716831288e711cc27cc50b103111ce8fb80f70f4a47dc6f090c314b50fd61fa843c87f347dc118852500ae107a140c0e50c660ff414043f587ea099421d82911f3e2cec7b7428181ca0184048826b04da071421e828b02420a04198832d0b4e259c4ac926712c223b42398962850310f40908d71121a152414092df037e06548a7428194fe4b7a099c81b27490396135853b012204cc072828101cf46ec7a592d281cb09b404881331c8a0a0407380e5057a14ec1f2806104ca09ac358833902ce0bbc1fc84f9051607f454f92d289f30a44139927f1c72341c6428daf035e0b3c6c642818a7604cc048826b25a6039413592ee81cb14ec19a837101ce04cc030809104d609b41408af90676129c7f2897708c603941d491bb14fe243496f8bab10850ebe2ed91ba8503039c1f2813304ca09ac148827307f2370c2b687be81cf0a0419c80e700c246648018133012209ac97792d28503039c0309199200604cc048826b06560a0414584f8850309ac136809101ce04cc03091992006071413282911c8a0cac17781810b4e12b45a482812199039e030813301220994135826d067639148cc900308c60ebc57c80e725a50ebe19a833b2332400c148818116d2449c1d78f9e89f308cc969413387fa20ec030809104ca09ac1369199038a10f4801828b0242043c3928339046605ec23185a705de12b45a4801502660eb427c8ee5214d1c96030843d0d6204841458435038a20ec1368371065611bc91c81630c2a104c8d78725056126b63d28b29056120ee1fe843d02420a2c03081c52332400c048826504d609b42ae831510764b7c4d691eb225a0ae46508843258a24624d6c4ad21fa3eac93c89412272489241dcbab23ee3b94421890c8e4b463c86045df84421c922d3d12d1b2515f64d6869f0d4a26ba076c0ed1075152617d884285631524983837480c301842348061012209ac15885a70afa0a2c0308667001e15e42c288030d4e12f4407823305f6177a2bec09105620184135857d0b4f18cc969457d84da02441588e4500c2003c2bc8585100620647b58290856301842c4809104ca09ac136855d087a) (q (ReplayFast.packedGroup 6 0x494c7fc4083851e067402c808308da07f499884631eda04641348263059e2e4c5d591bb01ca29fc81b82c481cb495c07242cf84d20464969408380b2044404142cd95723c7427f8f1a858b0b1448640e781ce3552162d28b119506161d88d5881cf0b8c78f409b89fe15c47c88f868107016406280bd001e1f64236846b08c60a2c02c826902320a3c18a80e70136020c0f882c512c9020e4d2894311fe020c4cf40e7851e14ec0734083a4ee020a04dc8db117e237c46389a30105016602c809b03c2042c81c409b830a016417b809a830b016404d82bd051e11b40c2853b00ee003c03a8ae702f203dc08f828b059a086c1678dd517e63efc6b28eef19e22aa479e42cf88da11ac15e828f0a7601640b382cf18ba129422c88c5260a07c47c684cb0f321ef4777926b12820c7c70788e688b314ec48142cf8a764f32166c09b00b20bc204dc1850136143c236811f04ca0a3c29d80f7059e370c7288cf11dde359404483808137061403b800f00ea2b9c236805903fa0a3c08f828b01364da485084e5059a0dc440e9032859b14ec18d8ec281370a2c08f828f08da14ec03b800f00ea2b9c0fe816704e2224c04d918b0ede4afc7df8125219a0b320c2c45903fa0164145826b26620a3c236853b00b207f40c2901f1bfa2fda22cc1fd024611b4235846300b2311c52c828b163e11640b3903919520a3c21a82bd0a76003c178826104321ee42068c5d160a23142cc932099530a3c29d8ca91a4a1afc9928ea088b340e4147853b03fa29640b392cd08b2470c46293210b3232a258fc05903fa0a2c6238a59024611b42358463063611641478435080614ec07b9039160a2c7c6138ead19863b2c692802d26963af2582c53b25111166147853b03fa29640b380f707ca4b345828c271d5a3b2c6fe817d1bd6226c22c4ca9851e14ec071c0f701c5317629d93251205311e02c901e92073ab47668ec9120634e25cbc23b1c05240e0968908859b442c1668902963f442c44d895894d73d0c7288f411d1631fc777405983060162449c24f11262c7c54c8a6b05be2b025a3c47f21211f963f28b9713e307fc1f58f08927b04cc96f428997260a247cf926e8d7f3334774426f9ac2176413780330fda1afc49e46bd8a0a1af2137cd610bb20fb43df40e38f4a27c202cc28f00b24d3c07182e7057a059c07b806104c2358413785d90f7e1fb401987530da20fb449ec929000206bc68e47bf995233ec63f8cb48bb3395467c8d6b1e923a540178b4684df35846a38efb1cd63dd4137458b95f23f4c3df412f9a8e3b5c77d8e6b1dea04bc48444fd89fa1fb401987530da229dc00081af1abd13f66a98f170aa63c7202cc28f00c2038c27e805904c20a3c236853b08d6162c623893d0bb229fc577ccd107da3b5a2ecce390f49162e147846d0a76059c07b83e50bb229fc49e8edf1dae162c61945d98f4a176419e8132927b483453f8ef880b311b4147846b0d6235c41b8853b03fa0a2c030817b08c603dc5c987bf00b22be4201840d04c2104c3e6868705fe0d540998ef915de35840168c3289fb35c4147846d03fa0a2c030817b08d6118c07184a504c213f4623817503fa0a3c235846d18ea0dc429d820d01ee3fd427584e309e624f410e867f001200340128fc719220cf46ad8de119a231744864d5b9ab624346dc83ed1e3a3c5c76b85531aa536e677c8d6b05c63d226adcb790f4a362490681af201531d629d84352799311e147853b12b237843d28d89035e23325aec53b086a46ec4ac44fd9ae20dc4147853b01ee1efc57c84350806103427e8c71242e00a49028b972696400a3f2cf5903fe33e227ecaf9051e10d420684030a7603dc32a8491121e13f410e800b001a00940d1833d0fca2bbc62e934b16ba2ae47844aef99a24d2c77344fd89c213f41d68013002a068c19e8aef0fca317419b8b5d1e1200b46234c5d98ea0b8c67d4b5d866e43e472547e59caa1f9479b4aef9df2334419b8ee693e3334477c8ed718663b7c1f6858a8bb337846c4802f16f23784577920c81c70a3c071934f065607f4145817b0bb207f44f88fd31bfa4b4a2ecc28b051e01842ec49f1821e25dc14c89f1047a2a8a2ecc1db03ba09c46dc82ee81c735c41b8828f037207f4145806102f611ac231827101c6176414791af0f7e10d48dd8b5d12b117660bd828f00c207f414581b91ae209c4071837105e611b40b381db0a9e43345d582ff1542489c648454fa35a210c487890d0bb231c4641863d242e47dc3ea8d5b07623c5a071d2cd06e207f42888c5d03d2038c087854f07c53176966846303fa059c0ed848f1e4e3172801c1ff1e113cae32f920c97e70a9c5f94dd5a06637547b14f2786e2296486685ec920734e46cf8cc312063b2a2f6c09f0bd9385625d853a98bb404c6848d5b143a24325edcc5d17b60b945f44c5598ba2f6c62a8be89b7307a48668e149ab73cac7938d5b0faa36e27fad1af01d249243be841e9fc73f8c0f98880997b064c7698cbd24393fce0f0813501d93f9617f86829e1b15147864fe3953a22aa7d9c1cb01f9096e335825b12793dd66688ef907da35827b5c2ef1c2a09c27a6ccf31ace06bc7784f079c7e022466f4b2387ce36f232dc5470a8a2c8c32d4effa46e4b4a32dc65b1b6117665d982cf26163fcc1f684391b622f242ec8d529dcb) (ReplayFast.packedGroup 6 0x356c72144d78a0e361468c8dcd1c520b9c7278e211baa1cb44a087cb0bae38c42838d851c9635647218e370a0a0ec426b89e89bab1d4472585071b0a35647218e37076227ea6e6cdb9047e374a6dcce4b051e141c6c28db9043620626dcc5071b0a392c81780091ba9141e7248dcd1b72374c1208e290a0e392a6eac28b2169373608f8c049b73365411e8c049b2b047c7244507851e393c3f98c050516404417982fb1c4236546c285070e021c9c4f78d189b2b14847e380090a1a40bc8db902a9ac714ec81a801e983b0b7448445078a0e00ac10b82e11c6110e67478c1d1bc610e46ca823b1cc2377c74b4cb980a62e9260eccb91d2e0a346b18c1d037210e46ca82411cc1358e65c8e97051a0a2c80d853b2086020265cccb91d2d358630593d6997342d402d8521046632e46ef8e8e99730c649dc8e8e887310e41348cb89a4b0e2c365874c8873349421c8c1d211e3a5a03fc05300fb01f402c807e9a5b00f47c444399a5a10e46b04d2d84c234b26b0c26b1d31119e23390b49a5b38940138e6f1d1e09ac74c8e7b0a021b2c3a6838b1d2e14342e68d2c9ab7143456a47658a3e1d92696c3b10a6e147c7424d2585d609ac6928c1d1a5a3a5c73d83b11ab534b673782691a5a3a6465c8439035e39ec2808a75011209847124d5b9d0a3566286851f15e5349674b8d218fe642ca68ed23514073dec001410b8216280a365c0890e2e1b2c3d6916f01720d849cf4ccd8a8a150c7274ca9806e00cc63c4c75887a3b0a155c2ab24da34f2630c90b1fce245212cc64304b1174635485d098bb2f645e28c530aa63142623d1ff23dd07560ee81d49873098469048239ec608dc00f419183b606444114bf3a2e643dc9cf44739836303c32f8c1c856b11cc15a4b9589ca13845ca4bc3806e14141e04b878fe62dee01e932a96bb0ffc4d143bd877a42725a2c79903964262553c5d702562a9a58fc1cb22412bfe1c88a549573109c7c74a7182a6447a52cc1532605102e06d8f7708161b4a525d2951f8d1fce14787f32726118429d47f3851e46fc52c8a710a76189c0dc81d700b247cc94e811b0216047c14584071572423c01e937726261fcc525805107be2bfc582c2bb05d52bfe2f784690a792ae614781b914b22ae4573c2f1159b296c48740ff9f5a03fc6bf4ab9851e46fc08f811114b229c4400853b03fa18640dc930924322d2c16d8c6d24a21c143da915d09b2175479f865f1dd929c6147853b0c5a189c02c91f314b2042c08f8a71083a49ec34b8491243929c6538828f0a76189c0dc91bf00b247cc088828b080e491c55c89bd0c8e097c94e8271211e00f43f9904705d52ae608f811100b229c414791bf23e629641ef8fbf03720dc47d68afe94e30a3c0dc8059023e09ac538837105e22ae2538c28f25ba14ec31389cc94b30a3c8df805923e629c408f811107c609ac145828f037214ec52d82f108d2296212ac54504a92af69018fd694eb00cc53a90e295730c5c57f4aa998da318253ec0590f1d29c602c878f023e042c20e828f0a7611a4989912705e22af452cc917146701641478919112a0d6c47149b5a17625ba4d9cf530201269628f93b4934713344a649578232461a4a0c2d123a9236e006801500f903d602780f4917f11a42358338900b0c0c11946958b9201820d8c1ef015e06c22f6ca331689134e2f68161100a0b9c145842f00b2134a2f6c119100a058417782a7054a0bf417f842f051e09c4145810f02421a540f484f10d6212ac24a85ec900b016419c41618516016419c816105ce1334269c805117d058602c833902320a2c00782ef25de48bc138804105fa0bfc08781210d2a07a4278809f1ff2134c0b048bf80b211ba402c80523ee40ea392d1f70e49224e20687a483eb01641478acd03ea245a241c67908a110d66788dc309063d020fac1f51129058602c828f086a058423745318c5214c41ba4853835e337a40acbb90872306a3eccb8724551f360ba825a84df14ec8df826f0a164b748fc880313991efe18591cb217d1ee60ed928726c91dbe40a83ac8bb34b946d74599978630e22c5d0311ea9153e8d28eba8a1f103c0414433883e020e0508083086513f6944895889e3027c219855714e113a61d483a700124a52241c1e51e5d11662a2809a86973c7c62f83b11e5909be27884e90a6d07f66e68fde825f26cc7bf40e5a4ea0392071d2632189020e24183e080ef13fc63d4075a19a0d2c42d4059810601d40fe805900ee031c14f408380b2031c147846d0a760164429846d01060164249846302ce0a3c07b80e3057a0cac1739111094e077457c84a912ae32f40308261025e09bc3df85d8825f1afc09740e3810611b423580590926118c0b3828f01ee09ac2548db504c20cd43589111094e358c53e845909fa4acc8d980e3229e09bc6f044fd81ee143c8a7920d1bc227c427e450f8f4a1afc4ac44598d6208345c98b7b08261f348d9922b08b21f944da890e88b31afc4878d471cd60b3e1688efa8107020c147819c810707f402c8463051e11ac236808302b64cc403082cf268a162c2538c7516b90b3e235846d051e016404184a90d6207f49988061051636d452282f302ce043c52c8193094e09c493891b30a9d020e02c885300b201040fe829f051e005402c8d71051601847b5911080b30164088808281cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c68f892d016e2592433c49b0142219c88888ca90cf0b9c28681b90c660a3c2379035094e40ec46388df111e2374433912e99db4efc1484ccda6721f6c90d4b5189fe141476c41dd84c20d4a050c26b03ba02846ef840083bb377c0ed850d04d6077427684f31f7610742d092f083bb14340ee826b080211fc0ed820d22fe47040b284bb1f7613ac29c4b3184c2393a55fc65f09fe35da45acc6709ba026a2b8c1af005e04ac2eb833f1662051a117c12b0c7a08bc2b88e41116a33822b8cccd006e14041c787490ea61d343bd86e50f5a051c2b881af06c22d44676422f9cae33f479d833f157e1c6c1174a0b8a0a04ac2eb8a0a8d7b1af43d04867a6b2219a632c26b1a5231946b54d4d87ca397c23e8d54830b06145ec4d2998ca377c68c8d6698cb2f7c15e8d4d0cbe34a470d8c6518cf13fc2f8904f0fd931961348bdf1a9a0b9c6338c7f04c2319270dcd531bbe353a694cbdf05ce175c2ea8d2893631dec39385d7136137ae27f8f730be1041e1bc81069a9b35146ef8d468feb12fc9bb4301860237f2093c6a50316353207cc7a5014a0b8c6c44047811214041bb85450356069c01387f502aa1f3c8b1869d0e9203e43bd82530b2a16dc3e081cd024e011c9cd47f18f6a1fc26f1c503230527c64f883e71e3a27c41f38ceb1aa6378c2ea8f169bc71e4438287b50fe23b5a6eac12b0bae412a675c9f107d60f9c6758db09abf27c41f383eb19d709a466e440985c604ac2eb840893e3357c675855d13e1280e91a82df140536f62e0843c9abf3c247738d5f04d236f479c92350e0a1ed45248f348d274dd47bf43578a020d5a2f6c6930bd935a63468d689ba716244ac43218d1e0c826dcc3f318f1365654e8fe2850b015c1424d6f8fe602026b6c37b1dc52996260926700b229923bec3f30ef90556280815486470c8c7ab4d698bba38b223bc63908ed357616e90269aaf4f045a2912a9aab0f8470d83da9a970164199488b9116200c2374d3d9afe4c5c6e88fac9a3f25943518960972f2e5c6d84d0b9b8614247884ca992e21a744ba4c79881a268a5efcbdf1a7a36525efcd3d1a1635545ef8d571b7235bc2808d691a3e35b428682690a6e31e428f8d5d076232a46a54dcd8a1a206269ecd5517be35a41208d3d037235b239bc3ff05350e5e39b83969b7309ac6aa8bdf1a1609046b480611a7936561308d0a9b0b0264007803b101a2b243778b349ad335b42e68d689aab35546b64ca9995234961f68d249aab32ac6b44d198b8a0182655c5cd194b14ec623c7f314f514ce1f98f6e8a3b142c93285330a3a4662564c07b1592013c0288b34980b13b40078d8122821a0c15c4baf890e11ba144cb931f3e4cdc1444ad7a16a007a2d2c33f181909662d28258925f48ac85f485d974e197c5d0485380662172407c037028e3fdc7cd4805832a0dbc38a803b20ad1c7e02c833a8c5314142f8460f851e0182283c8531aa90ad631482b485530aa430743938d0e19fc25e8804864319fc17f881a861b32ac19088a3061a0cac497805910f20e4c4b984ef08d625ba186c8cd0642228c02c887903de0e4c4b9880f12e21a8418688ef26822562186c8cd0642228c02c88790726141c4ba871f101e2ebc1348ad712e607bc0ba897104c20c348158c05205a01bc4ac4c0580b24d9a186c05910f23e7c186896900c641ea5d7c2f119552b5e655821b05e1203e19088a308d6233419088a300b221e40f7839312e62b5c4b7471f801e141c4ba8cab0642228c2c0897100c20e4c4b986a1175e016443c85790b0a157492186b5101e087c38f4baf8a0e25d41c983211146160402c80610a764c942358c7488f311b44b943218642059c23c8393067111e66558321065a25cc2838975093a11e2190c393064225640b39317051e01c429d8c27023e3b0a538c7d324350c861c98167262e141c4ba897314e221e44b8806b28020c844b5920f043e091c388879b200212744b74a71851e21e42838975119a07b41c98973093a25bc919828d12b21e644778071175d20b614688ee8643141c4ba849d125e0e4c4b985fd02ce0c8423a896e8d13087c9074393919a252c1ae890f0a0e25d4007846912de0e4c59f902312e215742c2857910061a2484188788d133e848e9837322a60a621c9c50712ea19144b684b30d1223344a5818b06d207c44ac846112d611b44518153098a1e4c3c286c31fce034c1dd882d12e229541c88393083e25a2416c50712ea2564230896b119a07c4007894b06ba243c26287970dce11b4451828f029221e46e88fad14e111e6416847895af0a3447780d912b220a63518828905b25bc351828f10f223340f8828d11de03644ac882980de426a23cc97112de1864414894b105a141c4ba8ad708f20164451931723de44e43cb879309fe1f4c3c28f550bf217dc7d285431fce301223ccad712e225bc46681f11296062c414882d0a0e25d443c8ff1226a420c3c986770b1e164427f87851f4a175423c8c05892225b256bc50712ea25c424e896f15ae01649a3887895af18644519317188d141e9d188cc8063140c01882d30d961c0c10b41a983523ff2188d28524560c4226bc4d71b2a301226bce4b09ae141c6c28e371b9a38c46dc8dd3051e03dc86f8ca51a3206bc11f8e2900c239341f6850115ae4f2a6e6c5071b0a0a3c71b83b11c96) (ReplayFast.packedGroup 6 0x1d340f6877b0e4e1bfc3da87ad13de25042f8916502a20d0c1a08659042206d49cd8f9904a6037c5b482968423180437886ed0e661e8c28a82f8816f04a400e8927185a0fb405b401d803a04a20b0c553187904a600380b3124e09ac6328c5f186a31040b08c0b02521d1c36f86e10eea1d3c7c382670b322a0c2388f7f18ad0586135892718be31940038c410a0a02cc4fb8c35057a0cfc2b8894117961cb4393803f0dc61f143a39165034a18642048c49013203440b08c50825306bc1338bca817300dc35e408d87da203a00ecc65016604ac49382e7057a20bc1088c59003a2f3401781af028e1b843a787ed1885007649389fd14023194059812b057a0c5405c82a30e5e1dfc8b4832702560a8c39487170e5a1b8c2a28b5f04aa05140a38129011a07b400e40b98166249c05c432784ce3032108c0b318ca0af427f865f03be09a40598c7f124e09845db41df805e06bc55340b984ce1692059c92705ce02e44e8826b08e6303c05983270872001c63282bd182212841338bfd08b20f9c60a85e918260a3c05e8fc50a762ba425d40b981720c9c1738ddf1ce60ec46ac8e7c817302e4632802901660b9c21c8e6304d208440d78cae81733194173843901660c9c15e83150172077c6ac8ae115ca00a427f838d0e921d54732804b07360e7c2cb84db0a2e4b3c35e86590cae11020efcc6505ce10e401480b309fe0e343a48775017246143aa82bd0cbe1af426d81df073e39fa0efcd59064d02e6173843918ca00a405984ff071a1d3c3da80b914920b9c1938ddf1d1102e605c81a505ce10e46328029016613fc1c6874f0f6a1d243ba8007057a39a4096844b25c211c432a84ad099a399a05ccc65005202cc1738439057a0c540ef82e70872319405984ff057a417c002802904d210e427f838d0ea61b4465683ed0171077e27f8d8d071a1d4c3728f830cbe36b435e85fb227613743c087d11eaa2fba059c26b05ce0af46328439064e249c60d8e791ab23a0c0ef80290a0a0e343a986e501650c9e173826b1d2a0b9c21c83470cbe0c9c003892704d6319415e8c1915e239dc014864b0c32134c1e08cb507da22d21e0ce770872197c27f803f04ce388c22c8d5f013203440d283c11d21192e73b8dad09b20ec43e58e810ea236e46af8f868bd300fc60880370872197c27f826717fa11641f38c13013203440d283c1182d128632f8bb9102a22d2108c65f09fe32bc1088bf304c2387a1a3c2e71cd50c9e1738e8a83bf09a437c404593d2077c0f687271282062c4f7812b041600dc1bb8327068e3334022808d0d650c9e538873c827f1a6c0c5914d217a0c9c3f3939b008a0732059cf831d25028667a91811ca5001e1f2892701660284003813f04d22f3209fc26b124e317c61b8c6505ce10e4017918104c23032003cc6505ce028421c80b3000e0f9413580291de63d141348cf52302098472940b784d22ef2050c0b30142249c1358c6505ce0af405b8e951df2316c0958029028e1b7c3938941067e098472a40b78142249c17380b7183230cc63f8261181102de632802909fe02dc05980a105ce0af473b8aa70cbe3b5a05bc00705ce319405b80b307ca3e1c3a986e50e8e09ac746813f18ca02dc1f28f870e9a1eb43a787b5057a2afa09fcc65016e02cc1f28f870ea61b943a3800705ce399a05bc0a1000e3d0a05acf870e9e1ed43a487270256175c4f7894122ca2424314869b03da02dc37e93aa81673194050800704d2233c77740078142249c6328007016a02cc09f81af1dad04fe00380a107fe337205ac02f07fe223a059c2e718ca09ac493800701660af405a8c411cf20ffc1f9820b0256337c785837b01164774250804900960bcc7028f0307f214aa05ac0a1000e3b5c1f983ff05ce31941358927000e02cc1f280b5195e39c40458543274e02e205ac2e718ca09ac49380a1000e02cc15e82cd0cbe17a2059c3e508723b6c78f8c4307fe00a43258ce0800f09a4632826b014202d441d8f4907e633ec13580a1059a0f9449380071896022c429400798ca0b9c21c812b041600dc1f280071dd646045984007806e0ddc15e808b000e1d4c1c740078dca1b4409f800700ca02ca41dc2691df606bc67d40b587fe0f946328f870ea61b9401b82e7057a02d43a38f83196631941f28f870ea61b9415e8037028e001436890e2816b0f946328f870e9e1ed43a986e50e921c9c13580a105ce0af405a86f914163be237cce6d035e32da05ac2bd05ce319449380a107e60f947c3874d0f5a1d3c3da80b50df22afc65646f998ca028417381af1cd502d67c3874f0f6a1d4c37287490e4e00dc105812b0bae27bc4a08a0b121218a41b5815119a207b43688377016a20ec61940b5831602d44948a77010e436458d86f8907702a403280068c9746041308e408bd335cc5538029188231fc1308c02870f429c476838712b504be096812e8943175c83243e3805e223a050cd5904d202820eec65f0ade04d62f484d88143143449382e7014206e4319886726ba459c29c8135094210b4357864b09121a440ee8652826b14341738633206a04d4237903b067104d60bd820d0a1a06e4173826b124e0284319886722ce16749ae81351bbe192c4bb914707c6086441d488f805200dc5df48678372126c3198867051e4b6418a832b1a3e20444b084cb0f2e)) (q (ReplayFast.packedGroup 6 0x25c0478695170102e62e489ac816709ac047c0b3011e0894342868d0cd60a641b7837106e609a41308a19142a28e451e8a130cbe0cfc47540b3812e0dbc1b980b3231609845d08aa301722ca41708ba68173093c14e870316521eb45b8885d044d02de32f90a48167025c1278ba107da2b645d38b290cbe11645394097849e0a6410f868d0d2e079c3428371012e02cc061826b04c202dc2e6916119da4c440eb80f700b219ac28f80b90252039c5688acf15ba04ae32f898482530dc45858b6307624102073c3ed0a020a64024803306ee0dbc1b8808912522acc8b186c9024a0ec43bd82bb162a45c457540b98066273c4fb87eb0a024c3205bc0b3016e0a6410f837301720a4400f8d6f08da02dc05c8299043e02cc06183730522007c46d908f06de0dc48b38b048187030c0598a8706e20dcc073831700b20a442e68a9881cf0bc4059c0c301ce2a2407380c3016e0dbc1b883730c660ce402c82910b9a171490c82712316100405940e786e204a204bc0c3016e0dc404b80e70253001c319833481cf0a6450b823f1372458451440c3842a02dc14c836f06e20dcc073916101861714138918b1f7e10048a940e7842a274c07389271bbe2792073c23d0531037e3a887ec81870dcc3f9829081731fcc7e940b7814e09a411240b5a2fa1cd2059c1d5061902ae2908d74811b05ac6ae40879e3600161308005000e3b640738f1f21be337c0468087205e00940068009211e38fc78380ab0ae239e2055ce3f04123b640738c41135e38140248f1901430df409691dc800b001c319833b0302059c050833505fa377c8ac902f001200344d7850d064235640468087004a437c847820d0a762a2c9ae814f22ce172c34582b5180a353440f80ab0a0a3e1c3a986e50282000c00282e310a6334a055c34b14fe3bf2050c633000e40bc004850d041a2c649ae80c2811b377c6b34087800e437c6ef8f4c808b32746fd401d916601bc0388862800f01140038087011a09ac1348506800f021c046800704d60284134801d00960de4043808d18ca00a4059812b041609ac15e91dd04c23c1a050cd591e05021e043804518ca007401480b3057a141405080ab00e23752055c2bd18ca02cc00e8029008a021c050812b01561cb43718071028902ae022808704d6001c286808d057a3194059801d005202841d88505025625041b081470dc61f2c8b286190a72147c6ef8f2281431414516408d800e02342d781b8811b021c02280b3057a02842a289b10119028615e8c650166007404384ff008a197c00385d7005202843148dd50f8a059c39389ef05e618cc19c40a184c20af463280b3008a021c27f82690142328a003c2690166021c0228c65000e249c13582bd059a02ac78d8cf9035e04ac82f880f0ae248349e681ff156a3952055c045010e197c13582cd0166249c63282bd062a077c32f85d719ba02e46b98de1016a33c2050c65f03bd02363d5936a810f021c1358f49010e09ac1348f1f18ca011467e81af016604ac49382bd1ab20d2c6ef8b4b0711021e134808704c20114632801d016609ac15e80a11bbe0b3467d8db9005204ac0d7808d04163904782833f0a8a0224804837900960622050c26b169601141308c65003a00a40598cf5035e0282043c26104d609a40228c6501660af411740698a1a1d92022c0451df601146ef8ef2808b0af463280b3003a01141358b51010e01a476b8d59057a3194059801d008a09ac5a8808700d23b4476b850d0bae00a4095863304c238bc2a28089104e40d46f840698bae00a409583ed0fda319c484880f0e921d3c32c87270f6a27bc4a09165016e0ddc034921b27364492043c045003a02cc003826b18ca0af476c80ab13d23be41d880868157029c76c8ef106ee2cb45978b510bae04ac10581a50356037c05586bf025236e432a8ee1076202e2094c02924aa36e42568ee11dee11c402586bb1efd037e1bb85d7005204ac7c389090e921d3c0b487270f6a25048b2813f0be10116135804504d2334a043cd591dc1011615e8c650166175c06f8007003a021c6ac81a5008a18cc28684ff005204ac1058129206a14ec2898df3051e0542022ca1b1992332c1d8804482a300fc13380d1010a02645c68d6d201d04a606f850d15e5037e04384ff0166319400e8927057a0c5406f8fef1dde02d605a8db91abd037e3d28ed7016f00a40229379164901162eb80290d7a27ec96786590cae01143a44087810e15141258fef09fe02cc2eb8c65003a04ac105826b05ce0af41bb874713d2203c36f86e307621bfc3e5851322ca18640a789f11dbe36e4535408789fe02cc2eb8c65003a00a40958007057a0c5405b89e920ca203c1d8836b07ce021c5908ad316362ad458b40b79992099c717408789fe175c014812b04160ddc6b9874720ca203c32c86570dbe1b8437185630e4e137c3e589410c02459422086230a2a1f4439887392239007663280b3124e09ac15e83150252007461b89db13ae2d4461680b70496021c1338bbc810f00dc1bb85d702560fb463387ed1212203c32c86570e921d3c0f681a70e4e1ed44f7894122ca054486c85fd0e7a1cfc39d8733039a1ea417c80870a8208a205bc927003a30b40948c3718ca00dc15e80b30bae0ddc1358b5113ae276c095820b062a30042a280b71f0e242440787490e9e) (ReplayFast.packedGroup 6 0x182c14584a90d7a031c0fd8315094e3f2408785d30cb207ec147852d249e07640ca9195052e10ac0e282708cb3031c254828b094e07ec14784eb2332196413846dfa5de1af2345cc8d0d15135e044808b09ad1af62538315051e01640fd800f018e1af436f84a90d720a3c18a8a1f0d762fe236fc3150a1a1ae47eb88e1043240946d246bd8952031c18a8bf704d637b435c86bb80b20a3c8e493170ad24f7c4cc46b9a1961c8234bc5ef08551a4618a8e1122aa3912346c059051e4c72345cceb24091a164f88f408cb3098c8d881be8caf00d499782168b4b00ec0dd82f28447003c20a8055044507fe2d281fe8c9b233424f896e812f219404b886a8c9701b40f987970f321b9c36c8173039609ea30bd243106a24fa306c69d217918062f28ecc8bff3b0c3268c4e8ac31584911434583160d122f4c9271d8609ac7084045924e011413585f1008a14be08f80b883ff2e5c75640458bd209a402293cc83db325c1f68e12828b076c5a391a509e645fa022c3e50bd200f408f907f1a5a07b4995804f008a138c050c4cd134646940ff40458bd234b4027804320fe059c08f803d265607b4297837707ca09a410e82bd04c23b9426689a3006e36f420f91a70a7e011410380a119ee33e4672812d0a0214640a286df0dfe175467d40a1806e0ddc1f68ef91e8e39540d7812d01124772022cc9b006e0fb40228dd91c2e082404480a08a5f17a4134803d279a047c83f8d2d2656059c0bc817f008617fc10e82bd04c2380c7808cdd1aa63b5c71e820706f200bc0d780891e2e04b429745ffa79a0f9427187e50be712844d145e98bd22e5c2f489271d5917a649385e90be3384476145e9924e169408883e5007641fc2dec1ed1cb605e40ed8473254916962de85a5190e0fb46e445bd9d960fb466145a58476326c1f68e18811f023c3fa4301811e0c02269c08f09a505de04781768b2f023c2f94571811e3d422b1c08f1ffd15560478d84872f023c1cb4551811e2b2228ec08f0a39042e047810a8a83023c3b742b5811e0ad2137c08f04dd01d604780748a63023c298452d811e420228ac08f1979141e0478e1489bf023c29644db811e2bea25fc08f1d6912ee04792288973023c3a244a1811e1df21d2c08f0749120e0478b4e88e7023c59a4021811e0082225c08f2499110604786168857023c40e4409811e38ea1e7c08f24390f2e04790cc8783023c2aa43af811e15421d5c08f23a50e7e04788ba8427023c109438d811e36ea086c08f02190e26047860c86f7023c44e417d811e05f21bac08f15f90dce04783aa86e3023c644436f811e37f21b5c08f09710426047810880f3023c03c4347811e21621a1c08f13990d0604789bc867f023c4bb4327811e216a190c08f0f390c66047877285e7023c38a42ef811e1a42173c08f0d150b2e04784be858f023c1ba41e9811e07a2151c3cf1edd0a66817800915ad07c60f891191fa24eaa14bc08f1012097a13dc1f321a509568fb92e72719094698b91332649093e0528f2b0f4908be117843905c634aa117c2c905962f7a114c5d50bae32cc74383e91ce9050e40f90cb0102236c4ea8b04818709ac2e385bd0b920a342e2826d051e050c040881f04520ebc047890d1a4e391496982fb01860ad2114c08f04da207c0a1828f010209ac2e385bd0b9217142c1800f113a1fa49699237097a10749dd8feb003a08a20a1c08f03f216042c1826d222215dc76985c9103e4e3c0cb905702ce09ac2e385bd051a1714132800f034a050c15e889d0fd23a8c3098fdb1e2235947778d1d0855050e8d98843028508a613585c90b8a160c9698c3b246e3c844ac4225890642b2111c08f03f22bd2108c31926ad082e20689fe83ff36f420f41ed811e01640bf871483cf462c48341df85c60fb432f88b483ab30b40b0c16117a907360038b95043906de1638fa2836b0bbc00382ea834f001c8504169811e003c313862d18720bac4198fda82a316848938fe8828f34fc6a3815117a6069c0b4814726ce32e450441a782a22f4c0d38d4704c2143401e816911b62a2c6a28a3722b506ce235843a83571d243f641a782a22f4c6a38d031a1a348411d8d2e82a3018c0d38d0303560ec46a08d471a8a35640d9801f02a106ce2e68dcc8357051c6a48501035631ac1f687cf0e9a1eb43a986d10e923d9401681b51a86150c0458a0514ee0d5c11383cb14ea164c07d869d031a06cc84b86f2836b051c6a48501035631ac1f687cf0e9a1eb43a986d10e921dec0d38d03005a06d41308d1704a63e64494939f01b2165434e8f6704f506d66a281471a9214040d58c6b07da1f3c3a687ad0e921d543bd81a71a060ddc5298a57040e351c11f8d2f1a5209848178d17001215141298f9922de4e7c4d282230b2a18ec34e8d410dfe3da42ff87de8357069c1348d02834f351c1208d2f1bbe35120b4c0591a7e069c6818039051605a45e98d4704824134697901105f62f7c5898d230c3209420d3cd471a7e0a3c3f98bd302a2051c6a48d3f0a0203dc134826118d6345c1f68f5c82d3047c6a241518762351c6ad8d40829f023c2e1826e828f351c28585c500c209ac6978d03103208ec686413f83de06dc37886f30dce1b647d9816c825309c408c829081cf1d0c13840c383f20cca059c37b01161ae204bc35d10e9023e04b80b3149e))) (q (q (ReplayFast.packedGroup 6 0x197c09a936a855b0ab40da44b58b9a173c1468478842f453c0998d890c4a424c0d28023006a085c0928f7c88f318d459b860b20390eb61ff89a3041710542394131964636c203dc327036901761ff8469129a1054147807b00ba11cc561407b87fe11a44a6841508c2082c5c9828f00f61aac23c8541075a13b400f83150b9a0a3c2348dbd08da1aac007826304d236540989157078a12dc0da8843121a0ccc96f831303b20d4c7068097096a225225bc469056a0cb40b490470a7904c601180bf019612dc0988472896f06d46eb8332896b192c26244b3801e167484344b18b820b1a23cc6870c121502233c04f083d111e0d181e8888b4a34311402b80564b2a21ac1a305e50f36351806b06522c7c89543c780360abc12f43c589aa080a1e1c121021e0f2a1d3c45708810d1e3058346873712f47e343959b8a3b141208c50853f104c1d34047801e1672021c043008d099e021915084a3010c361422380861bda104c0430f4d07b68a7839514fd075617d901c8227060c2a8407b8126044c007807b00761bbc952846b0446253203dc05500f506ae007878c812b0fdc1cd4093812602542b841878b9e0b1a034c2ef0a71010e0c38a5d00d22d3402184b316863dfc3ba87c514922c420c3c187053e08240d581ed03aa02646dc8ae904a227041d88a6084a308247e280430966099c1d889f313da0d047bf86930eee271c35b850d04a240d44e54267841236e4034804309662d945ad8f7f0eea1f145248b1683ab0a7c0c381ed008612cc13381d514ce2dbc3498269152d07561e181d484cf01a453c8b7500d2010c2598b991efe1dfc3bc87090ec61e441e68aab04ce2b6a0f6c2090076044c2de85508357082426684b5096206ac089855108c6267a0d5c209099a01a402184b107864de40f68b5b1b72266c0d583e7173107b602183c326f229bc4fd87490eaa07b44f643c3805a00dc4e0439b822615442aa846b082225320c3c1871442281c0c38069147600dc02181d5144e08242598db9144a28d45178f7f26f21ddc34983b10d6e28344dd82510fe64d9c50841d583aa1d84909429f8412061c034804307ca0ffc1f98a3b1442289c0ea8f650e923e1c5034209967a010c0348b8904122a6c5be8039088a378c1708b208413061c1348a2a830f061c021806917122df459e8033053d061e0218673096a12c410484ff073600cc1f693711f36061c3a4875516de0fcc2668db913522d6c38c846108c609444a289ab0fde22da1cdc043168611143bf86e514ba2a44588429f87da4dc2128c4b7096a4852104c069169a01a41048b65008614140c38db916e9082601980430a0a01a45d18209076227e43f98b99088a1d5c3a78f9b07ca13349d9420980d200cc0219379173106ae9bc8b6e830f0fa41e183c680d309ac034826d030e02e4515418780d2061c05c8b20830f01a4021818727061c043ba844501722df20c3c0b9153501a6135828f00c2061c0d583fd00d22a6a0c3c26b051e01840c341ab80b235bc08f8b82830f0a3c0c3826f1549061e147826f1706047c583828f04de09044f94069960209044f34043830e2ac45d68043030e2ac45c780691751010e5d4818715624db45b38209008628041d88b5280872d9c0c38ab1096e12d401e87f300fa2d4c9b38043159614641d08755035508260c38ab104a228041cd87550e922d4c14f8a3f006608221cdc03d096e12d41cd804300f90a7e0c3936e84a3061c558936d096e12d4025839b0eaa1d240138b530413140447241ed896e12d402583b1073507561f383c4830f2d4c5998bdf173a48d43808775088d05a60da82f1065a165a0a1c0b1010207e40a182cb174a44420a1c1db016202040fc88db030e0c542d281d50a1a423c01e8a8b152605a48b3814283ab061c05881d5052217341049219047607b46ff4209830e02c46b781f90b49075618a8ae6830f075418a8045030e082430c82f1221508260ea804508f1061e18a846b03f2003c01e826104d206fc0c381970412086c236932504a20c4439583bb12ea0a7c3c2879312e619ec4b7429fa15225b2104c46d221507560ea8315008a41fc98b8a95218d075614880b18162044408f87f303aa129c104829f1fd6153476991d8853f04443f98059051e0c5498b8d3d23320a2c85b86b88413082425381d50162044408f81fb00b20c5414f9377237a023c0288a230e424c6a14fc2090162047c3f98e108413129c0588111023e1fcc0fd805901ee06940299377279a35fc15e9057086a082413e918a8413342c6788e510cc2370a0eac0b1023e1fcc02c84a9051626143488eef04d64f1a091c65f1e8502c60fd80c700b202c499481230952261425380591f5a1a342b485b30f821e6c02c923f099a4c7a058c0c703f6016435e828b0cb209ac25380b11afe119c34581d5043a13842718ed30a59075614581fb00123f1c7e490cb164e13ac25040b18cb21af41478dcd03f6031c32c8219094e098413586bd051647dc25480f7034a075435d8cf9053e010c62d8e551e5235ac013820901120de405886c90d6604b47a341d583f6031c9948123094e075421489a283ab129c32c8619018e0a2c130826b0d7a47dc02c84a9051e069416686e1241a37845bc80a51b121b340ea8c7b1e2d1b864ac896712c62584476923b1141196602c86df1fae) (ReplayFast.packedGroup 6 0x11ac0fc9057122e18642548e4706be335210bc2171fad184648d92a71331180e94f89188bd724042ec45e984c20bc221cd35d206a4c8435a8fa8859f26cc26242c9859239ac171843885930b241674579a1aa42e2169c7a50c4a0b4c44d45638bd624fa2a0c64f158d0ebe1b18ac4860307641804107840e041a0c8c1d903210aae06682aa80eb076c03a4083875e020a291caa90a810d563278354853f148c14f402b807200aa297c11f265509662bc825884b7003c12d443383b610ca28ac1970a29027604e85628323064c0c8450f862a2af2185c3af0a1d073e0ad87be80eb073c03a42899fae1f7411cc2a5061506762978239030609ac17882390306003c0ce85770afe18442f481790512180a308cc471cb1180e2bf85770b06016472d88db001e0c6c8858faf1ebe014c65c86111f8e3fac2768b3904ca180a144c28d033b08e402c819d04ca0a442318288833b08e40ce823904d6016472d826d0522449c30983e5150a3faa309cdc31e8635948fe8f108c23311c81a45e984d608e40c180b702ce367476387d51d8108e683f826b0f1e35bc11c82f11fae3b0a11cc081051641fc135878f1ade15742f48053047208c497786ad14b607d20f5c1eb11c518360fb88288c1347c477745ff851e29ea2f5c6130c2d16f634f913e8b47035c059459d89520c322c4c5690c19024e0888093254915d60f988ac8ae740f4138457189b61556541827088633a74218435584ba0d522a0cc6d190200bc68245378c161ff2292d1f70a4a1072233c28f26f9116e493905283ff17240ff445780aa119a1e9c51f23e90eae286938880ff00f403f42ef8eda107216dc241042a0c548308c3705b60bba182c039276d0bbe61b8c2d007230bc9dc861922ba175461842bf899a0afa176c5b31fba29b216bc05900d2003c334866705ae14dc7d086670cd20b5c0348059001e2dac3ee42d7851e0bbc96d42178e420c5a034c49d04d6085c02c800f0b0a15e4034888b0756296c486421780d2085c13589dc842f085c3339022821b299440888d280d319a433382d5021a142c034410d9d8616242c089a3099a24ac086841306f504361a183fd087a016416a846f08b6124422b889b08ca197408642d5801e2dac33392dd06810afe0558dbc841f19fc343868f22020c82066c2d705aa2f7a060cd2705da246a02dc5730a42016c11b857508d218641828541216a0a2c1468aed0aaa0afc1078163016e07646b7916b006a16741f280cd0ae21bd421d80c107a5167621e8ec71cba36722bac05b216a0a3429d45719d662d5a151c43b054610f22aac5211b650afe290805b046e0c142b982bf0a83016c85a853f851a3732140c039050100d601b803517c914f61a080688a730d0429c45379fae358418b43cb8ada371c6838dc51b4e473c6e042fd85e206d41e582fd057514ce3578ab88a5b481c19d451b857a212a270ca431109137e003902e89ab31cc6a783ed1acd12f63f9850d007a137a25bd39d1f3102de6988d37016e34ec69c80bb8b860ff413740b79a7234dc05b8c690232173439b40b787da34dc69784b709aa2f4469c87f3097a41fc8df8291016e02ec0bc817f09423dba05bcd37155e02dc69a44d59a6e138469a84d5076236e469944d587da12dc26a44e187da12dc69780b78a8634045ef8a5b016d12de69b84b717a234e408f803d0a1a173426fc819218a236c61c44b7806634dc69c850d0b9a14dc28f8d33076212da26acd011a62296c8e642838506491225ec5cd1a6d12de135826904c234ec6978c691a2a140469242f984421f8c33c82f8896b1a7c8754485801e15d4205c00f0b8a42521d6cf950bd5054e0a981f300da102a1d2c5810ba105260a4834086f7047c44d42af83ee089210bc49d1255044e30c811304d6085c18a82f11fad085e07b80810b5e14ec613833b0d2a17fa089c06b00de228207fc43d0a6610ea071d25b14d102ae0718413084a16ac08c87f3136e168c28d828f25b6377c087812126221a3c0ba8129022603fc29280ab060a272414b40ff8fe60164157821701fe2fc402c8fad0dbe0c32157cd7f042f256475b907312e9044e1f2894d081e377c08c851b051e4c443f992db0225038e147828b01c5044e2cc8c83048232fa011c11302f611ac2e485cd00ba003c4a682690196085c0dd847308223fcc15784a90196003c0bd847301da04949748493030606940b380231ae20af41bd83a50c4a195c6c443a5a5be4c2c32f896686f72f7c0528d8d1791008e0bd8473030611ac5228022855f0fe49778baa842f044c0bd83ac8227003c4f181f9051e1692078c9b3278101761ff805d08d2253202ec26d04d2173428892e900ba17043088427090a18ac493837102260dec1ff86ab001e2ba420f80f108da0ccc0118fb109be0bec42182170f4a2432011c0f103b6249c25680cb00463fcc17d82af042e4b7a089c48504d2098c2e0826d0b9a0a341bd83ff00ba1aac147800f0b5e195459f86450e56044c1d289a325d2144420f825b01e208c417d8843121a48340528d890c4a4dfc5bc4485896a007c236907e86f7478c15e83ff00ba09b43558619051e003c2d78331065a001c3c785cd08d218ac4d18dbd0a2218441b8837b036a3fec57483f9106e1f3425984fb090a049429f81a525d24b7c985813517be029482f8bc8826b)) (q (ReplayFast.packedGroup 6 0x353c78a85531e1d084e2ea83ac831302240c48252829f08b415383d681fb234c09e891680d30fb488a405f920a2fe202dc05f00b62c3a02fc0690b8a298a02dc3e5029d012e1f2804b1722147c6608c79057e32fc034850b0542152c29c404b87ca012c1f6805b00d2142c07e8eb3161e147c1bd854d14c6084c00f83d300be208a07ec0690b860a8428e81c51182152c07e405b87ca4c247538c791d6d012e1f28c21004e3ac41378eaf26123a9c27f85cd18f23a9415f84cd13460de4025843d024246fc29d8eab09420d0402d847d15d2379c5418085040e14647138545232202da137c3e50b8a09ba1cfcc2104d63f84756850b0b8a20621c6c8db05e6396c0d1436b87e6107a021c14716063b547789063163a30bc7198ccf00862ada1a3cac10a910d0e97e8c948633317462643098026002c03e4303997e046475d42fd998206bc74f42ab8a06408213ac007067505962c98fcb215d00d601a8d0482bf09d47ec408f8516023a010c021051a40440b290350a1a4bbc01085c50b7e1aa41468165202242d40af801509ea12a419082ab0e560c3a155c30306760b1c0c0864508110596010828d2022003c1a3413fa16a16240098164804300842e685bf051e003c0a4935d04c6171425482ab216609a415480a70d52195427a84910e5612948ab8fb900f6324409f8c450bd63f0a09fc28f119a21e418688a3003a04fc7198c37185a116461a407b80f60cd2155c021003e12a41478e5b11b6020401d817f09ea124421a4243836a0bf41538319088d0086252840b26ba171439586a90cd61244010828f003e396c46d808107c242e472f9047055606d44874021851e42cc25285bf001e0e349ae85c50b9a124483380211606090c1848e5f0b39090e2e6828f2166008458185c520ce1cac25285bf001e0e34254824303c2107445c8e5f0619090e24e91fa804317148338491051e090c254802109a2080a010c5c50b7e003c1c6849120ce090c2548d5907a6147c14790b30b8a0104007833b067206d4153802124c209c2121c18108c6147c254824322d50c268d2929b067d0be61e38c90855313b427984e506d6459a0aed0631f720572121c015090508de0fb91ed168a344a0d4cb6b16b1030e33686770b6d018631886b080af01842e282370352067406185c9051a47dc02b8eef00a209ac2c08a7f08d20be20d4c0c3033a08dc2c085c904d6090c96f81a9245e22fa121c19d00ae16b411bc0610b92160c2c0860f1a32099413580c3046e02042568fab03523bba11bc60f2166015a047c28909521a9c0ba8b3f0922191c252829b08c232940eb8243224e4eec15485211b9a09f41388ac322ae08dc28d82f10642410c0478a811afe217c62242a9994a0aa418442438486067a184c3091f7e2562184c1d704d2455c28d82f112190aa6581830d1f7e3aec1348bf485130a2496d92dd0c0e0d0a144c00f16d50a0e2cc8c710c7a1afc171890d00de21aa121cb931691084612b8f9e812340d480886ab0552011c34c40578b9217142c180570b8e0244003832b0b02030c0c0828d03b6090c0d492df203a12041b741db88d612b20d4c3f51dfe014202bc091000e0cac146805725a502462e380c30b02024413592d30a563bbc0288a7e812302442368334812309ac96985a10aee15fc0078df50b06024491b847d0351061e0ed90e480af08c402b852482571a2c65f411b887a36f40c3410b98320ec474040c184ae06b2047c05b042101460478051237602040ce8f411aca3bbc788816719e206bc2578f3c811f09a404791ba813b249c8dd408f924e32e42f84051813a0f9430991bb018229f40288f410b4e3b0c08d805900fe023c0ec872116b23d0c0958eee813b03048dd8a7d013a014408885a71d86046c02c810b050601fc01e808f0a6e3eb45a38fbe850703048dd8111279a184a085c05923e646ea028d1bb14fa02742348050818306748dd409da3764e340888681050501468dd819d2376044402885a702363b0c02c845f09360a243048fbf099e2ebc848839f07ba030408583090139182602c93168513126c02c91bb279a228c53e83291d850a0e8dd819d00a2169c76185f100b247cc141938d051642dc2758ae31f4e4c5a028c5a700b23b0c8dd807f093a4ddc028849f051218222d3cec30b4e01643ee45a780b248e22c4d1f702a1073e0e7915489b7016414788ad11aa04f448c437b8a3e40f21afc37b1d850be658982f0839b001c0e68009137d0b0e8458a6c856315145f742ab85560b0a110c2b11b95070e0f780af0b1103f63c683408047136c07e835f019e008a07ec46b09b60a3447a835f04d2033c4b780cb08da029c02c888112c201bc07e81010da61dac249898721da25e42d0932d17b22f9c6178a4505be245a07ec0d9126e4c1411082470e221c2c36d8fd50e6203f40e182f889b711ac1af80cf12de0164440846d017e032c136829104c62584037843d0a761a14627884f11b632e451b441784d215b21afc1f908d6069482b90cb103e0d7c48b84a70c9a11b420b901705e201fc0da80450a1a2ab48b38596882f11ac1af891703f211b402c888102ce001c195892712c2169c037916718a90d7e30b82bd2222065c86581f920ae11ac0d284a9094e19341af846d1c8e105c76d84db07da3bf230bc2bd08d6185c23689908c2f) (q (ReplayFast.packedGroup 6 0x3f647dc840d09d6138c27b9397072e226a025c04b07ca0f7400583db09c6016c013811f051616ec10e805f2051012e0138409023e016420693970096226a058c0b70952016c01384090e3e2d547068146810b016c08c8c7080b702c4285826500ae009c02c828f03ae46fc40c805b042e143c0ec81d103c210ac806808480b70a3c058904900b6047c02b8eb905161574013840904d607d46cd82e1173d016e058828f0a1620641328027023e03dc08c826b00ae37946e78c8f073e022402d8dd30a6a069453f40b18516009c13580570aba102408f8059051e2fdc9c280bb150202c489182d324ce07aa05dc02704d6015c08f8bf7270a41841458121021e099444d82d703da29fc8a782c10bdd01de18b8a5b11362432013c0bb094a009c02b8119000e09c4070872b046a01dc204811f00b20a3c232938702c20f4c96f830d0c8e405459f833882c302ec11a828f01c2009c02b81190242043c003811f1766003c15e82a90a76141c30c832d0c8e165c0b08c830c7a08a48ae4161804e046405d8121001e08d4154810f051e141c323853b065a165c30c84a5023e001c5d98077057a01644518959061a01c41a38be281c3046405d802700ae0fcc00384910aa9009e178826b01c2102405d8027094a0a3c29d8655023e0b3408c894d080614ec27e853b1136330c7658db9066e3af2070c4090176009c02c84a5129a0a3c29d82f100ee499c87f91c90fba09a469e8ff10f321ef47b083d3081a48e2013c0270175037e2c2851081770a2c05d807701be03840b086a50812016493384cb0f2e1e643e987bd0812059470788f882cb111433c933282c3016403b80bb01be038420492670d4a132c3cc87bd02c20ca488988f882c3224499a88ae81c3038406f80bb00ee0164204926722250386070831500ee0164204926701be02ec08f88bd11f6224418e88e70c16058447482f5054a445c10c82f082c344643ca87c91f9e0d8413b81f10c76215426390050aca029c1f1917482530d6c47d411d911a0d6c45e40e18176037c352807700b2102493384cb0f321ef40708e0f1121038605d80df0d4a01dc02c840924ce132c3cc87bd0f2e1b9c0708fbd11d903861ad8a5908c223c206fc0bb00ee102402c828f01c2499c7c6811d09961e5c373812901be29642308982825302ec147807700b2102493383150d1a0bac14982a51f1a132c3c9899711aa254c39c9142823b0a3c4b140e1851e038429d8425023e01648e48429184e058426940e181760a3c2be80770812047c02c9267239223dc4bd859b01c247141c8811d0a76226c4b1411d81760a3c06f899523de1e4c7ea897b000e015c47b90e7049604a206fc059051e22b205dc0770812047c02c80bb01be264c455811d084a25bc4b0856900e2059498f804d1156258403884ad10ae4a0c61a41658c320af408f828f02c23104614800718be2fac1828c5682c3015c8fc8c26823b02ec20489930d3a0164455807711a6037c4bc859302c2157402b896100e216c43dd87b70eb63f5439c9089130204741458a8e823b44f47c5811d12a1058620489790176264c34e80591156037c14588f502c20c5498f896100e23ef43dd87b70eb63f54844907d0d1226020b0c40912f223d408c805911560af408f816102ca30a4038896082cb038434e840900b222ac08f80f712c201c47de816517761eec0f2824882c310244bc85930d3a0cb47b38a8e81bf016420488ab0176037c204805921fe0af408f828f0a7625840388c3f184e015c0038c5b17d215a456040df8812264a05dc409051e263a03bc1fb018e432c8ec819700ee02ec1f280df00ae001c2b883d281bf02c405d8077018e013494440bb894e0a2c2048059051e228c4b8896f06b623ba03bc0c7219636d403b40858a16468203bc28f237e047c06388fd03f60a2c8ec829703224c4496d8128809b015c17b4027878606a411a86190682191c05d8409094a253420180590952499c14791bf03ae003c090810f0232195415e811f05e214346e69311043206d456a85130b2e3694042804d12b2009c0a3896308b216cc06f807707da3a6c11f8df081bf30b46d68c36804f009c06f8161177e2f346d68bb081bf310462f8dad17b9009e03b802701be382c0e08e1d1d9d070626c87c50f961d543a8839d0f423c0a06fc3ed069608fc9584077992601dc663823f193d01de26c87c50f961d543a8839d086a1e8466b404d81be0c34025804d047e07041a58ce7193201dc631434b87da380468785531c0d013602681610696310462b8bdd035e2f0a026cbbf179a2f045d88bc7176a0ddc1c284d9009a04b4103907482c30fb40b08c4281bf176c5cf87f909b208fc3e58c35185a037c5de44598f821e6c7f88960878708d41b8832d036a0f0c823444781561a0221ac43517ae009c6374435805200bc5e0442f8a6206d2214c059051e4c3c4b1440b80b222ba0d4c00f03511026214842f13450f5e02c904087a727c490243c78b6e1eec4b586e714b108de03682368247048c77743ad84e2004c870437b98a241dc617437985f63a2a15fcbd91a0e08f468842a7a78a3a7a150cdc718a60904763426f854e0a8478980571d5209bc6d7823b1bfe13e478842a785423c4c2e28f1085433c546a7826f1b5e1e4438287b51e1e292476a426f84d209ac66c8f131daa) (ReplayFast.packedGroup 6 0x3edc87c408384de37146d38dc70bb2270a03bcda71b8a361c6e380698cbe0ac2030c56d2399017e0198b6080b747dc2f8404b811201a2013c059051e102402d804b023201dc072805f062a01842c68461129a103c01386bf136a228c6548971078e2562013c06100ee1024072894d081e118414f805f0c66009c08c805b013e2564486863d05c60212030c0e500be18cc025828f0812018403b828b0242043c08c805b004e0ad4055808303b2031433291ad07a606fc67f40c58156020c0ec8121004e043c025828f0812017c03082b5023209841a991d9026502ae0908027021e012c147840900be018415a80e50c6601dc08c805b023e03dc05580c51df23b5c668826100d225344ac889309ad020e0908027021e012c147840900be018415a80e50c560164199807703d20c4c041938508c90316072805f0c66009c03b8d09121d02ae3198aef1df1017e072802700b2017c18b8121021e174c14580c5088e4f8c34c80ab069e0c82062c11900b6016403b802700be35fc06280e5023e18b409540c5804e016402f8a8100ee10244a6912301ca0a2c08f840d018a18b405280fd1b11031603b8409129a103c072802700b2017c18b860b010602ae2048059004e017c18b8121021e039434c85d300ee0a2c08c804b27c63e148ec84ac80bf039403b804b08120334316862701560b1c08b805f08fa12b46da80c4822f01dc20480cd129a100c05580e50c4e18b4090810f0232016c08f8059051e03dc451897112b201c46148bbb184200cc9a58c23010607a40a58cc512dd033603b811f00b20334145804b08120a3c02f8db906be258c47689670b2a15a42da40e5804e01647eb93b90e3e01dc08c805b023e4a24066c959184e01c445140778232016c013805901ee01dc06680e50e3e4ee46618ead1d9601a404583f31d7903962308076819b11847eb40c580960a3c9dc81d7237e02ac329834080ef123c02c8409094e11bc21283e50516012c013811f051e01dc6ef862d0c4e075c8df80ab033e0b1c329833d018a039489180cd0bb6051c07ec2dd146503362048059004e448c933828b051e033447191131231039608c811f016e2e4475c8b9f05c60d9203bc121021e102402c80e500ee10940be84a724ce11bc30c83e50516012c02d8027023e031408b80a5241a03e487e88e322260772072c05b059a129c21283e50232012c013811f00b203dc13084e9018a3784052920d0f4a36245bc865f07c643e2062ca7f018a051a04fc05b023e029490687a501f2197c07e4077894e1094145811900b6009c08f809f00ee4e141d4801503462a843928d4b17ed01de03b809f80b6027c332407783b20a2c08c805b01ca43d4204805908de003c02d85111006046408f804103b21094013828f1542066493a811d050e0d441b8830f00ed047602d866481cb04642048059023e01041f984a708de0a2c090810f004e13ac08e862b0666039417d835509710476275828b0242016c08f844717ee150425c41178f4a2a040b740fd8516012c013840900b20a3c44c892302522492074c8e3112204f445e40bb8a3e4e2c0cf40b181fa22aa025c02700b2012c7eb80b100960c5402d802708121a9c5aa84a5088e25346d580e90c820484145842b27c502c602c804b004e0c5a025c4a901621094025865500b6009c204805924ce02ec5aa871f092202dc26d8117044a25ca08bc059004e136c2049267098a047444a88171026045c48d411d80b2009c06284db08120a2c933811d00b213143c987850f2e1d6c09e840b11520634228913902c219d423d40c5a20a243205dc04b004e01641478127018a232c4a48963058a441405d40c580b202c4212804b004e0a3c0b288a3119a0c340624165824e012c02d802702ca0644767871f0c663d220b2c12700b2102493380b1009606a40b884c5027a1e5c3c9875b0f0a05840b241a980b21024933828f115a223444f84910d4a3fc41ae818b11521e5431f8fcf10620fac898419180b21024933828f032222b4446889f09221a947f8835d031622a43c982950c7e41a20c8c0590812499c26287930e7205c4171813d05a223247da849111a105c602c840924ce13143cb86e700e205c20b2c8c909223f9c468416181d20eec1f389f1076602ac881412780b2102493380b1084a012c32a805b004e0a3c486890f112a205c409890b12320da43528ff10f2e1e4c3cd875b0f0a045c248891518c219bc31f83bf024e058426c82130f8e16443d68209245a089c28b83b282c3012c01380b1084a243c02c840924ce0a3c48c8ff10f261e1448688950922318408f816107ce01c46214161804e016402d890d112a047c0388c5e824f0e0c2b381fd010e3aba08bc7970fa6188423a91390bee17e427f85608163129405840e187b60f742718418818b243c4b88127129502ee35281e2816310244a6404b894a012c204896e809712a402d80270812047c02c83e50162012c05d871f16aa3834062894d272e02ac20989f124190316013871f0d4e352c1f28409129a03a414784650c16016c013800f0d7e045c06280bd056a2cec6eb40bb8096017e02d83028097124405883e50952016c0138409023e016454192b30096352c38f852d0d4e2d5430591df1c1a0f3c206800b272e199481787a480970f9495980270812047c02c828f0096))))) (q (q (q (ReplayFast.packedGroup 6 0x94002828d010a003403083ed23fa06148fb82be80c3482c8fb8fc280b70094002828d010a314c5a580611e4a47dc5b64043800a01840218025000a021400683ed1e623f0c1f2828d0b120e4c9dd82e6808700940028085001a010c02d83ed0729016e8bc82a680870a34012801f23ee0014042800d1d66482c9499018804b0094002826f001a010c02d8ac11a0d016e0428ac11b8a371c0ef8da6804b0a3c012808102ce311c9ae8e5b000a27141378085001a0f9454683ed1e622d2c1f08f3f08e21354172812e808700142b64025924e0094002828d00b60142012c085001a2d04002800d010a09bc01992eb07161d4c3848dc31d860dfc7774005810a00940028f40804b003413783ed006616bc04d4005851e02142868059051a001414c801f1ac600942c4852123ee404485a8091054a004c8708bcf027e3efc2368043003a0c62012c01f1ac6404435593e2800b02142d7800d000a09bc1f684df004a026e13092a31a36394c0ef8e3280b30a342e585bf080e423c28681a7007a0a3c1758d6f01d605fc29e8ffb05e5003667a800d190a016467787d518e500667ce805f0e0a13743f8400d99e209bc00c8057000e137c0028c730016003467a80b504c2333c6538c7f0cbe1514658809b056e0acc1f28fbf09e6225a05accf518e602d467a80f704de0064639850d034e2f1401680570e96001c02c80bd10be416c67740bd803233d402b8005065e09846678ca70cbe15146bc8dea803302f42908019020642da00ccbc519ea006467741038a7e02f605e8cf481d714345498d6e817b33046398c970a1a083405e8bc5007a2e1c66780eb01ef175467740eb99c61fcc16e826f0a0a06746b7817f19e60bcc32f86290f8a1f2c08387510a863e1c67483e5028902f611f8cc08033330463982dd04de141402c8c7b20b618641d5801880b331cc05e80590c32059c0758bc502d609d466040bd80b202f41948cc0817b249c05e405980b203ae0b38d6f19e1016602c80bd99ea32145e2826f18e601c44ef405999e201640038cf50c6631cc48d80b585c6333a02ccbc5198205ac63940119f5211ac7d49321016a074c18a8059008e14ec13980eb0b5603dc05e822d04fa490c02c84a301ce10f400881028213164438e410392ae09c207bc0eb0b563ea499080b503a60c5402c804704d20984676826b01ee086c9218273094608b427d822b0432074c1e8892f203e053a07bcfa900b2011c29d8959087a4f32075c9611f520164023887712c6468c4ad40e78a76391205ac0b5197201fc0ce8a30816b4c847d48059008e0c5485c883f0d1e039c05a80eb01e603fc20e40eb8a7610ec70840e791b600f40758cec81cb21dc907821f12b641f4391879b2781011e7d4846b1f524c8418a80e7008e2e4c423801e808f0a3c43b896103ee011c68f896501ce132c3cc86d90f2a1da47e787970f0625749908fa92162039421189590b4203dc4658a4500c6041407ec0d9019103de2fd81f7015e29b408180d30392072c30d841f0362114c1dd812d011a0fba073c4631f5103964ad828f10ee07dc26589f50f2608fc7ea80cda0fa032614688ec818f48dc9074047862a42c402382f0818b021413840479f524c84858924302b6003c0428315043609840238439035a2a542e890b900fe405c1fa8eee817b33b45fb40b588d63ea2055c47d0959027e1fe89a2810b015c0ce826b0b9217147224083a4120724898405f8cbe0aaa025c23b17f500b61478027010a00b4025853b010609841358dcd26221d2c28f81b9004e09bc03192c10e42017c1d88eb3047e382202fc02701ee0f5c984805e8107009c0428063005a012c1458af9013e35ec9c280b50402020c03190451d65027e14781b90095020e21480830b2a23b2041c0e312c1012e04180270096342c137808500c600b402c8cf11b864f349688e45270a46ec3e791cd0ea60af43848eef066606dc1bc4083804e012c042806300ae3912025c02d04c209ac07b802704de3944678804b1e8100b60428063004e0a2c134802d23ee4b4c145802d23ee09a4013808500c60a3c29d86331af500b6134809f004e09b46d38263019202f4063808500c60a3c055853b237e09bc6db802d0106039c5748b3f07e902ae01382691b86027e064808500c6009c147821505160454136809f270a02ac8dc8e451e82256418089f1021211fc0af40ab804e0214147809f270a09b408a828b04820324031853b016a02ac3198eb281570a3c8df853b004e2564319854e813f08f4120821500c64b4c0dc8de8810b009c1378085013e1fcc0138059022247cc3c7828b015609ac9e640ab82220f943f980271fd617c40298fc704aa462204fc0850fe6009c02c80f7022247cc3c7828b013e17c485b8d0b270a45542758d6500a24f2c3a986d101562a046ed93eb239a097c56f40aba7961d4c368802701ee330417e8000813f01648f9878f02221fcc01380f704d601fc8de803d04c21d2c028809f00bf330402f8e2a813f01641eb85371f510216013808517ce314c04f82e1185d027e04f802701563edc0428ac117cd02ae013809f178a02145f3850901ee09946038c2f01120e045ec409f84da009c0428be718a2314c617837b0a120b8401c8f9d0e0a1ed49708c4c810b09a40138c530a0a03dc5e2826104d600cc1bd8c0718a2) (ReplayFast.packedGroup 6 0xb443b80030dae1b643738799223247bc4b389650b9a3744191890c812b133400140918b9a000a045c15b0115023623580168117009480b407783ee07cc4b0846b114101ce013843c80cb021499d82ee80ab2cdc1ac404980ee019461980291b52081402a80a700923a8402b8ef91dae0fb401983771dde02e403980670fda2b0407d87490ea61d347b286d10f5a0234773808b1736281450782270d66164c04d8138811b015c1f98271014609f45418ae90726121c08d407780ca00a496f407380aa012475080571df23b5c019807300ee3b9c8f3876680ef0194619805500923a8402b8ef91dae0fb428080731dce022c5029163080615ea039c06500923a8402b8ef900aa3b5c1f68eef01720fcc01b888880cb01244938ea080ab334402a8eef028e3b5c6dc807701223bea02aced704d236a40248ea100ae3be44f8814723fa3bea024c0490053051c77d80291de901260a38da905b201245608ed68093012476b8eef07da27c466882691b52025482e40499df23bbc1fe80851dde02e414d403795761e92014c049017200a46198ed71dde01544938ea1006e0f941f68ef9010a0a6a01bc0491dae3e1c3a78037025a175433840498a0a3b5a014c05500ca01240148ed700c604b41f683e91dde3be477380571d420264046406580523b5c05c816702d63a8402b80551df20fb400e40299dae00a4096837d07ca3e1c3a480bd009201540398065273602d2039cea100ae3be400383e51f0e1d243ba91850e9e1ed405c80730d9a02d2039c13d16e6126c2fd847510dd01260968ed7017a3a840038f870e921dd48c2844d0ea61b1c372802900c60df44848141059207346fc820700921acc05f80731dde1e9427480550116103477340bf8152015205ec16b183902e60138eee816b098471a40a1805a02e204dd1371eb5026663c87a4812301544ef8da880ef02543d2405584d23342012cddd03f200940ca82cb174a415a012c09100aa0f940028085002e01dc012930880ef0264002805507ca005c2d085ff051e236c6ee80770b9e1734190903301362e9469681fe813737742d0805507ca07e422b82cb08c6145204cc05507ca0a3c0488085197232fc9848e5b15d2014c2e7828d073502462ff80911bba07e414788048123377403b828f01220a340e790b709da236c15c40919bba01dc147831b02b6236c2bc4055894e02446ee8077001e44444878055100e00f452d40559bba44440cb8179000a005c2d085ff03f2015422b81870ae24d7402d409180ee09a4566407992fa0c7c498407780ee37740fc807f010a0a3c1468cb9100a42dc138911109d624ca03bc28f1bba236c0fc880505e2086c03c8aad0bfe01da03cc05b05e101de8b382bb0369016e01e807d009e37740bf828f05e62dec134826100fe016c85084e3000617fc14788db1bba059c002808500c601dc85c920f20661cac10780a107ca108c1478079008e0434048928d064a287486b8916812322144c8809112f901e605b89031d420b8c7664077810a0c6c05b8cc31d423b3475681df1d95016e6ee846d04363774175803d02fe0a3c1798b7b11b60a34134826100fe016c7fd902300ee167c00185cf0b82112c2594077857a0a3c46d8ddd02fe001404280630cfe1a3c54a832720ae3eac0ed83e50846059c4818061851e011c2709305118a07bc88d89f512fa20a418f80d911cd016e10d8ddd057a0a3c146826904c205fc03f803d000a003c04290b9035a0c4435a805b071a129c6ee8167010a01140a1890280b7003c04287d907aa005a021c08508463e3a012c03b08cd005e4a68002800b0a3c877400380b6005c00280250006341c13180b4802f0014012800304de0854049856d27c1001613780850b5e016c00289c5008602f4075400584c60a3402d826f010a001400b8d671e8a01844ef401784de016c2b68263000a0a7438187ad20a216bc1ab80170206051c6fb89df246e2c0a00bc28d00b6026c1508f3316ee0e4c04c83fb15d20b9a002c05b0ada09bc82880050136021414785af1b8e37146d38be700ee197c0108870800b016c042874b0b5e0af403c8fc31bee001413180171b8e361c32f85450ad61ebc3da92e11b81005e002826300b601e46fb80851f860af413785af0072005c5bb854500bd01e6146805b013614849778232800702140028269019602fc06781a504de0a3c2d7856d01ee0a7438387030dc61eb40838f4517be06ec0de83571e662ba4087807902ce000a087c09b05422ddc2f682e6820f09bc00282690ada03dc14e87070dc6033c0d2828f021e041c0a3937b13be059c0388551185d043e1378085000a09a42b680f7053a1c1c37180cf034a0a3c6b3937b13be059c038855118a1041e137800504d215b407b9051020716bc00c40f7810a0014134826f0e9641440d283ca800b09bc042800d000a010c6e38dc51b4e077c68340eb9b8a369c6e3865f16fd02f6002808504de010c90c40b5804a02141478d87016a0f9440685d8816b02146e2826f006e16bc951409b80b6370c777809b05c23d0a04dc0851e8209bc04d8e510b5e016c6e180390a8a048c155409d865648e204dc05b1b86098c021826e8123446c4fa405b84d20012021c00d004a00141468085008639149698f411aca47dc1f6809d239a0b7c77740438122010c02d409180b6)) (q (ReplayFast.packedGroup 6 0x1964cb82af00b5017e253802908d601cc9a78007034a059c0248dc31aca280c137402988da000c04380cb08d6129c00b81bb03f200a40b7833f01da049419580f306de001c15e81a502ce104413185cd005a4ba401585af26164b7c2a380650a8a04c432b805f17bd021e888819308d600b401480072196207c0fc9057094e005c2d0832b04e20a3487091b103ce1ee408d84f30b9e0e9a032c44f12dd00a6253817b00ca11ac00b802908e6105400140298306432c40f911108d6005c0fc808709c613948d28697271e173401480e6810f207c888846b002e021c8d2938f0b9a021c23580172222469440f938f066a048c86581f901ce00a46b4811a81cf00b41e9890e810f000c0fc881f219613cc34b935d00ca11ac00b802d081a00a40be890e8053210c117802880cb0cd423580170b4200b40fc815b01ce444440f8187083e13cc9ae85590d2e0194493808716f21e949068c7f0149039e0fc816f0006010c04f85cd005a093c07c891c8177017400140a18b9e12c204fc05d00c901362b488ac805b0134016819d010a14ec02b826b01423912016c09f08d202ec01681948177021405d402d967600b205dc2651f3e045204fc26d013e09ac2b6826f04d6021405d84690936121c28e86c5032102ee073819d01fa0f942c38ac11b6e02ec6e140fd810a15744b180fd124216a448f417182e207a20cac0850229039e0ce826b010a01cc0ca80570512039a0cac26b010a015c039826d04ca06540ce8e44832b02140e29199100215cc0d5854b068106466e18feb158100b604291270b5603cc0168072831f415400f418586da0364111417f864a4ccc01ac6790c3d00ae140802b0069019603b8334805b00b4032411b805a046a0bec02d05050436016810c82f300b491840ff805a03fa0a4c02d0545003e007814882e300b41e24097805a025a0b7c02d0b4905ae00789d882cb00b439b4161805a31d20afc02d11b503d601680f4829f00b46ca414b805a2a720a3c00f079105160168a9e828700b41424141805a12ea076c00f01d904fe01684e0827b003c4f1412f805a32ea00ec02d003904b6016914a825700b495b4129801e0e22093c00f1fd9048e0078d80824300b4408411f801e192208ec00f0335046601691e0822f00b48ab40d1805a034208ac02d05210446016843a821f00b4101410b805a1ffa083c02d0ff5040e016886a81fb00b443640fb805a21d207bc00f09f503c6016886881d700b443d40e5805a21da066c02d110503260168872817f00b443240bd805a218205cc02d10f90206016888080ff00b4442407d805a21e202dc02d110d0166016887e80970164615804b17d901666f78342807b00f4027c02d010100f601e80b9043a139403e804f005a236c02c818302ce01fc02d8ced0d1e1a0485c831b056e336c0168b7b00b201440c1807f00b602f40d940b980b2060c02d846b017200f403e804f005a2dec02c818300fe003c1308291017a086c595843b0d6a3b0c0289320817300f403e804f00b2060c03f802d00b61a04676405980b212f205ac049016a009c5f1863305b6307a05ad3b9185d009e05a85af185e373401380b8817b09846a840b9a7720a441308f9f23c102d61358c3504d22ef41308c011e1a30b204cc55b2359022e0ef85531e2d010e048849d09520a3c02184a51585010e04c86a9010a022c1ff80430cfa0dcc028408b84d202d424882f1095213d4993828f0d520214134800300ba36f400b915700f60cac1018b130486105404540b5974a1244147800300ba026425480a7016a02f40868325132202e444240b5851e026425480a7016a02f60868917017221aa05ac28f000601746de80990952029c08680b5017a21fc44088851f9a114404b85f50d0502f614780a709520264001805d051a02d408682691b7a02e447a898701b201bc0c68c8b184e2fa470683351fca46d205cc06f059d02d646b88d310ca01bc078409989520a3c04d8ac3174a026204dc3ff0005026604286a9051a12a4147800300ee01741ff823122ae36f400f906700f5022e288825a810f042c73b4077805a021c001842d08d6109c4ad8877114201ac06d8077020a1b4c7ea80990daa3f3c3c2876b12b21abc2e0808b12ce0a3447690ed21ce257c1258edd1292291c24688ca813300b443b8003010e109c4ad80db00ee11ac450806b020a1b4c7ea8081003e087c066408b810a1244833895f21922522043c087005a21dc4b080991142365405a4087810e11b4023408780060214016809b10ee258403b80bd1142022c197832b1a3e243405c89670d52419c2558499051a17044a4895912be23b40c7863f01b21e1c3f083bb07d2029c1f58c7722221afc04391b305be363a05cc09b017a2284045832b121a0cbc4b2802d10ee01dc4b085e5215602e205ec09b005a21dc03b8961016b01ac25489670d3e426c01680fd10ed026e4b088cb0132026c36c879908da347c851409b813211b405a80bd119600b44b0895b021a026c68f8965017e039406440bf9196428c3c98fd50f2e1f4c4b2895d0bf64aac06640bd805a25840868099065e259494b80b988c6257205ac8cb005a258443b80030846256405780fd07e1026e01688770136000a04cc02d021a232c43b8003114201ac04c809b94da3ddc4ac842312b5026645088cb12c2) (ReplayFast.packedGroup 6 0x11fc8d385cf03b613ac279880a803714a485b4017802e02147b8801904e1005e00b800700360a3401d83df0016004c525403b89d6138c7a7401b802e001c00d800b07be02341e0833a8037005c003808d01c23dc400c902f043a138c27283df00363eac08d833b06660ae43058313219604cc02440178122001400f9237051a00ec00b84e700ed00ee1198367046100e6146901d248208c2002c021124e001400b804f007a000c14685cf0b9a168400c808503fe47dc0e79155216e0c1c275843307a610441ba402b81ae0412012c0c50033006401d8309004a026c06840258032013c01480248033024400c802b0006017413a809508de0ce40b1809b002e00e410591a88073025404d800300ba00ac00c8043002e0214288846f067218548d484ad0746047c050402b803200a404d80430056000c0bd818116ba076c1ec85f280570064015809b000e0214195803900062d741fc930a807327c4010402b80060ffc00c818102f600ac0a0803f0006010c04f8049025e01bc5ed8064805700a400cc0bb0032011c00c8091010a09a400f92370c4a0b4c906826316f215142d78241187e00e412782aa8033007c91b826904c600ac02580850b5e296c09880191b46366c6cc8d8300d2365a00cc5af028a3ac400c8e9a828b4424048877082633abc6d08eb72211040e00c8624816b22ac01188d28127471c08a4033812602d404180850b5e00cc75e8b9b1d9500ce0198c7c81270ffc025809302620fdc081804b007614bc0888f6f022904c60398103809602de235804e816b32ac02540839d56012c041826f20fe02dc6cc81670faa3ac2049c0250125020e01e804b809600b4614404b809602d4134804b97c202dc2ae8c2102063afc04191fd0095040e05b810317c2308461591fd13be0f9c6118c251576226c58681648207007c0b28c24816b09845ff8bbb184200cc280855d1d7e1fb43a686cb0169020e2ae8215010616bc138827d0229020e2ae8ebf177630840418be1006602d40818f971855040e3d987091f3a30aa041cc21006614041308bff0a8a3e640aa87ab0ef6094c13991f711362c346e6407d8bce020a036c2110229008601088a308d60072010c959004225cc234801c804301f4036896b02a625a400e9401080a25c434d8087004225d2041c5e11f4901b622f801d80da11b400e406d92de01f44ac897300de183403680d9105901b603e896f12b24f043cc86d903ee041406c88ef0d4627d44b4897100e64d4486e401d914601f44b781f7003a01b44b993171aad01b600e88a300fa25bc0fb800f12ea1a7c2de89f50f3225a436c810501b223bc146895912de25c40398aff224d019603280970206243444a806d015e2464007891d0d3a04c43ae87bd1f7a238c2348917046e423483585b30772020c06a85650ad206944294131820602bc48c800f123a1a743cc913f08d2245a032c065012e3f5a092d1351fe219e42c54065923602bc48c8103121a02c4032889481631a8405887c30fb64d52058c6dd0dd609ec0e5911e80cb246c23580af1232019448b40af812e02bc05841178846000a074c5c1000502c6074890c815f040c04b8895121a000c213891102a6117c489409788d62434081806f012e040c48b8145015e244448c906b01b2238c86e839101fe449a04bc0970006108c0578910812f025c0588103012e036c48880d911c616ac0698145122e2464039841d0722437204bc917012e051484d810281d3245c04b8103112a44fc3cc86d904f602c608180d9051a238a057c917012e27d408140978d461a7c48d800f1239020e14688c31232020c04b89ea810702bc48c86a50206130444a9209035e020a04bc1cb0f321b6448c86a5112a434448c8103098204040d78097001e3f5a057c103112a003c1e6891a8107040c48e891920021e547e7869f015e01ac04140af8206247408680af121e123c48a906f1232247408190010f261e1409b813b021a24547c0810320021e6436c881300d6443c7bb85a2812f043405888950206205c409891d027604dc02f890b20021e547e787930f0a00b404b891524fa3e048ce890f0776029c035840120fe02d202fd0010f2a1f247e787930e721e7c34f836927f6450c0c593ab0c761d0405486630bae05340c2805f04a1025e8e38d9301d1023e44d807680bf035c0c4400f801e12141448b59011e0452007c057167e190c320800f16aa001c196833109521274252810f036a05a4823827f022e09c2007c00f00be05bc08a405f894a049459f800f08da12a4248849d0c86191c039805f12b20b140ae405f9dde014402f92791c1a0e4452a8894801f11b4027849d024a2cfc32381750952010c007848502620ccc18a8077094a025c05a8cd10f4a3be400e8db9134d025e086804f061a38340be84c51b72025c32580f9112905be319808e8263003c1d2412580ae0b52091c45b25bd046e04288b881bf086c06f40fd80ae4802076c0030229039e042938081c7074418040cb810a3e3a043c0850a6501960a28224806b12a42368029037200d202fcf431aca0b8c7774035810e017c0148049006a105c032403580be00a418a846b03f200d4011408783f200a40b2905700be0c54235853b009200d46504065923a00b429d93c8806b3e3482b861100ca130c3018797044a038c3e980350289))) (q (q (ReplayFast.packedGroup 6 0xe648d5402b80ce00aa047c5fd063e3d52046c6051f01022e03d9126811300f45c5401d8922266401c80891322124c46b91190d4a007486d88f8803b123c248899900fe00e4044849311ae00740e191c712a9022603f8039011225542448973091a235c0e1849d133102262448039091626644b981a10ca201fc8e388f90b2a036457b87b71faa09e412583588007000c049406d800601b2043c003261d021600189628107000c2ba407b800603fa03cc003029101de001816480eb000c0b0407380064722038c0031b7d01a60018f8c80c7000c93b40618006046202ec0030a75014e0018110809b000c47b4047800625ea021c0030199010600188d4807f000c49c40398006265201bc003131d00a60018952804b000c4c4401f8006212200cc0031099005e00188ac802b000c4c14013800601ca005c003132d00260018114800f000c02688b0800b14047c9838e800702440018009001602540028423094a0054086800700c6004c98284b5099604fc3cc86d91eee01e2009c03d00c6004a003c28d0b9e00142118009000e007c00c821f1e96407444d8637000a12940038967012a012c1468009002e006e450806b01c9005e2318016803300240038005094a0a34211800b012a011c09f87dd027a01bc0304013800e00da004c00700160254004920f246e2902004c013000e002400f8b93011d0026009800700120af400283e500c600f40418ac11b3d004e00980150032013c0ad80070052211c0af83090012002c002804700a2108c00d8239051a03d406e837480370064012828d0035009600c80070052013c423800b008e01442e78009127e0a340298005091e364200cc0250016011c0038009000a0f9400c80850b5e48346f08d89059a0f8c2f48b79096e06bc3d240298e32001c0634025800e001408b8526800f001425380190012001c00580390a4601040018013007e0af404285af051a17342e785c1243e00941568271036a09741a681d50252110449381230442040c9854025800617042e785cd051a002c01c8339001201040098005084612fc01481b500f601d40ab80248053002400382bd00520c2400280030846002c01c8339008603d40bb40438012001c15e81a302be00a201fc0950016347c00280030846043401c896712ca0a3401f8387099500fe4a1899d134200fc47f4041891e001201fc6390bfa177a01cc0390012001c01f82a5000a0064042882b080100fe004832b00160254237903b246e0254005809d001100e604a80090656002c00c8085000e0a34138800508de18540b184a725de02847e0810f0aae0a5a019c07100de02f2012c179007d002600281170012000c0198091004a002c04a8019010a09c41468d8b007202bc02082ff1a1101060ad80a1062617742ab834d05f100e60018009012a002c0198d8b20660a3400c8025010a17042e7809117ee0c240af80f506422a841ba403380120094019884305f6296a019c003000a108c29580090016025c8d440258122002403b803d000a0f9400c80850b5e00949068de10f4a093c130856f16f21ec4044805c804b002400180050846002c274852708c60cea009c4a50009002600185cd00060024020828d00320214005831b0d5200942e0801304e100963548019010a407411886470759002600280030846002c19a8019010a0c6c02082710b9e170414680090072004e002842300160cd45fb8d7d02be00cc40d862e801300140018041051a002c19a831b012a00246be80248013087c8aa823120c200240098a7f14b605ac22e404180160cd401e828d031d002e0058015894e0012005c091002a0104130803d001614ac00283e500320214007828d0086415403b920d16f21e946f0808902660cf48b7871b00bb1b3c9d48d888087024414686ab002a0104003847880830a340058015012203a407386ab0032021423c862b01c609c40a184f1007f0cfc0b840398a5600dc031889a806f0014012c3f3006500560488085002a00942ff82212616003c4b3865f0245009600a8077007a00946b8801e804b00f401b4015802a00f40128037800e007a012c015007a024404a801f062a003c024810d025e43f4262864b08da49a200ac00f01221aac07485ff17ee0dc4315800b08c200946b8893d002a03f40a34025812217fc35580e917ee0dc4012862b057a10bc014c01917660214985800507ca16bc32d4025844202149858619000a0f942d784950ca224f415e81dd25bd005e1268960802b0ea44a384e9002a0c841a680248017045c002c021000a00640428e5f07a50016002800b003e48dc01480170b9a0542014c0170016001400c8085003e48dc01480cb007237849068037014a022c6c44039805201dc00580050072007a014c00b000a007c91b8019010a1aac2e78051008e4c244ac400b80160a3400b85a106e202640148007004900a6005800f002e02442d0808700820ccc014803e8083002c00b80910b42039c20686ab0c32001404285af0d3201dc57480a30f4a48345bc80a50a8a03e409a403f81560dc201dc64b2781002e00185cf051a005c0488087081a4b6401484110016001400c833f00820c2c1c98159023a049c27584e32422076a005c003000e002c10e801704ea138c20891a7067d002e0018017081a001c208800b066a2ba48d48029067e) (ReplayFast.packedGroup 6 0x10c3ca8fcf005a03b413784010836029c13480eb233a4ffc1b1865f1582371a009c04701b611b48868016801b000c00e8069000e006c0068021002609bc26187930f321e1436c87bd0046010c005802503ee01bc015810507d2072485440238b6615a41f6802b00b500361f2801b034a000c00e806909861e5c3cc875b0db21ef40068025131a0164011806f005641ac1dc80d510a5003600e8005001a11b40a5400d803a01a426187990f7a1b641f2801b034a0014000802b0086383c06780f10022001c0068043003a43741c8807a805701bc0804001803a01a426187990db21e5c3ad80010086002c03786391eee041402380d3039203643c3804d077616ac20f8391076d000600e806909861e643de87930f0a00142d992d70b2600ac085810700b6000401186c91eca2da45028477087e118405c402ba5ae163c2c984c30f321ef406187970eb601bc83583b9039203543c390e31ef245da00dc00700060074034800501ca0214800879321b61dac47684a70035008e2b285b28037257c04280e50042004c1de895b224e2cec5a44003800a000c00d806f00d611b4450401b80060014072801188da00ca004c0690016016c87888fa80070074034800903ee000c26587990f7a006c02080110045006e004801d00d207dc26587990db20404053810501a6065c24b8007005a0084009801b18a20dd402740098006016c05f801d0086125c01085692589000e00e8069000e0484004804300b644643cc87bd0006008407290d71c1e46341c880f10b2601e42dc80ea8007016c02181a5003a24ec001812a8013007403480090047123c010401d800a001c0408037003a2584007806f1326012c010848f010200dc09089930d3a4d0447a89e112f201bc4228841130e063431c802308f64af41dd8f6f07220edc3af875b0dba1eec01581010b663d6c0568a050aca157c2c880b30d82110c37d40238d3a278403787890f161d6c3c186d90f7a0edc1dc802b020a04042d98f5b039615943f685910e921d545b484370741007600388d30952264c04080b500d6059c003802d009e129c009837a803709bc1f6800c802316cc2b4805b27e62362004c1f70585001600280070012010c01b8085007201c401d80168013001c002814f009e0174004899100fe25944578ff100de43743258c4f072246a43ee4009800a001c004808121fe258405888aa8013001c0318005029e013c02e84cb25ae1e5c33c87d31eaa3ea43ee812d0066294462783912351001602e800702ce00240088065000a018c192801d006e210442280b512c2008c090806f13c225e4018821f048e1c44387870d0db61f5c3dd8a6d003616ca018c00700da3834024401d800a0024008806503ee0c9494b822508c6005200dc3250b6e05fc33c858f0b2201f430e400580120174003802d132200e44b2806f000a0084009826f1e820fb45c2400592ca00240088065000e26440fb80390d4a2784037934111f225f42d580f3000a07e402e80cf0956415c3088048800b25f400e898b00721a940fb885111ae428c9f9906b170a463484187970f2a035c05686770b1e1d6c7e78831077602cc20f813907220d8c00283b480230024003801b021a00444c88039003a259446b86a5268227844c5806f11f225f4851906b170a463484193f30b5603cc3cb80d5015a19dc3ad88310776293420f8f6507221d241c783b48023001c00d810d001200c44b08085024a43cc00888ec8063001c031801b021a00240378035006e234c9a088f5008a0e44028832b0182254401b806f076e1d643af875d0eb61ce43c087130dba1f5c3dd8a6d020a040499985b30186072c33c8f5508aa26047c5920f0526087c1a2834900620912028c391000e00dc49b91e5011d01160038035003604340048063006e27844bc9341011623d201ac009000e018c00d805d14a213bc1c88051006a00fc0208045009a0364306404580a6030403c8f6f005200941dd8a5e806b001c02e8a51072201bc028801300a6043483590ad01a616341b5401b806a022409e400980ba00b403f801b00ae00d409e8009008a129c0104009807a32e400440578086001c040810d1fe21e5c3c987950f321f4c3c28fcf0f921ef40478e0f019203c406080670922015c02c406781f602fc02186a50216016c095806680af490c016856301f63f9c1dd82590e5644cc11680df01ed006e03f80070102010c02e8065064a006c03f8065064a00d403a84ab0c02016a00dc10d0449001e23580070066006a003c46900e61274003899900fe015c010804b093e235a02bc00712ca01cc03f849d13321a7402e846b009e22bc62781f3084227844be404b8ad20bb2003c0b700ba001c0b38329009609d45f4805706760af40418ac1012601dc627400788d60174039849d114202f40898c4f18b6001c0108421114a117c91088a681071334137407388d611a400b804301060214037849d001600e4039869b0dd2117c00a4093899a4f32004ca3100110246218841e80cf18ec03393ab27f61d043fb85f90bee1c7202fd0010f2a3f3c0fb805f0276131a033c7390d4a4eac31d914327f6099c1b087410bc640142eb8108805f15a42af856520021e543e48fcf0f261e143b59193233a18e495e8f81005e04dc054900516e617543e28f650eea1bfc3598a4d0892)) (q (ReplayFast.packedGroup 4 0x9c0ec8054801711b40024009804a41ac037895e800300740348007001a043426587990db20014008800100260004005801d00d2001c006810d09961e4c3c280411f020eec00887990db21e547e787970dce007c00e8019099200a4002846d08c2021400b8087002a0ebc88691d720da01940698315007e0a9492c80908003004400e8069000e003408684cb0f321ef436c87930f0a1e5c3ad800521b6002400d839108da008400088cb11da02344ad402193c2036c88788a0800300ac2d9806f07720fb43f680010e922c247c0401b800e0034086801d00d2132c00890db0f261dac8d5801b0042001c4ad808b11d9008600e8007001a0434008801b00d2132c3c9876b2356002486d87951f9e001430c8b3b08da256c41088cb104a23b410888a107ea03bc1d7802e8013004400e8007001a0434004801b12cd002600e8009001a23640348007021a132c3cc80110f7a00844f0896680430e44034897f1ede0eec0618830803701bc86e401180b6010c00e8069000e003408684cb0f321ef400880210ad216ca008c00d017e00740348007021a000c26587930f0a016402d8f810776010c3cc87bd000a006c0728e0f01e23dbc1c8801121b9006e00d80610009006e1f2800300b2003405f801d00d2001c08684cb0f261e1402d8f810776) (q (ReplayFast.packedGroup 1 0x1e5c373801100020094468898d107220f486d88f30012072c00588a900d6071c0b68173170a01940d78137062a0c7402f8935129e4fac1748257007a) (ReplayFast.packedGroup 0 0x4007800480030074002800700d2000c006810d0996)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30907 : (runProg 6 (evenMask 217) (s30907,get4 s30907 0) p30907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h32 h40 h52 h84 h86 h88 h94 h96 h100 h106 h108 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s30907 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4008 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),(R Z6027 u122 122),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1973 u98 98),(R Z6782 u94 94),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u63 Z3036 63),(R (R Z7356 u98 98) u105 105),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4855 u32 32) u96 96),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 Z1161 88),Z6170,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u110 Z2331 110),(R Z6907 u98 98),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3250 127),(R Z7602 u52 52),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5477,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1375,(R Z6467 u40 40),Z1375,Z1375⟩,⟨(R u49 Z2547 49),(R Z7041 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,(R (R Z7738 u52 52) u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z5739 u32 32) u96 96),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6642 u40 40) u52 52),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u86 Z2794 86),(R Z7187 u122 122),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4513 u32 32) u96 96) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z922 20),(R Z6063 u98 98),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2058,(R Z6819 u98 98),Z2058,Z2058⟩,⟨(R (R Z3095 u44 44) u52 52),Z7415,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5002 u32 32) u96 96) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1259,(R Z6212 u105 105),Z1259,Z1259⟩,⟨(R u110 Z2388 110),Z6934,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u63 Z3269 63),(R (R Z7640 u52 52) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u88 Z399 88),(R Z5547 u100 100),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1404,(R (R Z6507 u40 40) u94 94),Z1404,Z1404⟩,⟨(R u113 Z2624 113),(R Z7095 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3540,(R (R Z7779 u40 40) u52 52),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z660 79),(R Z5779 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1791,(R Z6702 u52 52),Z1791,Z1791⟩,⟨(R u127 Z2840 127),Z7236,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4537 u32 32) u96 96),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u20 Z984 20),(R Z6100 u122 122),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2096,(R Z6846 u98 98),Z2096,Z2096⟩,⟨(R u127 Z3151 127),(R (R Z7452 u98 98) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u86 Z283 86),Z5103,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1290,(R Z6270 u105 105),Z1290,Z1290⟩,⟨Z2454,(R Z6975 u40 40),Z2454,Z2454⟩,⟨Z3326,(R (R Z7667 u40 40) u105 105),Z3326,Z3326⟩⟩,⟨⟨(R Z481 u42 42),(R Z5611 u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1464,(R (R Z6546 u98 98) u105 105),Z1464,Z1464⟩,⟨(R u49 Z2701 49),(R (R Z7119 u74 74) u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3596,(R (R Z7830 u40 40) u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z726 15),(R Z5959 u74 74),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1880,Z6722,Z1880,Z1880⟩,⟨(R u88 Z2895 88),(R (R Z7272 u40 40) u105 105),(R u88 Z2895 88),(R u88 Z2895 88)⟩,Z3831⟩⟩,⟨⟨⟨Z139,(R (R Z4740 u32 32) u96 96),Z139,Z139⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z6135 u74 74),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6884 u74 74),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3198 u46 46),(R Z7577 u122 122),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z320 15),Z5419,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1306,(R Z6405 u94 94),Z1306,Z1306⟩,⟨(R u113 Z2525 113),(R (R Z7000 u98 98) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R Z7703 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5713 u32 32) u96 96) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R Z6592 u52 52),Z1510,Z1510⟩,⟨Z2756,(R Z7150 u74 74),Z2756,Z2756⟩,Z3661⟩,⟨⟨(R u79 Z751 79),Z5996,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1922,Z6752,Z1922,Z1922⟩,⟨Z2969,Z7330,Z2969,Z2969⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4146 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z6032 u74 74),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),(R Z6790 u52 52),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3050 127),(R Z7363 u40 40),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4859 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,(R Z6190 u94 94),Z1181,Z1181⟩,⟨(R u110 Z2376 110),Z6915,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3254 127),(R (R Z7612 u40 40) u105 105),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u88 Z382 88),Z5520,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1383,(R Z6484 u52 52),Z1383,Z1383⟩,⟨(R u49 Z2551 49),(R (R Z7050 u52 52) u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R (R Z7745 u52 52) u98 98),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5744 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1734 u42 42),(R Z6647 u40 40),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u86 Z2799 86),(R Z7199 u52 52),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4517 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z937,(R Z6074 u40 40),Z937,Z937⟩,⟨Z2065,Z6827,Z2065,Z2065⟩,⟨Z3106,Z7426,Z3106,Z3106⟩⟩,⟨⟨Z249,(R (R Z5007 u32 32) u96 96),Z249,Z249⟩,⟨Z1265,Z6226,Z1265,Z1265⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6943 u52 52),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3292 127),(R (R Z7645 u40 40) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z411 1),Z5589,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u20 Z1414 20),(R (R Z6522 u52 52) u94 94),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2635 113),(R (R Z7101 u74 74) u105 105),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3557,(R Z7794 u52 52),Z3557,Z3557⟩⟩,⟨⟨Z677,Z5803,Z677,Z677⟩,⟨(R Z1813 u100 100),(R (R Z6707 u52 52) u122 122),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2850 127),(R (R Z7245 u52 52) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4541 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),(R Z6110 u74 74),(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨(R Z2107 u42 42),Z6861,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3162 127),(R Z7461 u40 40),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z5127 u32 32) u96 96),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1294,(R Z6290 u122 122),Z1294,Z1294⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z6982 u94 94) u98 98),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3372,(R (R Z7675 u52 52) u105 105),Z3372,Z3372⟩⟩,⟨⟨(R Z485 u42 42),(R (R (R Z5653 u32 32) u96 96) u100 100),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1473,(R (R Z6560 u52 52) u98 98),Z1473,Z1473⟩,⟨(R u113 Z2727 113),(R (R Z7126 u74 74) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,(R (R Z7852 u52 52) u122 122),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z732 15),Z5964,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1894,(R Z6728 u52 52),Z1894,Z1894⟩,⟨(R u88 Z2901 88),(R Z7290 u52 52),(R u88 Z2901 88),(R u88 Z2901 88)⟩,Z3847⟩⟩,⟨⟨⟨Z150,(R (R Z4802 u32 32) u96 96),Z150,Z150⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z6140 u74 74),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6889 u74 74),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u110 Z3217 110),(R (R Z7582 u94 94) u105 105),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5443 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6412 u98 98),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u113 Z2529 113),(R Z7009 u40 40),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,(R Z7710 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z567,(R (R Z5717 u32 32) u96 96),Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6600 u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2767,(R (R (R Z7157 u40 40) u74 74) u122 122),Z2767,Z2767⟩,Z3672⟩,⟨⟨(R u79 Z757 79),(R Z6004 u40 40),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1931,(R Z6761 u52 52),Z1931,Z1931⟩,⟨(R Z2986 u42 42),(R Z7336 u40 40),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4328 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z6039,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2007,(R Z6808 u98 98),Z2007,Z2007⟩,⟨(R u127 Z3061 127),(R (R Z7380 u40 40) u52 52),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4955 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z6198,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6921 u94 94),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3258 127),(R (R Z7620 u52 52) u105 105),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z5534 u32 32) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1392,(R (R Z6495 u94 94) u98 98),Z1392,Z1392⟩,⟨(R (R Z2593 u98 98) u122 122),(R (R Z7061 u40 40) u74 74),(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,⟨Z3514,(R (R (R Z7751 u40 40) u52 52) u98 98),Z3514,Z3514⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5748 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,(R (R Z6652 u40 40) u122 122),Z1765,Z1765⟩,⟨(R u63 Z2811 63),(R Z7220 u40 40),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4522 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R Z6080 u105 105),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2072,(R (R Z6833 u94 94) u105 105),Z2072,Z2072⟩,⟨(R u108 Z3116 108),(R Z7436 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z5011 u32 32) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1274,(R Z6231 u122 122),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6964 u40 40),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3316 u96 96),(R (R Z7651 u98 98) u122 122),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5600 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1436,(R (R Z6530 u94 94) u122 122),Z1436,Z1436⟩,⟨Z2684,(R (R Z7108 u74 74) u98 98),Z2684,Z2684⟩,⟨Z3572,(R Z7801 u40 40),Z3572,Z3572⟩⟩,⟨⟨(R Z693 u46 46),Z5875,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1822,(R Z6713 u74 74),Z1822,Z1822⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z7254 u52 52) u98 98),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4545 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1045 u22 22),(R Z6124 u74 74),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2204,(R Z6867 u40 40),Z2204,Z2204⟩,⟨(R u127 Z3166 127),(R (R Z7471 u40 40) u52 52),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z295,(R (R Z5143 u32 32) u96 96),Z295,Z295⟩,⟨Z1298,(R Z6306 u94 94),Z1298,Z1298⟩,⟨(R u110 (R u108 Z2493 108) 110),(R (R Z6989 u52 52) u94 94),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,⟨Z3380,(R (R Z7688 u94 94) u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5659 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1493,(R (R Z6566 u98 98) u122 122),Z1493,Z1493⟩,⟨(R u113 Z2738 113),(R (R (R Z7131 u74 74) u98 98) u105 105),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3639⟩,⟨⟨(R u79 Z743 79),Z5978,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1900,(R Z6736 u74 74),Z1900,Z1900⟩,⟨Z2906,(R Z7296 u94 94),Z2906,Z2906⟩,Z3858⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4825,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z6148 u74 74) u105 105),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2295,(R Z6893 u74 74),Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R Z7589 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5458 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z6438 u52 52),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2533 113),(R (R Z7019 u40 40) u52 52),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3454,(R (R Z7716 u40 40) u94 94),Z3454,Z3454⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5722 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6618 u52 52),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2778 u22 22),Z7173,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3684⟩,⟨⟨(R u15 Z762 15),(R Z6018 u52 52),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6768 u94 94),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R Z2990 u42 42),(R (R Z7343 u94 94) u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4426 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z907 86),(R Z6058 u94 94),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z2025,(R Z6815 u52 52),Z2025,Z2025⟩,⟨Z3071,(R Z7395 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z227 65),Z4978,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1251,(R Z6206 u40 40),Z1251,Z1251⟩,⟨(R u110 Z2384 110),(R Z6926 u105 105),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3263 127),(R Z7632 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z5539 u32 32) u96 96),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1397,(R Z6500 u94 94),Z1397,Z1397⟩,⟨(R u49 Z2610 49),(R Z7074 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3522,(R (R Z7757 u98 98) u105 105),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5752 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1785,(R Z6667 u105 105),Z1785,Z1785⟩,⟨(R u63 Z2824 63),(R Z7228 u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4533 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z6094,Z969,Z969⟩,⟨(R Z2079 u100 100),(R Z6840 u98 98),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u63 Z3127 63),(R (R Z7446 u40 40) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z272 u22 22),Z5032,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1286,(R Z6250 u94 94),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6970 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3321,(R Z7659 u122 122),Z3321,Z3321⟩⟩,⟨⟨Z465,(R (R Z5605 u32 32) u96 96),Z465,Z465⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z6538 u98 98),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z7115 u52 52) u74 74),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3589,(R (R Z7816 u52 52) u122 122),Z3589,Z3589⟩⟩,⟨⟨(R Z697 u46 46),Z5954,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z6718,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z7262 u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4552 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1053 86),(R (R Z6128 u74 74) u94 94),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2224 108),(R (R Z6873 u105 105) u122 122),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3188,(R Z7567 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5147 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1302,(R Z6338 u52 52),Z1302,Z1302⟩,⟨(R u49 Z2511 49),(R (R Z6994 u40 40) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,(R (R Z7695 u94 94) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z5708 u32 32) u96 96) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1497 u94 94),(R Z6576 u40 40),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2745 113),(R (R Z7138 u40 40) u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3652⟩,⟨⟨(R u79 Z747 79),(R Z5986 u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,(R (R Z6741 u40 40) u74 74),Z1911,Z1911⟩,⟨(R u49 Z2932 49),Z7305,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4850 u32 32) u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1153 u24 24),(R Z6163 u74 74),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2318 u46 46),(R (R Z6900 u74 74) u122 122),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3241 63),(R Z7595 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z354,(R (R Z5462 u32 32) u96 96),Z354,Z354⟩,⟨Z1366,(R Z6454 u98 98),Z1366,Z1366⟩,⟨(R u113 Z2538 113),(R Z7034 u52 52),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3462,(R (R Z7730 u52 52) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z5728 u32 32) u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6628 u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u86 Z2788 86),Z7180,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3701⟩,⟨⟨(R u79 Z785 79),Z6023,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u110 Z1958 110),Z6777,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u63 Z3023 63),(R (R Z7350 u52 52) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z3930 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4078 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z810 u96 96),(R Z6028 u122 122),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1977,(R Z6783 u98 98),Z1977,Z1977⟩,⟨(R u63 Z3037 63),(R (R Z7359 u52 52) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4856 u32 32) u96 96),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 Z1162 88),Z6174,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2341,Z6909,Z2341,Z2341⟩,⟨(R u127 Z3251 127),Z7603,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5509,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1376,(R Z6472 u105 105),Z1376,Z1376⟩,⟨(R u49 Z2548 49),(R (R Z7042 u74 74) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,(R Z7739 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z5740 u32 32) u96 96),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1724,(R (R Z6643 u40 40) u52 52),Z1724,Z1724⟩,⟨(R u86 Z2795 86),Z7190,(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4514 u32 32) u96 96) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z924 20),(R Z6064 u98 98),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2059,Z6821,Z2059,Z2059⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7420 u52 52),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5003 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1260,(R Z6222 u52 52),Z1260,Z1260⟩,⟨(R u110 Z2390 110),(R Z6936 u98 98),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3270 63),(R (R Z7642 u94 94) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z401,Z5583,Z401,Z401⟩,⟨(R u20 Z1408 20),(R (R Z6510 u94 94) u105 105),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2632 113),(R (R Z7096 u74 74) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R Z7780 u40 40),Z3542,Z3542⟩⟩,⟨⟨Z669,(R Z5783 u100 100),Z669,Z669⟩,⟨Z1808,(R Z6703 u52 52),Z1808,Z1808⟩,⟨(R u127 Z2846 127),(R Z7237 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3767⟩⟩,⟨⟨⟨Z88,(R (R Z4538 u32 32) u96 96),Z88,Z88⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),(R Z6102 u74 74),(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨Z2102,(R (R Z6847 u98 98) u122 122),Z2102,Z2102⟩,⟨(R u127 Z3152 127),Z7453,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z284,(R (R Z5104 u32 32) u96 96),Z284,Z284⟩,⟨Z1291,(R Z6282 u52 52),Z1291,Z1291⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6979 u52 52),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3327,(R (R Z7670 u40 40) u52 52),Z3327,Z3327⟩⟩,⟨⟨(R Z482 u42 42),(R Z5613 u100 100),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1465,(R (R Z6547 u98 98) u105 105),Z1465,Z1465⟩,⟨(R u49 Z2706 49),(R (R Z7120 u74 74) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3603,(R (R (R Z7831 u40 40) u52 52) u122 122),Z3603,Z3603⟩⟩,⟨⟨(R u15 Z727 15),(R Z5960 u74 74),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1885,Z6723,Z1885,Z1885⟩,⟨Z2897,(R (R Z7275 u40 40) u52 52),Z2897,Z2897⟩,Z3832⟩⟩,⟨⟨⟨Z141,Z4742,Z141,Z141⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z6136 u74 74),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6885 u74 74),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R Z3200 u46 46),(R (R Z7578 u94 94) u98 98),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5420 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1307,(R Z6406 u94 94),Z1307,Z1307⟩,⟨(R u113 Z2526 113),(R Z7002 u40 40),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R (R Z7704 u94 94) u122 122),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5714 u32 32) u96 96) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,Z6594,Z1519,Z1519⟩,⟨Z2761,(R (R Z7151 u74 74) u122 122),Z2761,Z2761⟩,Z3665⟩,⟨⟨(R u79 Z752 79),Z6000,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,(R Z6753 u94 94),Z1923,Z1923⟩,⟨Z2976,(R Z7331 u122 122),Z2976,Z2976⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4148 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z6034,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),Z6791,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3051 127),Z7368,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4875,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z6192 u94 94),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u110 Z2377 110),Z6917,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3255 127),(R (R Z7615 u40 40) u52 52),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z5521 u32 32) u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1388,Z6486,Z1388,Z1388⟩,⟨(R u113 Z2568 113),(R (R Z7052 u74 74) u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3508,(R Z7746 u98 98),Z3508,Z3508⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5745 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1735,(R Z6648 u40 40),Z1735,Z1735⟩,⟨Z2800,Z7215,Z2800,Z2800⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4518 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,(R Z6075 u40 40),Z960,Z960⟩,⟨Z2066,(R Z6828 u122 122),Z2066,Z2066⟩,⟨(R u108 Z3107 108),(R Z7427 u40 40),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z256,(R (R Z5008 u32 32) u96 96),Z256,Z256⟩,⟨Z1267,Z6227,Z1267,Z1267⟩,⟨(R u110 Z2394 110),(R Z6945 u122 122),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3295 127),(R (R Z7646 u98 98) u105 105),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u1 Z414 1),Z5597,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1423,(R (R Z6524 u52 52) u94 94),Z1423,Z1423⟩,⟨(R u113 Z2636 113),(R (R Z7104 u52 52) u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3559,(R (R Z7795 u52 52) u122 122),Z3559,Z3559⟩⟩,⟨⟨Z682,Z5812,Z682,Z682⟩,⟨(R Z1814 u100 100),(R (R Z6708 u52 52) u122 122),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2852 127),(R (R Z7247 u94 94) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4542 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R Z6112 u74 74),Z1023,Z1023⟩,⟨(R Z2108 u42 42),(R Z6862 u122 122),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3163 127),(R Z7465 u52 52),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1295,(R Z6291 u122 122),Z1295,Z1295⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6983 u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3375,(R Z7685 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z512,(R (R Z5654 u32 32) u96 96),Z512,Z512⟩,⟨Z1490,(R Z6562 u98 98),Z1490,Z1490⟩,⟨(R u113 Z2731 113),(R (R (R Z7127 u74 74) u94 94) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3633⟩,⟨⟨(R u15 Z735 15),Z5967,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1896,Z6729,Z1896,Z1896⟩,⟨(R u88 Z2903 88),(R (R Z7291 u52 52) u122 122),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3848⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4815 u32 32) u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z6142 u40 40) u74 74),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6890 u74 74) u94 94),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z7585 u52 52) u94 94),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z340 79),Z5453,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z6414,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2530 113),(R Z7013 u52 52),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3439,(R (R Z7711 u94 94) u122 122),Z3439,Z3439⟩⟩,⟨⟨Z579,(R (R Z5719 u32 32) u96 96),Z579,Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6604 u40 40),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2775 u22 22),(R (R Z7170 u52 52) u74 74),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3680⟩,⟨⟨Z758,(R Z6006 u105 105),Z758,Z758⟩,⟨Z1934,Z6762,Z1934,Z1934⟩,⟨Z2987,(R Z7340 u52 52),Z2987,Z2987⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4377 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z6042,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2009,Z6810,Z2009,Z2009⟩,⟨(R u127 Z3062 127),(R Z7381 u40 40),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4962,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,Z6200,Z1235,Z1235⟩,⟨(R u110 (R u106 Z2381 106) 110),Z6923,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3259 127),(R Z7621 u105 105),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z392,(R (R Z5536 u32 32) u96 96),Z392,Z392⟩,⟨Z1393,(R (R Z6496 u94 94) u98 98),Z1393,Z1393⟩,⟨Z2594,(R Z7066 u74 74),Z2594,Z2594⟩,⟨Z3515,(R (R Z7752 u40 40) u98 98),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5749 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1770,(R (R Z6662 u52 52) u105 105),Z1770,Z1770⟩,⟨(R u63 Z2814 63),(R Z7224 u52 52),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4524 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z965 u84 84),(R Z6090 u52 52),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2076,(R (R Z6836 u52 52) u94 94),Z2076,Z2076⟩,⟨(R u108 Z3117 108),(R (R Z7437 u40 40) u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z269,(R Z5012 u100 100),Z269,Z269⟩,⟨Z1282,(R Z6232 u122 122),Z1282,Z1282⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6965 u105 105),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R Z7653 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5602 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z6531 u94 94) u122 122),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R Z2694 u100 100),(R Z7109 u74 74),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3575,(R (R Z7802 u40 40) u122 122),Z3575,Z3575⟩⟩,⟨⟨(R Z694 u46 46),Z5879,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6714,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z7255 u98 98),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4546 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1046 u22 22),(R (R Z6125 u74 74) u94 94),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2212 u44 44),(R (R Z6868 u40 40) u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,(R (R Z7473 u40 40) u122 122),Z3175,Z3175⟩⟩,⟨⟨Z300,(R (R Z5144 u32 32) u96 96),Z300,Z300⟩,⟨Z1299,(R Z6307 u94 94),Z1299,Z1299⟩,⟨(R u108 Z2497 108),(R Z6990 u94 94),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3392,(R (R Z7689 u94 94) u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5660 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1494 u94 94),(R (R Z6567 u98 98) u122 122),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2739 113),(R (R (R Z7134 u52 52) u74 74) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3641⟩,⟨⟨(R u79 Z744 79),Z5982,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1901,(R (R Z6737 u74 74) u94 94),Z1901,Z1901⟩,⟨Z2912,Z7299,Z2912,Z2912⟩,Z3860⟩⟩,⟨⟨⟨Z163,(R (R Z4827 u32 32) u96 96),Z163,Z163⟩,⟨Z1129,(R (R Z6158 u52 52) u74 74),Z1129,Z1129⟩,⟨Z2312,(R (R Z6894 u40 40) u74 74),Z2312,Z2312⟩,⟨(R u63 Z3235 63),(R (R Z7590 u40 40) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5459 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R Z6446 u122 122),Z1341,Z1341⟩,⟨(R u113 Z2534 113),(R Z7020 u40 40),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3455,(R (R (R Z7717 u40 40) u94 94) u122 122),Z3455,Z3455⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5723 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6620 u52 52),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2779 u22 22),Z7175,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3686⟩,⟨⟨(R u15 Z763 15),(R Z6019 u52 52),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u110 Z1952 110),(R Z6769 u98 98),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2991 u42 42),(R Z7344 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4428 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z908 86),(R Z6059 u94 94),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2027,Z6816,Z2027,Z2027⟩,⟨(R (R Z3092 u44 44) u52 52),(R (R Z7396 u52 52) u122 122),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4980 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R Z6207 u40 40),Z1254,Z1254⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z6929 u52 52),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u63 Z3265 63),(R (R Z7633 u94 94) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z5540 u32 32) u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1398,(R Z6503 u94 94),Z1398,Z1398⟩,⟨(R u113 Z2621 113),(R (R Z7075 u40 40) u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,(R (R Z7766 u52 52) u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z657 79),(R Z5757 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1787,(R (R Z6670 u105 105) u122 122),Z1787,Z1787⟩,⟨(R u63 Z2826 63),Z7229,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4534 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z972 20),Z6095,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2081 u100 100),(R (R Z6841 u40 40) u98 98),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3128 63),(R (R Z7447 u98 98) u105 105),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z273 u22 22),Z5043,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1287,(R Z6254 u98 98),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6972 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,(R Z7660 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z470,(R (R Z5606 u32 32) u96 96),Z470,Z470⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z6540 u98 98),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z7116 u74 74),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3591,(R Z7817 u122 122),Z3591,Z3591⟩⟩,⟨⟨(R u110 Z706 110),Z5955,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1871,Z6719,Z1871,Z1871⟩,⟨Z2886,(R Z7265 u40 40),Z2886,Z2886⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4573 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1057 86),(R (R Z6130 u74 74) u98 98),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2225 108),(R Z6881 u52 52),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3190,(R Z7568 u98 98),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z309 15),(R Z5151 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1303,Z6343,Z1303,Z1303⟩,⟨(R u49 Z2515 49),(R (R Z6995 u98 98) u105 105),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,(R (R (R Z7696 u94 94) u98 98) u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5709 u32 32) u96 96) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1499,(R Z6579 u105 105),Z1499,Z1499⟩,⟨Z2750,(R (R Z7142 u52 52) u74 74),Z2750,Z2750⟩,Z3654⟩,⟨⟨(R u79 Z748 79),(R Z5987 u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1918,(R (R Z6745 u52 52) u74 74),Z1918,Z1918⟩,⟨(R u113 Z2953 113),(R Z7306 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3864⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4851 u32 32) u96 96),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1154 u24 24),(R Z6164 u74 74),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2319 u46 46),Z6901,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3247 63),(R (R Z7596 u98 98) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z364,(R (R Z5463 u32 32) u96 96),Z364,Z364⟩,⟨Z1369,(R Z6456 u98 98),Z1369,Z1369⟩,⟨(R u113 Z2540 113),(R (R Z7035 u52 52) u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,(R (R (R Z7731 u52 52) u94 94) u122 122),Z3463,Z3463⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z5729 u32 32) u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6630 u40 40) u105 105),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u86 Z2789 86),(R Z7181 u40 40),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3703⟩,⟨⟨(R u79 Z786 79),Z6024,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u110 Z1959 110),(R Z6778 u122 122),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u63 Z3024 63),(R Z7351 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4005 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4080 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z6030 u74 74),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,Z6785,Z1989,Z1989⟩,⟨(R u127 Z3045 127),(R Z7360 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z194,(R (R Z4857 u32 32) u96 96),Z194,Z194⟩,⟨Z1167,Z6182,Z1167,Z1167⟩,⟨(R Z2347 u105 105),(R Z6910 u40 40),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u127 Z3252 127),(R Z7604 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5510 u32 32) u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1381,(R Z6482 u52 52),Z1381,Z1381⟩,⟨(R u49 Z2549 49),(R (R Z7043 u74 74) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,(R (R Z7740 u98 98) u122 122),Z3493,Z3493⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z5742 u32 32) u96 96),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1725,(R (R Z6644 u40 40) u52 52),Z1725,Z1725⟩,⟨(R u86 Z2797 86),Z7194,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3733⟩⟩,⟨⟨⟨Z35,(R (R (R Z4515 u32 32) u96 96) u100 100),Z35,Z35⟩,⟨Z934,Z6067,Z934,Z934⟩,⟨Z2060,(R Z6822 u40 40),Z2060,Z2060⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7422 u122 122),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z244,(R (R Z5004 u32 32) u96 96),Z244,Z244⟩,⟨Z1262,(R Z6223 u52 52),Z1262,Z1262⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6938,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u63 Z3272 63),(R Z7643 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z406,Z5585,Z406,Z406⟩,⟨(R u20 Z1409 20),(R (R Z6511 u94 94) u105 105),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2633 113),(R (R Z7097 u74 74) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,(R (R Z7781 u40 40) u122 122),Z3543,Z3543⟩⟩,⟨⟨Z671,(R Z5784 u100 100),Z671,Z671⟩,⟨Z1809,(R Z6704 u52 52),Z1809,Z1809⟩,⟨(R u127 Z2847 127),(R (R Z7238 u94 94) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4539 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R u20 Z993 20) u24 24) u52 52),(R Z6104 u74 74),(R (R (R u20 Z993 20) u24 24) u52 52),(R (R (R u20 Z993 20) u24 24) u52 52)⟩,⟨(R Z2104 u42 42),(R Z6856 u40 40),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3153 127),(R Z7454 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z5116 u32 32) u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1292,(R Z6284 u52 52),Z1292,Z1292⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6980,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3352,(R Z7671 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R Z483 u42 42),Z5621,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1470,(R (R Z6548 u98 98) u105 105),Z1470,Z1470⟩,⟨(R u49 Z2707 49),(R (R (R Z7121 u40 40) u74 74) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R (R Z7832 u40 40) u122 122),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z728 15),Z5962,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1892,(R Z6724 u40 40),Z1892,Z1892⟩,⟨(R u88 Z2898 88),(R Z7276 u40 40),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3842⟩⟩,⟨⟨⟨Z146,(R (R Z4757 u32 32) u96 96),Z146,Z146⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z6138 u74 74),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u108 Z2274 108),(R Z6886 u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3201 u46 46),(R Z7579 u94 94),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z331 79),Z5430,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1308,(R Z6407 u94 94),Z1308,Z1308⟩,⟨(R u113 Z2527 113),(R Z7006 u52 52),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R (R Z7705 u40 40) u94 94),Z3420,Z3420⟩⟩,⟨⟨Z562,(R (R (R Z5715 u32 32) u96 96) u100 100),Z562,Z562⟩,⟨(R (R Z1521 u22 22) u32 32),Z6595,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2764,(R (R (R Z7155 u40 40) u52 52) u74 74),Z2764,Z2764⟩,Z3668⟩,⟨⟨(R u79 Z753 79),(R Z6002 u40 40),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1924,(R Z6754 u98 98),Z1924,Z1924⟩,⟨Z2978,(R Z7332 u94 94),Z2978,Z2978⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4186,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z6035,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2004,(R Z6792 u122 122),Z2004,Z2004⟩,⟨(R u127 Z3056 127),(R Z7370 u40 40),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4910 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z6194 u98 98),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u110 Z2378 110),Z6919,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3256 127),(R Z7616 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z386,(R (R (R Z5532 u32 32) u96 96) u100 100),Z386,Z386⟩,⟨Z1389,(R Z6492 u122 122),Z1389,Z1389⟩,⟨(R u113 Z2571 113),(R (R Z7057 u74 74) u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3510,(R (R Z7747 u98 98) u122 122),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5746 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1736 u42 42),(R (R Z6650 u40 40) u122 122),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2806,(R Z7216 u94 94),Z2806,Z2806⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4519 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R Z6078 u105 105),Z961,Z961⟩,⟨Z2070,(R (R Z6829 u94 94) u98 98),Z2070,Z2070⟩,⟨(R u108 Z3114 108),(R Z7431 u52 52),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z258,(R (R Z5009 u32 32) u96 96),Z258,Z258⟩,⟨Z1268,Z6228,Z1268,Z1268⟩,⟨(R u110 Z2398 110),(R Z6960 u94 94),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u127 Z3296 127),(R (R Z7649 u52 52) u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5598 u32 32) u96 96) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1424,(R Z6525 u94 94),Z1424,Z1424⟩,⟨Z2645,(R (R Z7106 u74 74) u122 122),Z2645,Z2645⟩,⟨Z3560,(R Z7796 u122 122),Z3560,Z3560⟩⟩,⟨⟨Z685,Z5870,Z685,Z685⟩,⟨(R Z1815 u100 100),(R Z6711 u122 122),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2855,(R Z7249 u98 98),Z2855,Z2855⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4543 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1038,(R Z6118 u74 74),Z1038,Z1038⟩,⟨Z2189,(R (R Z6863 u40 40) u105 105),Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z7466,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z5139 u32 32) u96 96),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1296,(R Z6292 u122 122),Z1296,Z1296⟩,⟨(R u110 (R u108 Z2491 108) 110),(R Z6984 u94 94),(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,⟨Z3376,(R (R Z7686 u52 52) u122 122),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5655 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1491,(R Z6563 u98 98),Z1491,Z1491⟩,⟨(R u113 Z2732 113),(R (R Z7129 u74 74) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3635⟩,⟨⟨(R u15 Z741 15),Z5968,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,(R Z6730 u122 122),Z1897,Z1897⟩,⟨(R u88 Z2904 88),(R Z7292 u122 122),(R u88 Z2904 88),(R u88 Z2904 88)⟩,Z3849⟩⟩,⟨⟨⟨Z159,(R Z4816 u100 100),Z159,Z159⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z6144 u40 40) u74 74),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6891 u74 74) u98 98),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3232 63),(R Z7586 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5454 u32 32) u96 96) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z6426 u105 105),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u113 Z2531 113),(R Z7015 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,(R (R (R Z7712 u40 40) u94 94) u105 105),Z3451,Z3451⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5720 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6606 u105 105),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2776 u22 22),(R (R (R Z7171 u52 52) u74 74) u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3682⟩,⟨⟨(R u15 Z759 15),(R Z6007 u105 105),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,(R Z6763 u122 122),Z1943,Z1943⟩,⟨(R Z2988 u42 42),Z7341,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4378 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z6050,Z864,Z864⟩,⟨Z2010,(R Z6811 u40 40),Z2010,Z2010⟩,⟨(R u127 Z3063 127),(R (R Z7382 u40 40) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4968 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1236,Z6202,Z1236,Z1236⟩,⟨(R u110 Z2382 110),Z6924,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3260 127),(R Z7630 u52 52),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z5537 u32 32) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1394,(R Z6498 u94 94),Z1394,Z1394⟩,⟨(R u49 Z2607 49),(R Z7070 u74 74),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3517,(R (R (R Z7753 u40 40) u98 98) u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5750 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1771,(R (R Z6664 u52 52) u105 105),Z1771,Z1771⟩,⟨(R u63 Z2815 63),(R Z7226 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4530 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R Z6091 u52 52),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2077 u100 100),(R Z6837 u94 94),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z3119 u122 122),(R (R Z7441 u52 52) u94 94),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z270 u22 22),(R Z5017 u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1283,Z6242,Z1283,Z1283⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6968 u52 52),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z7657 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R (R Z5603 u32 32) u96 96),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z6532 u94 94) u122 122),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2695 u84 84),(R Z7110 u74 74),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3577,(R (R Z7805 u52 52) u105 105),Z3577,Z3577⟩⟩,⟨⟨(R Z695 u46 46),(R Z5942 u52 52),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1841 u40 40) u52 52),Z6715,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7256 u98 98) u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4548 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1048 u22 22),(R (R Z6126 u74 74) u94 94),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2214 u44 44),(R (R Z6871 u52 52) u105 105),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,(R Z7486 u52 52),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z5145 u32 32) u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1300,(R Z6308 u94 94),Z1300,Z1300⟩,⟨(R u108 Z2498 108),(R (R Z6991 u94 94) u122 122),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3393,(R (R (R Z7690 u40 40) u94 94) u98 98),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5661 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),(R (R Z6568 u98 98) u122 122),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2743 113),(R (R Z7135 u74 74) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3642⟩,⟨⟨(R u79 Z745 79),Z5984,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1905,(R (R Z6738 u74 74) u98 98),Z1905,Z1905⟩,⟨(R u49 Z2920 49),(R Z7300 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3861⟩⟩,⟨⟨⟨Z172,(R (R Z4838 u32 32) u96 96),Z172,Z172⟩,⟨Z1141,(R (R Z6160 u52 52) u74 74),Z1141,Z1141⟩,⟨Z2313,(R (R Z6898 u52 52) u74 74),Z2313,Z2313⟩,⟨(R u63 Z3237 63),(R (R Z7591 u98 98) u105 105),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z349,(R (R Z5460 u32 32) u96 96),Z349,Z349⟩,⟨Z1343,(R Z6448 u122 122),Z1343,Z1343⟩,⟨(R u113 Z2535 113),(R (R Z7021 u40 40) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,(R (R (R Z7720 u52 52) u94 94) u105 105),Z3458,Z3458⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5724 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1659,Z6623,Z1659,Z1659⟩,⟨Z2781,(R Z7177 u94 94),Z2781,Z2781⟩,Z3697⟩,⟨⟨(R u15 Z765 15),(R Z6020 u52 52),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1953,(R Z6772 u40 40),Z1953,Z1953⟩,⟨Z3018,(R Z7345 u94 94),Z3018,Z3018⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4470 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z914 u84 84),(R Z6060 u94 94),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2028,(R Z6817 u122 122),Z2028,Z2028⟩,⟨(R Z3093 u52 52),(R Z7397 u122 122),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z233 65),Z4987,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1256,(R Z6208 u40 40),Z1256,Z1256⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6930,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u63 Z3266 63),(R Z7634 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z397,(R (R Z5541 u32 32) u96 96),Z397,Z397⟩,⟨(R u20 Z1402 20),(R (R Z6505 u40 40) u94 94),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2622 113),(R (R Z7079 u52 52) u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3525,(R (R (R Z7767 u52 52) u98 98) u122 122),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z658 79),(R Z5764 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1788,(R (R Z6671 u105 105) u122 122),Z1788,Z1788⟩,⟨(R u127 Z2834 127),(R Z7231 u40 40),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4535 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z973 20),(R Z6098 u122 122),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2082 u100 100),(R (R Z6842 u98 98) u105 105),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u63 Z3136 63),(R (R Z7450 u52 52) u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z5091 u32 32) u96 96),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1288,(R Z6256 u98 98),Z1288,Z1288⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6973,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z7664 u52 52),Z3324,Z3324⟩⟩,⟨⟨Z471,(R (R Z5607 u32 32) u96 96),Z471,Z471⟩,⟨Z1447,(R (R Z6543 u40 40) u98 98),Z1447,Z1447⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z7117 u74 74) u122 122),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3593,(R (R (R Z7820 u40 40) u52 52) u105 105),Z3593,Z3593⟩⟩,⟨⟨(R u110 Z712 110),Z5956,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1873,(R Z6720 u94 94),Z1873,Z1873⟩,⟨(R u88 Z2889 88),(R Z7269 u52 52),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4581 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1058 86),(R (R Z6131 u74 74) u98 98),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2241 u105 105),(R (R Z6882 u52 52) u122 122),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3192,(R Z7571 u40 40),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z314 15),(R Z5153 u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1304,(R Z6346 u122 122),Z1304,Z1304⟩,⟨(R u49 Z2518 49),(R (R Z6998 u52 52) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R (R Z7698 u40 40) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5711 u32 32) u96 96) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1506,(R Z6580 u105 105),Z1506,Z1506⟩,⟨Z2753,(R (R Z7144 u74 74) u122 122),Z2753,Z2753⟩,Z3656⟩,⟨⟨(R u79 Z749 79),(R Z5988 u94 94),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1919,(R Z6746 u74 74),Z1919,Z1919⟩,⟨(R u113 Z2956 113),(R Z7321 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4853 u32 32) u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1156 88),(R (R Z6166 u74 74) u122 122),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u110 Z2329 110),Z6905,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3248 127),(R Z7598 u40 40),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z5464 u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1370,Z6460,Z1370,Z1370⟩,⟨Z2541,(R Z7036 u122 122),Z2541,Z2541⟩,⟨Z3465,(R (R Z7732 u94 94) u122 122),Z3465,Z3465⟩⟩,⟨⟨Z608,(R (R Z5730 u32 32) u96 96),Z608,Z608⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6631 u40 40) u105 105),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2790,(R Z7185 u52 52),Z2790,Z2790⟩,Z3704⟩,⟨⟨(R u79 Z789 79),(R Z6025 u122 122),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u110 Z1964 110),Z6780,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u63 Z3025 63),(R (R Z7352 u94 94) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4006 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4134,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z6031 u74 74),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,(R Z6786 u40 40),Z1990,Z1990⟩,⟨(R u127 Z3049 127),(R (R Z7361 u98 98) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4858 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1168,Z6186,Z1168,Z1168⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z6914 u52 52),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3253 127),(R Z7606 u105 105),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5511 u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1382,(R Z6483 u52 52),Z1382,Z1382⟩,⟨(R u49 Z2550 49),(R (R Z7046 u40 40) u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R (R Z7741 u40 40) u98 98),Z3495,Z3495⟩⟩,⟨⟨Z618,(R (R Z5743 u32 32) u96 96),Z618,Z618⟩,⟨(R Z1733 u42 42),(R Z6646 u40 40),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u86 Z2798 86),(R Z7195 u40 40),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,Z6071,Z935,Z935⟩,⟨Z2064,(R Z6826 u52 52),Z2064,Z2064⟩,⟨(R u108 Z3105 108),(R Z7424 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z247,(R (R Z5006 u32 32) u96 96),Z247,Z247⟩,⟨Z1264,(R Z6224 u52 52),Z1264,Z1264⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z6939 u40 40),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u127 Z3291 127),(R Z7644 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5587 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,(R (R Z6512 u94 94) u105 105),Z1410,Z1410⟩,⟨(R u113 Z2634 113),(R (R Z7100 u40 40) u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R (R Z7784 u52 52) u105 105),Z3553,Z3553⟩⟩,⟨⟨Z676,Z5792,Z676,Z676⟩,⟨(R Z1812 u100 100),(R (R Z6706 u52 52) u122 122),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2849 127),(R (R Z7241 u40 40) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4540 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),(R Z6106 u74 74),(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R Z2105 u42 42),(R Z6860 u52 52),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3154 127),(R Z7458 u52 52),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z5117 u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1293,Z6286,Z1293,Z1293⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6981 u122 122),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3359,(R (R Z7672 u40 40) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R Z484 u42 42),Z5623,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1471,(R (R Z6558 u52 52) u98 98),Z1471,Z1471⟩,⟨(R u49 Z2719 49),(R (R (R Z7125 u52 52) u74 74) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R (R Z7840 u52 52) u105 105),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z731 15),Z5963,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1893,(R Z6725 u105 105),Z1893,Z1893⟩,⟨(R u88 Z2900 88),(R (R Z7277 u40 40) u122 122),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3845⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4758 u100 100),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u86 Z1108 86),(R Z6139 u74 74),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u108 Z2275 108),(R Z6888 u74 74),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u110 Z3211 110),(R (R Z7581 u40 40) u94 94),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5432 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1316,(R Z6410 u98 98),Z1316,Z1316⟩,⟨(R u113 Z2528 113),(R Z7008 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,(R (R Z7709 u52 52) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z565,(R (R (R Z5716 u32 32) u96 96) u100 100),Z565,Z565⟩,⟨Z1553,(R Z6599 u122 122),Z1553,Z1553⟩,⟨Z2765,(R (R Z7156 u40 40) u74 74),Z2765,Z2765⟩,Z3670⟩,⟨⟨(R u79 Z754 79),(R Z6003 u40 40),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1930,(R Z6757 u40 40),Z1930,Z1930⟩,⟨Z2980,(R Z7333 u98 98),Z2980,Z2980⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4326 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z6038,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2006,(R Z6807 u94 94),Z2006,Z2006⟩,⟨(R u127 Z3057 127),Z7375,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4911 u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z6196 u98 98),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6920,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3257 127),(R (R Z7617 u40 40) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z5533 u32 32) u96 96),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1390,(R (R Z6494 u94 94) u98 98),Z1390,Z1390⟩,⟨(R u113 Z2574 113),(R (R Z7058 u74 74) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3512,(R (R (R Z7748 u40 40) u98 98) u105 105),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5747 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1737 u42 42),(R (R Z6651 u40 40) u122 122),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2808 63),(R Z7217 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4520 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z962,(R Z6079 u105 105),Z962,Z962⟩,⟨Z2071,(R (R Z6832 u40 40) u94 94),Z2071,Z2071⟩,⟨Z3115,(R (R Z7434 u94 94) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z262,(R (R Z5010 u32 32) u96 96),Z262,Z262⟩,⟨Z1273,(R Z6230 u122 122),Z1273,Z1273⟩,⟨Z2401,(R Z6961 u98 98),Z2401,Z2401⟩,⟨(R u127 Z3298 127),(R Z7650 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5599 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1430,(R Z6527 u94 94),Z1430,Z1430⟩,⟨Z2678,(R (R Z7107 u74 74) u94 94),Z2678,Z2678⟩,⟨Z3561,(R (R Z7800 u40 40) u52 52),Z3561,Z3561⟩⟩,⟨⟨Z688,Z5872,Z688,Z688⟩,⟨Z1817,(R Z6712 u122 122),Z1817,Z1817⟩,⟨Z2859,(R (R Z7250 u40 40) u98 98),Z2859,Z2859⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4544 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1044 u22 22),(R Z6122 u74 74),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2203,(R (R Z6866 u40 40) u52 52),Z2203,Z2203⟩,⟨(R u127 Z3165 127),(R Z7467 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z5140 u32 32) u96 96),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1297,Z6302,Z1297,Z1297⟩,⟨(R u110 (R u108 Z2492 108) 110),(R (R Z6985 u40 40) u94 94),(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,⟨Z3378,(R Z7687 u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5658 u32 32) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1492,(R Z6564 u98 98),Z1492,Z1492⟩,⟨(R u113 Z2733 113),(R (R (R Z7130 u40 40) u74 74) u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3637⟩,⟨⟨(R u79 Z742 79),Z5970,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1899,(R Z6731 u74 74),Z1899,Z1899⟩,⟨(R u88 Z2905 88),Z7295,(R u88 Z2905 88),(R u88 Z2905 88)⟩,Z3854⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4822,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u86 Z1121 86),(R (R Z6147 u74 74) u105 105),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6892 u74 74),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3233 63),(R (R Z7587 u94 94) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5455 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z6428 u105 105),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2532 113),(R (R Z7016 u40 40) u105 105),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R (R (R Z7715 u40 40) u52 52) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5721 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6607 u105 105),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2777 u22 22),(R (R Z7172 u74 74) u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3683⟩,⟨⟨(R u15 Z760 15),(R Z6008 u105 105),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6767,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R Z2989 u42 42),(R Z7342 u122 122),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4379 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z889 u22 22),Z6054,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2024,(R Z6812 u105 105),Z2024,Z2024⟩,⟨Z3068,(R Z7386 u105 105),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z226 65),(R Z4969 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1248,Z6203,Z1248,Z1248⟩,⟨(R u110 Z2383 110),(R Z6925 u40 40),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3261 127),(R (R Z7631 u52 52) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z394,(R (R Z5538 u32 32) u96 96),Z394,Z394⟩,⟨(R u20 Z1396 20),(R Z6499 u94 94),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2608 49),(R (R Z7071 u74 74) u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3521,(R (R (R Z7756 u52 52) u98 98) u105 105),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5751 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1773,(R Z6666 u105 105),Z1773,Z1773⟩,⟨(R u63 Z2823 63),(R Z7227 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4532 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z6092 u52 52),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2078 u100 100),(R (R Z6838 u94 94) u122 122),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3124,(R Z7445 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R Z271 u22 22),Z5025,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1285,Z6246,Z1285,Z1285⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6969,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,Z7658,Z3320,Z3320⟩⟩,⟨⟨Z460,(R (R Z5604 u32 32) u96 96),Z460,Z460⟩,⟨(R Z1443 u96 96),(R Z6536 u98 98),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7111 u40 40) u74 74),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3579,(R Z7815 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R Z696 u46 46),(R Z5943 u52 52),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z6716,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z7258 u40 40),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4550 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1051 86),(R (R Z6127 u74 74) u94 94),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2223 108),(R Z6872 u105 105),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3182,(R Z7488 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z5146 u32 32) u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1301,(R Z6310 u98 98),Z1301,Z1301⟩,⟨(R u49 Z2510 49),(R Z6992 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3394,(R (R (R Z7694 u52 52) u94 94) u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5662 u32 32) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1496 u94 94),(R Z6574 u40 40),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2744 113),(R (R (R Z7136 u74 74) u98 98) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3644⟩,⟨⟨(R u79 Z746 79),(R Z5985 u94 94),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1907,(R Z6739 u74 74),Z1907,Z1907⟩,⟨(R u49 Z2921 49),(R Z7304 u52 52),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3862⟩⟩,⟨⟨⟨Z178,(R (R (R Z4849 u32 32) u96 96) u100 100),Z178,Z178⟩,⟨Z1142,(R Z6162 u74 74),Z1142,Z1142⟩,⟨(R Z2316 u46 46),(R Z6899 u74 74),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3238 63),(R (R Z7594 u52 52) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z353,(R (R Z5461 u32 32) u96 96),Z353,Z353⟩,⟨Z1364,(R Z6450 u94 94),Z1364,Z1364⟩,⟨(R u113 Z2536 113),(R (R Z7024 u52 52) u105 105),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,(R (R Z7721 u94 94) u105 105),Z3460,Z3460⟩⟩,⟨⟨Z599,(R (R Z5726 u32 32) u96 96),Z599,Z599⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6626 u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u86 Z2783 86),(R Z7178 u98 98),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3699⟩,⟨⟨(R u15 Z767 15),Z6022,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1954,(R Z6776 u52 52),Z1954,Z1954⟩,⟨(R u63 Z3019 63),(R (R Z7346 u40 40) u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4472 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z6062 u98 98),Z917,Z917⟩,⟨Z2029,(R Z6818 u94 94),Z2029,Z2029⟩,⟨(R Z3094 u44 44),(R Z7413 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4991 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1257,(R Z6210 u105 105),Z1257,Z1257⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6931 u122 122),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u63 Z3267 63),(R (R Z7636 u40 40) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u88 Z398 88),(R Z5543 u100 100),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u20 Z1403 20),(R (R Z6506 u40 40) u94 94),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2623 113),(R (R Z7081 u74 74) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,(R (R Z7768 u98 98) u122 122),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z659 79),(R Z5775 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1789,(R (R Z6672 u105 105) u122 122),Z1789,Z1789⟩,⟨(R u127 Z2837 127),(R Z7235 u52 52),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4536 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z978 20),(R Z6099 u122 122),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2095,(R (R Z6845 u52 52) u98 98),Z2095,Z2095⟩,⟨(R u63 Z3140 63),(R Z7451 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z5092 u100 100),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1289,(R Z6268 u40 40),Z1289,Z1289⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6974,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z7665,Z3325,Z3325⟩⟩,⟨⟨Z480,(R Z5608 u100 100),Z480,Z480⟩,⟨Z1452,(R (R Z6544 u40 40) u98 98),Z1452,Z1452⟩,⟨Z2700,(R (R (R Z7118 u74 74) u94 94) u98 98),Z2700,Z2700⟩,⟨Z3595,(R (R Z7821 u40 40) u105 105),Z3595,Z3595⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z5958 u74 74),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1879,(R Z6721 u98 98),Z1879,Z1879⟩,⟨(R u88 Z2892 88),Z7270,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4737,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,(R (R Z6132 u74 74) u98 98),Z1075,Z1075⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6883 u122 122),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3195,(R Z7575 u52 52),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z317 15),(R Z5155 u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1305,(R Z6348 u122 122),Z1305,Z1305⟩,⟨(R u49 Z2524 49),(R Z6999 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R (R Z7702 u52 52) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1507,(R Z6590 u52 52),Z1507,Z1507⟩,⟨Z2755,(R (R Z7149 u52 52) u74 74),Z2755,Z2755⟩,Z3660⟩,⟨⟨(R u79 Z750 79),(R Z5992 u98 98),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1920,(R (R Z6747 u74 74) u122 122),Z1920,Z1920⟩,⟨(R (R Z2961 u105 105) u122 122),(R Z7322 u98 98),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4854 u32 32) u96 96),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 Z1158 88),(R (R Z6168 u74 74) u122 122),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u110 Z2330 110),(R Z6906 u94 94),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3249 127),(R Z7599 u105 105),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z5469 u100 100),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1371,(R Z6466 u40 40),Z1371,Z1371⟩,⟨(R u49 Z2546 49),(R Z7040 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,(R Z7733 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z5731 u32 32) u96 96),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6632 u40 40) u105 105),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u86 Z2792 86),Z7186,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3706⟩,⟨⟨(R u79 Z791 79),(R Z6026 u122 122),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u110 Z1965 110),Z6781,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u63 Z3030 63),(R (R Z7355 u40 40) u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R (R Z4007 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30907 ok30907)
